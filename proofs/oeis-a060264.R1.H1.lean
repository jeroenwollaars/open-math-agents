import OMAReductions.R_oeis_a060264_R1

-- Step oeis-a060264.R1.H1: hypothesis H1 of reduction oeis-a060264.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a060264_R1_H1

open OMA.S_oeis_a060264

private lemma sq_inj_of_prime_gt_two_mul {n p : ℕ} (hp : p.Prime) (hgt : 2 * n < p) :
    Set.InjOn (fun i : ℕ => i ^ 2 % p) (Set.Icc 1 n) := by
  intro i hi j hj heq
  obtain ⟨hi1, hin⟩ := hi
  obtain ⟨hj1, hjn⟩ := hj
  dsimp only at heq
  rcases le_total i j with hle | hle
  · have hmod : i ^ 2 ≡ j ^ 2 [MOD p] := heq
    have hdvd : p ∣ j ^ 2 - i ^ 2 :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle 2)).mp hmod
    rw [Nat.sq_sub_sq] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle' := Nat.le_of_dvd (by omega) h1
      omega
    · by_cases h0 : j - i = 0
      · omega
      · have hle' := Nat.le_of_dvd (by omega) h2
        omega
  · have hmod : j ^ 2 ≡ i ^ 2 [MOD p] := heq.symm
    have hdvd : p ∣ i ^ 2 - j ^ 2 :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle 2)).mp hmod
    rw [Nat.sq_sub_sq] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle' := Nat.le_of_dvd (by omega) h1
      omega
    · by_cases h0 : i - j = 0
      · omega
      · have hle' := Nat.le_of_dvd (by omega) h2
        omega

end OMA.Proof_oeis_a060264_R1_H1

theorem OMA.solution : OMA.R_oeis_a060264_R1.H1 := by
  intro n _hn
  dsimp only [OMA.S_oeis_a060264.a, OMA.S_oeis_a060264.firstPrimeAfter]
  have hspec := Nat.find_spec (Nat.exists_infinite_primes (2 * n + 1))
  exact ⟨hspec.2,
    OMA.Proof_oeis_a060264_R1_H1.sq_inj_of_prime_gt_two_mul hspec.2 (Nat.lt_of_succ_le hspec.1)⟩
