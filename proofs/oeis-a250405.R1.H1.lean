import OMAReductions.R_oeis_a250405_R1
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

-- Step oeis-a250405.R1.H1: hypothesis H1 of reduction oeis-a250405.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a250405_R1_H1

open OMA.S_oeis_a250405

private lemma sq_step {a b : ZMod 65537} {e e' : ℕ} (he : e' = 2 * e)
    (h1 : (3 : ZMod 65537) ^ e = a) (h2 : a * a = b) : (3 : ZMod 65537) ^ e' = b := by
  rw [he, show 2 * e = e + e by omega, pow_add, h1, h2]

private lemma prime_65537 : Nat.Prime 65537 := by
  have s0 : (3 : ZMod 65537) ^ 1 = 3 := by norm_num
  have s1 := sq_step (e' := 2) rfl s0 (b := 9) (by decide)
  have s2 := sq_step (e' := 4) rfl s1 (b := 81) (by decide)
  have s3 := sq_step (e' := 8) rfl s2 (b := 6561) (by decide)
  have s4 := sq_step (e' := 16) rfl s3 (b := 54449) (by decide)
  have s5 := sq_step (e' := 32) rfl s4 (b := 61869) (by decide)
  have s6 := sq_step (e' := 64) rfl s5 (b := 19139) (by decide)
  have s7 := sq_step (e' := 128) rfl s6 (b := 15028) (by decide)
  have s8 := sq_step (e' := 256) rfl s7 (b := 282) (by decide)
  have s9 := sq_step (e' := 512) rfl s8 (b := 13987) (by decide)
  have s10 := sq_step (e' := 1024) rfl s9 (b := 8224) (by decide)
  have s11 := sq_step (e' := 2048) rfl s10 (b := 65529) (by decide)
  have s12 := sq_step (e' := 4096) rfl s11 (b := 64) (by decide)
  have s13 := sq_step (e' := 8192) rfl s12 (b := 4096) (by decide)
  have s14 := sq_step (e' := 16384) rfl s13 (b := 65281) (by decide)
  have h1 : (3 : ZMod 65537) ^ 32768 = -1 := sq_step (e' := 32768) rfl s14 (b := -1) (by decide)
  rw [Nat.prime_def_minFac]
  constructor
  · omega
  · by_contra hne
    set q := Nat.minFac 65537 with hq_def
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ 65537 := Nat.minFac_dvd 65537
    have hq_lt : q < 65537 := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
    have hq_odd : q ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      omega
    have hq_ne3 : q ≠ 3 := by
      intro h3
      rw [h3] at hq_dvd
      omega
    have : Fact q.Prime := ⟨hq_prime⟩
    have h3_ne0 : (3 : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
      have hle : q ≤ 3 := Nat.le_of_dvd (by omega) hd
      have h2le := hq_prime.two_le
      omega
    have hcast : (3 : ZMod q) ^ 32768 = -1 := by
      have h := congrArg (ZMod.castHom hq_dvd (ZMod q)) h1
      simpa [map_pow, map_neg, map_one, map_ofNat] using h
    have hpow2 : (3 : ZMod q) ^ 65536 = 1 := by
      rw [show (65536 : ℕ) = 32768 * 2 by norm_num, pow_mul, hcast]
      norm_num
    have hord : orderOf (3 : ZMod q) = 65536 := by
      have hdvd : orderOf (3 : ZMod q) ∣ 2 ^ 16 := by
        rw [show (2 : ℕ) ^ 16 = 65536 by norm_num]
        exact orderOf_dvd_of_pow_eq_one hpow2
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hk16 : k = 16 := by
        by_contra hk_ne
        have hk_le15 : k ≤ 15 := by omega
        have hdvd15 : orderOf (3 : ZMod q) ∣ 32768 := by
          rw [hk_eq, show (32768 : ℕ) = 2 ^ 15 by norm_num]
          exact Nat.pow_dvd_pow 2 hk_le15
        have h1' : (3 : ZMod q) ^ 32768 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd15
        rw [hcast] at h1'
        have h2zero : (2 : ZMod q) = 0 := by
          have : (-1 : ZMod q) + 1 = 1 + 1 := congrArg (· + 1) h1'
          simpa [one_add_one_eq_two] using this.symm
        have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
        have hle2 : q ≤ 2 := Nat.le_of_dvd (by omega) hd2
        have h2le := hq_prime.two_le
        omega
      rw [hk_eq, hk16]; norm_num
    have hflt : (3 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3_ne0
    have hdvd_q : 65536 ∣ q - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hflt
    have hq_pos : 0 < q - 1 := by
      have := hq_prime.two_le
      omega
    have hle : 65536 ≤ q - 1 := Nat.le_of_dvd hq_pos hdvd_q
    omega

private lemma divisors_mul_prime {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    (Nat.divisors (a * p)).val = (Nat.divisors a).val + (Nat.divisors a).val.map (· * p) := by
  have hdisj : Disjoint (Nat.divisors a) ((Nat.divisors a).image (· * p)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨d, _, rfl⟩ := hx2
    have hda : d * p ∣ a := (Nat.mem_divisors.mp hx1).1
    have hpa : p ∣ a := dvd_trans (dvd_mul_left p d) hda
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (dvd_refl p))
  have hunion : Nat.divisors (a * p) = Nat.divisors a ∪ (Nat.divisors a).image (· * p) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hx, hap⟩
      by_cases hpx : p ∣ x
      · obtain ⟨d, rfl⟩ := hpx
        right
        refine ⟨d, ⟨?_, ha⟩, mul_comm d p⟩
        exact (mul_dvd_mul_iff_right hp.ne_zero).mp (by rwa [mul_comm])
      · left
        have hcopx : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
        exact ⟨hcopx.dvd_of_dvd_mul_right hx, ha⟩
    · rintro (⟨hxa, _⟩ | ⟨d, ⟨hda, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hxa p, mul_ne_zero ha hp.ne_zero⟩
      · exact ⟨mul_dvd_mul_right hda p, mul_ne_zero ha hp.ne_zero⟩
  have hinj : Function.Injective (· * p) := mul_left_injective₀ hp.ne_zero
  rw [hunion, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val,
    Finset.image_val_of_injOn (hinj.injOn)]

private lemma fermat_step {a p m : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hpm : p = 2 ^ m + 1)
    (hcop : Nat.Coprime a p)
    (hprev : (Nat.divisors a).val.map Nat.totient = (Finset.range m).val.map (2 ^ ·)) :
    (Nat.divisors (a * p)).val.map Nat.totient = (Finset.range (2 * m)).val.map (2 ^ ·) := by
  rw [divisors_mul_prime ha hp hcop, Multiset.map_add, hprev, Multiset.map_map]
  have hmap2 : (Nat.divisors a).val.map (Nat.totient ∘ (· * p)) =
      ((Nat.divisors a).val.map Nat.totient).map (· * 2 ^ m) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro d hd
    have hda : d ∣ a := (Nat.mem_divisors.mp (Finset.mem_def.mpr hd)).1
    have hcd : Nat.Coprime d p := hcop.coprime_dvd_left hda
    simp only [Function.comp_apply]
    rw [Nat.totient_mul hcd, Nat.totient_prime hp, hpm, Nat.add_sub_cancel]
  rw [hmap2, hprev, Multiset.map_map]
  have hshift : (Finset.range m).val.map ((· * 2 ^ m) ∘ (2 ^ ·)) =
      (Finset.range m).val.map (fun i => 2 ^ (m + i)) := by
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply, ← pow_add, add_comm]
  rw [hshift]
  have hrange : (Finset.range (2 * m)).val =
      (Finset.range m).val + (Finset.range m).val.map (m + ·) := by
    rw [show 2 * m = m + m by omega, Finset.range_add]
    have hdisj : Disjoint (Finset.range m) ((Finset.range m).map (addLeftEmbedding m)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_map] at hx2
      obtain ⟨y, _, rfl⟩ := hx2
      simp [addLeftEmbedding] at hx1
    rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Finset.map_val]
    rfl
  rw [hrange, Multiset.map_add, Multiset.map_map]
  rfl

private lemma properDivisors_two_pow (n : ℕ) :
    (Nat.properDivisors (2 ^ n)).val = (Finset.range n).val.map (2 ^ ·) := by
  have h1 : Nat.properDivisors (2 ^ n) = (Finset.range n).image (2 ^ ·) := by
    ext x
    simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      refine ⟨k, ?_, rfl⟩
      by_contra hge
      have hkeq : k = n := by omega
      subst hkeq
      exact lt_irrefl _ hlt
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.pow_dvd_pow 2 (le_of_lt hk), Nat.pow_lt_pow_right (by omega) hk⟩
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k) :=
    Nat.pow_right_injective (by omega)
  rw [h1, Finset.image_val_of_injOn (hinj.injOn)]

end OMA.Proof_oeis_a250405_R1_H1

theorem OMA.solution : OMA.R_oeis_a250405_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  have h0 : (Nat.divisors 1).val.map Nat.totient = (Finset.range 1).val.map (2 ^ ·) := by
    simp
  have h1 := OMA.Proof_oeis_a250405_R1_H1.fermat_step (a := 1) (p := 3) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0
  rw [show 1 * 3 = 3 by norm_num, show 2 * 1 = 2 by norm_num] at h1
  have h2 := OMA.Proof_oeis_a250405_R1_H1.fermat_step (a := 3) (p := 5) (m := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  rw [show 3 * 5 = 15 by norm_num, show 2 * 2 = 4 by norm_num] at h2
  have h3 := OMA.Proof_oeis_a250405_R1_H1.fermat_step (a := 15) (p := 17) (m := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  rw [show 15 * 17 = 255 by norm_num, show 2 * 4 = 8 by norm_num] at h3
  have h4 := OMA.Proof_oeis_a250405_R1_H1.fermat_step (a := 255) (p := 257) (m := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
  rw [show 255 * 257 = 65535 by norm_num, show 2 * 8 = 16 by norm_num] at h4
  have h5 := OMA.Proof_oeis_a250405_R1_H1.fermat_step (a := 65535) (p := 65537) (m := 16)
    (by norm_num) OMA.Proof_oeis_a250405_R1_H1.prime_65537 (by norm_num) (by norm_num) h4
  rw [show 65535 * 65537 = 4294967295 by norm_num, show 2 * 16 = 32 by norm_num] at h5
  rw [h5, show (4294967295 + 1 : ℕ) = 2 ^ 32 by norm_num,
    OMA.Proof_oeis_a250405_R1_H1.properDivisors_two_pow 32]
