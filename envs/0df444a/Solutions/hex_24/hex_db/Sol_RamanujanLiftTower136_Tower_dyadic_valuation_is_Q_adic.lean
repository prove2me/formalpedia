-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.dyadic_valuation_is_Q_adic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:41:14.665121+00:00
-- url     : https://prove2.me/submissions/a41b8e65-3181-4ca1-920d-cbc2df7281d1

import Definitions.hex_52.hex_44.Def_RLT136_LibB

namespace RamanujanLiftTower136.Tower.EV136
open RamanujanLiftTower136.Tower

/-- `α + 2` is a root of `X^2 - X - 4` in `ℤ_[2]`. -/
lemma root_Z2 : (alpha + 2) ^ 2 - (alpha + 2) - 4 = 0 := by
  linear_combination alpha_spec.1

noncomputable def sk (k : ℕ) : ZMod (2 ^ k) := PadicInt.toZModPow k (alpha + 2)

lemma sk_root (k : ℕ) : sk k ^ 2 - sk k - 4 = 0 := by
  have := congrArg (PadicInt.toZModPow k) root_Z2
  simpa [sk, map_sub, map_pow, map_ofNat] using this

noncomputable def phiK (k : ℕ) : OF →+* ZMod (2 ^ k) := toZMod (2 ^ k) (sk k) (sk_root k)

lemma phiK_surj (k : ℕ) : Function.Surjective (phiK k) := by
  intro x
  refine ⟨(x.val : OF), ?_⟩
  rw [map_natCast]; exact ZMod.natCast_zmod_val x

/-- `α = 2 a'` with `a'` a unit of `ℤ_[2]`. -/
lemma alpha_half : ∃ a : ℤ_[2], alpha = 2 * a ∧ IsUnit a := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 alpha_spec.2
  refine ⟨a, by rw [← ha, mul_comm], ?_⟩
  have h := alpha_spec.1
  rw [← ha] at h
  have h2 : (2 : ℤ_[2]) * (a * (2 * a + 3) - 1) = 0 := by linear_combination h
  have h3 : a * (2 * a + 3) = 1 := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact absurd h4 two_ne_zero
    · linear_combination h4
  exact IsUnit.of_mul_eq_one _ h3

lemma phiK_etaQ (k : ℕ) : phiK k etaQ = PadicInt.toZModPow k (-alpha) := by
  unfold etaQ phiK
  rw [map_sub, map_ofNat]
  have : toZMod (2 ^ k) (sk k) (sk_root k) omegaO = sk k := by
    rw [toZMod_apply]
    have h := coords_eq omegaO 0 1 (by rw [coe_omegaO]; ext <;> simp)
    rw [h.1, h.2]; simp
  rw [this, sk, map_neg, map_add, map_ofNat]; ring

lemma two_pow_zero (k : ℕ) : (2 : ZMod (2 ^ k)) ^ k = 0 := by
  have := ZMod.natCast_self (2 ^ k); push_cast at this; exact this

lemma etaQ_pow_mem_ker (k : ℕ) : phiK k (etaQ ^ k) = 0 := by
  obtain ⟨a, ha, -⟩ := alpha_half
  rw [map_pow, phiK_etaQ, ha, ← map_pow]
  rw [← mul_neg, mul_pow, map_mul, map_pow, map_ofNat,
    two_pow_zero, zero_mul]

lemma cast_phiK (k : ℕ) (z : OF) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (phiK (k + 1) z) = phiK k z := by
  have hs : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (sk (k + 1)) = sk k := by
    unfold sk
    rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow k (k + 1) (Nat.le_succ k)]
  unfold phiK
  rw [toZMod_apply, toZMod_apply, map_add, map_mul, map_intCast, map_intCast, hs]

lemma phi1_eq (z : OF) : (ZMod.castHom (by norm_num : 2 ∣ 2 ^ 1) (ZMod 2)) (phiK 1 z) = cu2 z := by
  rw [cu2_apply]
  have hs : (ZMod.castHom (by norm_num : 2 ∣ 2 ^ 1) (ZMod 2)) (sk 1) = 0 := by
    obtain ⟨a, ha, -⟩ := alpha_half
    unfold sk
    rw [ha, show 2 * a + 2 = (2 : ℤ_[2]) * (a + 1) by ring, map_mul, map_ofNat, map_mul]
    rw [show ((2 : ZMod (2 ^ 1)) : ZMod (2 ^ 1)) = 0 from rfl]; simp
  unfold phiK
  rw [toZMod_apply, map_add, map_mul, map_intCast, map_intCast, hs, mul_zero, add_zero]

lemma half_zero (k : ℕ) (z : ZMod (2 ^ (k + 1))) (h : 2 * z = 0) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) z = 0 := by
  have hv : (2 ^ (k + 1) : ℕ) ∣ 2 * z.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact h
  have hv' : 2 ^ k ∣ z.val := by
    generalize z.val = v at hv
    rw [pow_succ, mul_comm] at hv; exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hv
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]; exact hv'

theorem ker_phiK (k : ℕ) : RingHom.ker (phiK k) = Q ^ k := by
  rw [Q_eq_span, Ideal.span_singleton_pow]
  apply le_antisymm
  · induction k with
    | zero => intro x _; rw [pow_zero, Ideal.span_singleton_one]; trivial
    | succ k ih =>
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hQ : x ∈ Q := by
        rw [mem_Q_iff, ← phi1_eq]
        have : phiK 1 x = 0 := by
          have h1 : ∀ m : ℕ, ∀ z : OF, phiK (m + 1) z = 0 → phiK 1 z = 0 := by
            intro m
            induction m with
            | zero => intro z hz; exact hz
            | succ m ihm =>
              intro z hz
              apply ihm
              rw [← cast_phiK, hz, map_zero]
          exact h1 k x hx
        rw [this, map_zero]
      rw [Q_eq_span, Ideal.mem_span_singleton'] at hQ
      obtain ⟨y, rfl⟩ := hQ
      obtain ⟨a, ha, hu⟩ := alpha_half
      rw [map_mul, phiK_etaQ, ha] at hx
      have hy : phiK k y = 0 := by
        rw [← cast_phiK]
        apply half_zero
        have hu' : IsUnit (PadicInt.toZModPow (k + 1) (-a)) := (hu.neg).map _
        have : PadicInt.toZModPow (k + 1) (-a) * (2 * phiK (k + 1) y) = 0 := by
          rw [← hx, show -(2 * a) = (2 : ℤ_[2]) * (-a) by ring, map_mul, map_ofNat]; ring
        exact (hu'.mul_right_eq_zero).1 this
      have := ih (RingHom.mem_ker.2 hy)
      rw [Ideal.mem_span_singleton'] at this ⊢
      obtain ⟨c, rfl⟩ := this
      exact ⟨c, by ring⟩
  · rw [Ideal.span_le]
    rintro x rfl
    exact etaQ_pow_mem_ker k

noncomputable def residueEquiv (k : ℕ) : OF ⧸ Q ^ k ≃+* ZMod (2 ^ k) :=
  (Ideal.quotEquivOfEq (ker_phiK k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (phiK_surj k))


lemma embed_OF (z : OF) :
    embedDyadic (z : F) = (((cu z : ℤ_[2]) + (cv z : ℤ_[2]) * (alpha + 2) : ℤ_[2]) : ℚ_[2]) := by
  unfold embedDyadic
  rw [c_spec z]
  have h2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.coe_natCast]; norm_num
  push_cast
  rw [h2]
  ring

lemma phiK_eq (k : ℕ) (z : OF) :
    phiK k z = PadicInt.toZModPow k ((cu z : ℤ_[2]) + (cv z : ℤ_[2]) * (alpha + 2)) := by
  unfold phiK
  rw [toZMod_apply, map_add, map_mul, map_intCast, map_intCast]
  rfl

theorem mem_Q_pow_iff (z : OF) (k : ℕ) :
    z ∈ Q ^ k ↔ ‖embedDyadic (z : F)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [embed_OF, PadicInt.padic_norm_e_of_padicInt, ← ker_phiK, RingHom.mem_ker, phiK_eq,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  have := PadicInt.norm_le_pow_iff_mem_span_pow
    ((cu z : ℤ_[2]) + (cv z : ℤ_[2]) * (alpha + 2)) k
  push_cast at this
  exact this.symm

end RamanujanLiftTower136.Tower.EV136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ (z : OF) (k : ℕ), z ∈ Q ^ k ↔ ‖embedDyadic (z : F)‖ ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
    (∀ z : OF, ‖embedDyadic (z : F)‖ ≤ 1) :=
  ⟨RamanujanLiftTower136.Tower.EV136.mem_Q_pow_iff, fun z => by
    have := (RamanujanLiftTower136.Tower.EV136.mem_Q_pow_iff z 0).mp (by simp)
    simpa using this⟩
