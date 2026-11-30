-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.construction_rounding_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:37.691976+00:00
-- url     : https://prove2.me/submissions/5a42e0dd-1544-4029-a6b4-72dc75299d0d

import Theorems.hex_54.hex_e7.Thm_CKKSPrecision_FourierUnits_lemma_4_1
import Theorems.hex_9a.hex_99.Thm_CKKSPrecision_FourierUnits_Aux_slots_tau_zpow
import Theorems.hex_96.hex_db.Thm_CKKSPrecision_FourierUnits_Aux_conjugateProduct_unit
import Theorems.hex_32.hex_ed.Thm_CKKSPrecision_FourierUnits_Aux_circulant_solve

set_option autoImplicit false

noncomputable section

namespace CKKSMain

open CKKSPrecision.FourierUnits

lemma initialUnit_ne_zero (r : ℕ+) (hr : 2 ≤ (r : ℕ)) : initialUnit r ≠ 0 := by
  have hz : IsPrimitiveRoot (zeta (conductor r)) ((conductor r : ℕ)) :=
    IsCyclotomicExtension.zeta_spec _ ℚ _
  have hm : ((conductor r : ℕ)) = 4 * (r : ℕ) := rfl
  have hz0 : zeta (conductor r) ≠ 0 := hz.ne_zero (by rw [hm]; omega)
  unfold initialUnit c
  refine mul_ne_zero (zpow_ne_zero _ hz0) (div_ne_zero ?_ ?_)
  · intro h
    have h5 : zeta (conductor r) ^ 5 = 1 := (sub_eq_zero.mp h).symm
    have := (hz.pow_eq_one_iff_dvd 5).mp h5
    rw [hm] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · intro h
    have h1 : zeta (conductor r) = 1 := (sub_eq_zero.mp h).symm
    have := (hz.pow_eq_one_iff_dvd 1).mp (by simp [h1])
    rw [hm] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega

lemma slotLog_conjugateProduct (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (n : Fin (r : ℕ) → ℤ) (j : Fin (r : ℕ)) :
    slotLog r (conjugateProduct r n) j = ∑ k, (n k : ℝ) * ell r (j - k) := by
  unfold slotLog Log conjugateProduct
  rw [map_prod, norm_prod]
  have hfac : ∀ k : Fin (r : ℕ), slots r j ((((tau r) ^ (-(k.val : ℤ))) (initialUnit r)) ^ n k) =
      (slots r (j - k) (initialUnit r)) ^ n k := by
    intro k
    rw [map_zpow₀]
    congr 1
    apply CKKSPrecision.FourierUnits.Aux.slots_tau_zpow r hr hp
    rw [Fin.sub_def]
    simp only [Int.ModEq]
    push_cast
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hk : (k : ℕ) ≤ (r : ℕ) := k.isLt.le
    rw [Nat.cast_sub hk]
    have : (((r : ℕ) : ℤ) - (k : ℕ)) + ((j : ℕ) : ℤ) = ((j : ℕ) : ℤ) + -((k : ℕ) : ℤ) + (r : ℕ) := by ring
    rw [this, Int.add_emod_right]
  simp_rw [hfac, norm_zpow]
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin (r : ℕ))),
      ‖slots r (j - k) (initialUnit r)‖ ^ n k ≠ 0 := by
    intro k _
    apply zpow_ne_zero
    rw [norm_ne_zero_iff]
    exact (map_ne_zero _).mpr (initialUnit_ne_zero r hr)
  rw [Real.log_prod hne, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.log_zpow]
  unfold ell slotLog Log
  ring

end CKKSMain

open CKKSPrecision.FourierUnits CKKSMain in
theorem solution (r : ℕ+) (hr : 2 ≤ (r : ℕ))
    (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (t : Fin (r : ℕ) → ℝ) (ht : t ∈ H (Fin (r : ℕ))) :
    (∀ j : Fin (r : ℕ), (inverseCoefficients r t j).im = 0) ∧
      (∃ u : (R (conductor r))ˣ,
        ((u : R (conductor r)) : K (conductor r)) = constructed r t) ∧
      ‖slotLog r (constructed r t) - t‖ ≤ roundingConstant r := by
  have h41 := CKKSPrecision.FourierUnits.lemma_4_1 r hr hp
  obtain ⟨hreal, hsol⟩ := CKKSPrecision.FourierUnits.Aux.circulant_solve r (ell r) h41.2.2 t ht
  refine ⟨fun j => hreal j, CKKSPrecision.FourierUnits.Aux.conjugateProduct_unit r hr hp _, ?_⟩
  have hC : 0 ≤ roundingConstant r := by
    unfold roundingConstant
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => abs_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hC]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold constructed
  rw [slotLog_conjugateProduct r hr hp, ← hsol j, ← Finset.sum_sub_distrib]
  set a : Fin (r : ℕ) → ℝ := fun k => (inverseFourier r (fun k => if k.val = 0 then 0 else
      CKKSPrecision.FourierUnits.fourier r (fun i => (t i : ℂ)) k /
        CKKSPrecision.FourierUnits.fourier r (fun i => (ell r i : ℂ)) k) k).re with ha
  have hround : ∀ k, |((roundedCoefficients r t k : ℤ) : ℝ) - a k| ≤ 1 / 2 := by
    intro k
    have h1 := Int.floor_le (realCoefficients r t k + 1 / 2)
    have h2 := Int.lt_floor_add_one (realCoefficients r t k + 1 / 2)
    have hk : realCoefficients r t k = a k := rfl
    unfold roundedCoefficients
    rw [abs_le]; constructor <;> linarith
  calc |∑ k, ((roundedCoefficients r t k : ℝ) * ell r (j - k) - ell r (j - k) * a k)|
      ≤ ∑ k, |(roundedCoefficients r t k : ℝ) * ell r (j - k) - ell r (j - k) * a k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (1 / 2) * |ell r (j - k)| := by
        apply Finset.sum_le_sum
        intro k _
        rw [show (roundedCoefficients r t k : ℝ) * ell r (j - k) - ell r (j - k) * a k =
          ell r (j - k) * ((roundedCoefficients r t k : ℝ) - a k) by ring, abs_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hround k) (abs_nonneg _)
    _ = roundingConstant r := by
        unfold roundingConstant
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun _ => rfl)
