-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertRegularisedThresholdControlsRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:20:19.863132+00:00
-- url     : https://prove2.me/submissions/79d9c7a2-d023-4fee-bed2-9941af47cda3

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- Finite regularised moving-threshold integral controls the unregularised Bertoin ratio. -/
theorem solution (mu : Measure Real) (A : Real → Real) (T C : Real)
    (hT : 0 < T) (hT1 : T ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ x ∈ Ioo (0 : Real) 1, 0 < A x ∧ x/A x ≤ C)
    (hfin : (∫⁻ x in Ioo (0 : Real) 1,
      ENNReal.ofReal (min T (x/(4*(A x+x)))) ∂mu) < ⊤) :
    (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x / ENNReal.ofReal (A x) ∂mu) < ⊤ := by
  let K := 4*(1+C)/T
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (x : Real) (hx : x ∈ Ioo (0 : Real) 1) :
      x/A x ≤ K * min T (x/(4*(A x+x))) := by
    obtain ⟨ha,hb⟩ := hA x hx
    let r := x/(4*(A x+x))
    have hx0 : 0 < x := hx.1
    have hr : 0 ≤ r := div_nonneg hx.1.le (by positivity)
    have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith [hx.1,ha])
    have hmin : T*r ≤ min T r := le_min
      (by nlinarith [mul_le_mul_of_nonneg_left hr1 hT.le])
      (by nlinarith [mul_le_mul_of_nonneg_right hT1 hr])
    have he : x/A x = 4*(1+x/A x)*r := by
      dsimp [r]
      field_simp [ne_of_gt ha,ne_of_gt (add_pos ha hx0)]
      <;> ring
    calc
      _ = 4*(1+x/A x)*r := he
      _ ≤ 4*(1+C)*r := by gcongr
      _ = K*(T*r) := by
        dsimp [K]
        field_simp [ne_of_gt hT]
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hK
  have hi : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x / ENNReal.ofReal (A x) ∂mu) ≤
      ∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal K *
        ENNReal.ofReal (min T (x/(4*(A x+x)))) ∂mu := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← ENNReal.ofReal_div_of_pos (hA x hx).1,← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hpoint x hx)
  apply lt_of_le_of_lt hi
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
