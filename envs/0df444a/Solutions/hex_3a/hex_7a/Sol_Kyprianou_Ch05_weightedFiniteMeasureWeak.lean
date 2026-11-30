-- Prove2me | solution 1 for Kyprianou.Ch05.weightedFiniteMeasureWeak
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:42.910889+00:00
-- url     : https://prove2.me/submissions/6370e309-9e86-488f-9602-1bd4d39e518c

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Weighting by a bounded positive continuous function preserves weak convergence. -/
theorem solution
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hconv : ∀ f : Real → Real, Continuous f → Tendsto
      (fun i => ∫ z, f z ∂(N i)) l (nhds (∫ z, f z ∂ R)))
    (c : Real) (hc : 0 < c) :
    ∃ (A : I → FiniteMeasure Real) (B : FiniteMeasure Real),
      (∀ i, (A i : Measure Real) = (N i).withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹))) ∧
      (B : Measure Real) = R.withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹)) ∧
      Tendsto A l (nhds B) := by
  let w : Real → Real := fun z => (max z c)⁻¹
  have hw : Continuous w := (continuous_id.max continuous_const).inv₀
    (fun z => ne_of_gt (hc.trans_le (le_max_right z c)))
  have hw0 (z : Real) : 0 ≤ w z := inv_nonneg.mpr (hc.le.trans (le_max_right z c))
  have hwB (z : Real) : ‖w z‖ ≤ c⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
    simpa only [w, one_div] using one_div_le_one_div_of_le hc (le_max_right z c)
  letI (i : I) : IsFiniteMeasure (N i) := ⟨lt_top_iff_ne_top.mpr (hfin i)⟩
  letI : IsFiniteMeasure R := ⟨lt_top_iff_ne_top.mpr hfinR⟩
  let W (μ : Measure Real) [IsFiniteMeasure μ] : FiniteMeasure Real :=
    ⟨μ.withDensity (fun z => ENNReal.ofReal (w z)),
      isFiniteMeasure_withDensity_ofReal
        (Integrable.of_bound hw.aestronglyMeasurable c⁻¹ (ae_of_all μ hwB)).2⟩
  refine ⟨fun i => W (N i), W R, fun i => rfl, rfl, ?_⟩
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (μ : Measure Real) [IsFiniteMeasure μ] :
      (∫ z, f z ∂(W μ : Measure Real)) = ∫ z, w z * f z ∂μ := by
    change (∫ z, f z ∂(μ.withDensity (fun z => ENNReal.ofReal (w z)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (ae_of_all μ (fun z => ENNReal.ofReal_lt_top))]
    congr 1
    funext z
    rw [ENNReal.toReal_ofReal (hw0 z), smul_eq_mul]
  simpa only [he] using hconv (fun z => w z * f z) (hw.mul f.continuous)
