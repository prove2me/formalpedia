-- Prove2me | solution 1 for GlobalTheory.SkodaIter.good_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:09.726744+00:00
-- url     : https://prove2.me/submissions/0937c8b5-68f8-4263-b370-bb248be1fc4c

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_e8.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Theorems.hex_3e.hex_38.Thm_GlobalTheory_SkodaIter_integrand_aemeasurable
import Theorems.hex_b4.hex_68.Thm_GlobalTheory_SkodaIter_integrand_add_le
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace GlobalTheory.SkodaIter
theorem _root_.solution (hU : IsOpen U) {s : Fin n → V n → ℂ}
    (hs : ∀ k, DifferentiableOn ℂ (s k) U) {ph : V n → ℝ} (hph : ContinuousOn ph U) (t : ℝ)
    {ι : Type*} (G : ι → V n → ℂ) (T : Finset ι)
    (hG : ∀ i, DifferentiableOn ℂ (G i) U ∧ ∫⁻ z in U, integrand s ph t (G i) z < ⊤) :
    DifferentiableOn ℂ (fun y => ∑ i ∈ T, G i y) U ∧
      ∫⁻ z in U, integrand s ph t (fun y => ∑ i ∈ T, G i y) z < ⊤ := by
  classical
  refine Finset.induction_on T ?_ ?_
  · refine ⟨by simpa using (differentiableOn_const (c := (0:ℂ)) (s := U)), ?_⟩
    simp [integrand]
  · intro i T hi ih
    obtain ⟨hd, hint⟩ := ih
    have hdi := (hG i).1
    have hfin := (hG i).2
    simp only [Finset.sum_insert hi]
    refine ⟨hdi.add hd, ?_⟩
    calc ∫⁻ z in U, integrand s ph t (fun y => G i y + ∑ j ∈ T, G j y) z
        ≤ ∫⁻ z in U, (2 * integrand s ph t (G i) z + 2 * integrand s ph t (fun y => ∑ j ∈ T, G j y) z) :=
          lintegral_mono (fun z => integrand_add_le s ph t _ _ z)
      _ = 2 * (∫⁻ z in U, integrand s ph t (G i) z) + 2 * (∫⁻ z in U, integrand s ph t (fun y => ∑ j ∈ T, G j y) z) := by
          rw [lintegral_add_left' ((integrand_aemeasurable hU hs hph t hdi).const_mul 2),
            lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ < ⊤ := by
          apply ENNReal.add_lt_top.2
          constructor <;> apply ENNReal.mul_lt_top <;> first | assumption | simp
end GlobalTheory.SkodaIter
