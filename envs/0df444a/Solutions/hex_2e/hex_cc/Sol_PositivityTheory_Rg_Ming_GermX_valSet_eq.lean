-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.valSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:31.757236+00:00
-- url     : https://prove2.me/submissions/f9f9e8ce-b089-4fbd-bf9e-34c1f35b95f1

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution (a : k) (c : kˣ) :
    {y : k | valuation k (y - a) ≤ valuation k (c : k)} = (fun y => -a + y) ⁻¹' (c • (𝒪[k] : Set k)) := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change _ ↔ valuation k (((c⁻¹ : kˣ) : k) * (-a + y)) ≤ 1
  have hc : (0 : ValueGroupWithZero k) < valuation k (c : k) := by
    rw [zero_lt_iff, ne_eq, map_eq_zero]
    exact c.ne_zero
  rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, neg_add_eq_sub, inv_mul_le_iff₀ hc, mul_one]
end PositivityTheory.Rg.Ming.GermX
