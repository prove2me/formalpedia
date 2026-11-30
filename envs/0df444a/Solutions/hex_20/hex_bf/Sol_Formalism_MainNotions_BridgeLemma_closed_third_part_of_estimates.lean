-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.closed_third_part_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:55.12003+00:00
-- url     : https://prove2.me/submissions/9241cb4e-01b5-4db4-8f2b-7c03734796d7

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_ea.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_third_bound_of_estimates
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hS : ClosedThirdTermEstimates) : ClosedFormWordCount := by
  obtain ⟨c₁, cb, A₁, hc₁, hcb, hA₁, hS⟩ := hS
  obtain ⟨c', hc', n₁, h⟩ := third_bound_of_estimates c₁ A₁ hc₁ hA₁
  refine ⟨c', cb, hc', hcb, fun Cres A Cb hA => ?_⟩
  obtain ⟨C₁, h⟩ := h Cb
  obtain ⟨n₀, C₀, hS⟩ := hS Cres A Cb hA
  refine ⟨max n₀ n₁, max C₀ C₁, fun C hC D => ?_⟩
  exact h D Cres _ A C cb (le_max_right _ _) (le_trans (le_max_right _ _) hC)
    (hS _ (le_max_left _ _) C (le_trans (le_max_left _ _) hC) D)
end Formalism.MainNotions.BridgeLemma
