-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.closed_third_part_of_refined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:43.910838+00:00
-- url     : https://prove2.me/submissions/55dc5775-7854-448b-8264-0b0170075e53

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_20.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_closed_third_part_of_estimates
import Theorems.hex_a8.hex_b8.Thm_Formalism_MainNotions_BridgeLemma_StepsC_of_refined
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
theorem _root_.solution (hS : StepsU3') : ClosedFormWordCount := by
  obtain ⟨c₁, cb, A₂, cε, hc₁, hcb, hA₂, hcε, hcε2, hS⟩ := hS
  refine closed_third_part_of_estimates ⟨c₁, cb, A₂ + 1, hc₁, hcb, by linarith, fun Cres A Cb hA => ?_⟩
  obtain ⟨C₁, n₀, C₀, hC₁, hS⟩ := hS Cres A Cb hA
  obtain ⟨C₂, hR⟩ := StepsC_of_refined cε C₁ c₁ A A₂ hcε hcε2 hC₁ hc₁ hA hA₂
  refine ⟨max n₀ 1, max C₀ C₂, fun n₀' hn C hC D hadm hdec hb => ?_⟩
  exact hR D n₀' C cb (le_trans (le_max_right _ _) hn) (le_trans (le_max_right _ _) hC) hdec
    (hS n₀' (le_trans (le_max_left _ _) hn) C (le_trans (le_max_left _ _) hC) D hadm hdec hb)
end Formalism.MainNotions.BridgeLemma
