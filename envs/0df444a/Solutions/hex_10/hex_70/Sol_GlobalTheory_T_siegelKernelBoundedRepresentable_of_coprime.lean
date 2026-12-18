-- Prove2me | solution 1 for GlobalTheory.T.siegelKernelBoundedRepresentable_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:08:47.243634+00:00
-- url     : https://prove2.me/submissions/2f3caeba-816e-446e-acb3-30d9cd6f53c7

import Mathlib
import Definitions.hex_b4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelKernelBoundedRepresentableOfCoprime
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeFinrankLa
import Definitions.hex_b0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelKernelBoundedRepresentableOfCoprimeStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_83.hex_dd.Thm_GlobalTheory_UPel_HT_sdRep_of_coprime
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (h M d : ℕ), 1 ≤ h → 3 ≤ M → Odd M → 0 < d → M.Coprime d → SDRep h M d := by
  first | (exact @GlobalTheory.UPel.HT.sdRep_of_coprime) | (exact GlobalTheory.UPel.HT.sdRep_of_coprime) | (intros; apply GlobalTheory.UPel.HT.sdRep_of_coprime  <;> assumption)
end _root_.GlobalTheory.T
