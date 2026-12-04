-- Prove2me | solution 1 for GlobalTheory.T.unipotentLowerRowsLeviSet_closed_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:45:06.485701+00:00
-- url     : https://prove2.me/submissions/9c33a5a7-3b3e-4ad9-987e-d736386b6716

import Mathlib
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
import Theorems.hex_87.hex_c1.Thm_GlobalTheory_JSW_levSet_closed_subgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n r : ℕ), (∀ g ∈ levSet n r, ∀ h ∈ levSet n r, g * h ∈ levSet n r) ∧ (∀ g ∈ levSet n r, g⁻¹ ∈ levSet n r) ∧ (∀ u ∈ GlobalTheory.SmGL.unipB ℂ (Fin n), u ∈ levSet n r) ∧ IsClosed (levSet n r) := by
  first | exact @GlobalTheory.JSW.levSet_closed_subgroup | exact GlobalTheory.JSW.levSet_closed_subgroup | (intros; apply GlobalTheory.JSW.levSet_closed_subgroup <;> assumption)
end _root_.GlobalTheory.T
