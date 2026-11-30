-- Prove2me | solution 1 for GlobalTheory.Chamber.ResM.flipOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:23:15.73938+00:00
-- url     : https://prove2.me/submissions/e7c64ccf-bd87-4137-ab33-d1dbb027f64b

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_T_exists_root_involution_parabolic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}
namespace GlobalTheory.Chamber.ResM
theorem _root_.solution {W : Finset (SV k)} (h : IsPar W) {u : SV k} (hu : u ∉ W) (hp : IsPar (insert u W)) :
    flipOf W u ∉ W ∧ flipOf W u ≠ u ∧ IsPar (insert (flipOf W u) W) ∧ vec u + vec (flipOf W u) ∈ aP W ∧
      flipOf W (flipOf W u) = u := by
  simp only [flipOf, dif_pos h]
  exact Classical.choose_spec (GlobalTheory.T.exists_root_involution_parabolic W h) u hu hp
end GlobalTheory.Chamber.ResM
