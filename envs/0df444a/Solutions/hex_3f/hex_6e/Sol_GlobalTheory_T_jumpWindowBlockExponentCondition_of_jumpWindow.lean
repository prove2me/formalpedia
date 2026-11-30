-- Prove2me | solution 1 for GlobalTheory.T.jumpWindowBlockExponentCondition_of_jumpWindow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:14:57.241853+00:00
-- url     : https://prove2.me/submissions/90806e6c-4456-4bd6-9ebe-3354dfbc87f2

import Mathlib
import Definitions.hex_c2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindow
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_94.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindowStatement
import Theorems.hex_96.hex_ee.Thm_GlobalTheory_BlockWindow_jointTB_of_jumpWindow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (h₁ : ℕ), D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → D.R.t ≤ h₁ → GlobalTheory.BlockWindow.JumpWindow D i r π h₁ → GlobalTheory.BlockWindow.JointTB D HW F i r π h₁ h₁ (GlobalTheory.HubLoc.cBnum (D.nd.l i) h₁ D.R.t (4 * D.R.n * D.R.nV)) := by
  first | exact @GlobalTheory.BlockWindow.jointTB_of_jumpWindow | exact GlobalTheory.BlockWindow.jointTB_of_jumpWindow | (intros; apply GlobalTheory.BlockWindow.jointTB_of_jumpWindow <;> assumption)
end _root_.GlobalTheory.T
