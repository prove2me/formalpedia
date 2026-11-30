-- Prove2me | solution 1 for GlobalTheory.JointHarm.dnOp_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:58:22.582939+00:00
-- url     : https://prove2.me/submissions/a56c7a74-01cf-45a9-88d0-f5d2445f4f0a

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_8e.hex_ef.Thm_GlobalTheory_JointHarm_dnOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s)
    (hP : P.IsHomogeneous d) : (dnOp M P).IsHomogeneous (d - 2) := by
  rw [dnOp_apply]
  refine IsHomogeneous.sum _ _ _ fun l _ => IsHomogeneous.sum _ _ _ fun l' _ => ?_
  split_ifs
  · exact isHomogeneous_zero _ _ _
  · exact (homogeneousSubmodule _ ℂ (d - 2)).smul_mem _ (hP.pderiv.pderiv)
end GlobalTheory.JointHarm
