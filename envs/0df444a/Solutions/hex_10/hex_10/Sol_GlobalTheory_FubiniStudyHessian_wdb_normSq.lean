-- Prove2me | solution 1 for GlobalTheory.FubiniStudyHessian.wdb_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T16:31:14.265228+00:00
-- url     : https://prove2.me/submissions/f058ba94-8772-4677-80f9-c2d8f51bd8da

import Mathlib
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_b8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianLogOneAddNormSq
import Theorems.hex_53.hex_6c.Thm_GlobalTheory_FubiniStudyHessian_differentiableAt_normSq
import Theorems.hex_09.hex_e9.Thm_GlobalTheory_FubiniStudyHessian_wd_normSq
import Theorems.hex_9a.hex_d7.Thm_ReciprocityTheory_L2DbarEstimates_wdb_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FubiniStudyHessian
open ReciprocityTheory.L2DbarEstimates
open scoped ComplexConjugate
variable {n : ℕ}
namespace GlobalTheory.FubiniStudyHessian
theorem _root_.solution (j : Fin n) (x : V n) :
    wdb n j (fun w : V n => ((‖w‖ ^ 2 : ℝ) : ℂ)) x = x j := by
  rw [wdb_ofReal (differentiableAt_normSq x), wd_normSq, Complex.conj_conj]
end GlobalTheory.FubiniStudyHessian
