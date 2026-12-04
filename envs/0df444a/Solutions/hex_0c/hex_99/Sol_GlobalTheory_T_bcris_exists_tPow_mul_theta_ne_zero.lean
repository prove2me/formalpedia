-- Prove2me | solution 1 for GlobalTheory.T.bcris_exists_tPow_mul_theta_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:24:39.609495+00:00
-- url     : https://prove2.me/submissions/7e227936-7829-4ecb-adbe-b79e9316ce48

import Mathlib
import Definitions.hex_14.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisExistsTPowMulThetaNeZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisExistsTPowMulThetaNeZeroStatement
import Theorems.hex_b5.hex_8e.Thm_GlobalTheory_MemLoc_RegDivide_exists_divide


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (C : Core l) (b : Per.Bcris l), b ≠ 0 → ∃ (m n : ℕ) (b' : Per.Bcris l) (y : Per.BdRp l), b * C.tB ^ m = C.tB ^ n * b' ∧ C.ι b' = algebraMap (Per.BdRp l) (Per.BdR l) y ∧ Per.θD l y ≠ 0 := by
  first | exact @GlobalTheory.MemLoc.RegDivide.exists_divide | exact GlobalTheory.MemLoc.RegDivide.exists_divide | (intros; apply GlobalTheory.MemLoc.RegDivide.exists_divide <;> assumption)
end _root_.GlobalTheory.T
