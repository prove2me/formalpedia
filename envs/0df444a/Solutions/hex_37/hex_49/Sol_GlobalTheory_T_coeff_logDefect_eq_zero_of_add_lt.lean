-- Prove2me | solution 1 for GlobalTheory.T.coeff_logDefect_eq_zero_of_add_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:31.121011+00:00
-- url     : https://prove2.me/submissions/065d27a8-e156-476d-8038-0fc8e9b1cf34

import Mathlib
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZero
import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZeroStatement
import Theorems.hex_3d.hex_8d.Thm_GlobalTheory_LogU_logDefect_coeff_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n i j : ℕ), i + j < n → MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (GlobalTheory.LogU.logDefect n) = 0 := by
  first | (exact @GlobalTheory.LogU.logDefect_coeff_eq_zero) | (exact GlobalTheory.LogU.logDefect_coeff_eq_zero) | (intros; apply GlobalTheory.LogU.logDefect_coeff_eq_zero  <;> assumption)
end _root_.GlobalTheory.T
