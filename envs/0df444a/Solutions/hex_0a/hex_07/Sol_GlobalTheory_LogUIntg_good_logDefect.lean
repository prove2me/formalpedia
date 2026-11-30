-- Prove2me | solution 1 for GlobalTheory.LogUIntg.good_logDefect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:35.471924+00:00
-- url     : https://prove2.me/submissions/53e49b25-9898-4b7c-8029-241221d09ad2

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
import Theorems.hex_21.hex_9e.Thm_GlobalTheory_LogUIntg_good_sub
import Theorems.hex_8a.hex_4a.Thm_GlobalTheory_LogUIntg_good_C_mul_pow_u
import Theorems.hex_ee.hex_cc.Thm_GlobalTheory_LogUIntg_logPolynomialDefectDivisible_C_mul_X_zero_pow
import Theorems.hex_b7.hex_17.Thm_GlobalTheory_LogUIntg_logPolynomialDefectDivisible_C_mul_X_one_pow
import Theorems.hex_48.hex_0f.Thm_GlobalTheory_LogUIntg_good_truncLogF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg
namespace GlobalTheory.LogUIntg
theorem _root_.solution (n : ℕ) : Good n (logDefect n) := by
  unfold logDefect
  refine good_sub (good_sub ?_ ?_) ?_
  · exact good_truncLogF n _ fun K h1 h2 => good_C_mul_pow_u n K h1 h2
  · exact good_truncLogF n _ fun K h1 h2 => logPolynomialDefectDivisible_C_mul_X_zero_pow n K h1 h2
  · exact good_truncLogF n _ fun K h1 h2 => logPolynomialDefectDivisible_C_mul_X_one_pow n K h1 h2
end GlobalTheory.LogUIntg
