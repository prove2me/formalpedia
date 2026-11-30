-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.coeff_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:00:31.770618+00:00
-- url     : https://prove2.me/submissions/5573163a-285b-4cf0-9621-5158e1ddc996

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (a b r : ℂ) (p : ℂ[X]) :
    (diff a b r p).coeff p.natDegree = (a - b) * p.leadingCoeff := by
  unfold diff
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_taylor_natDegree, coeff_natDegree]
  ring
end GlobalTheory.TranslateSpan
