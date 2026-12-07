-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.one_add_abs_le_two_mul_exp_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:24.334493+00:00
-- url     : https://prove2.me/submissions/ab6e4344-16a0-4995-931a-29c41cb434ff

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_96.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierContinuationDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (x : ℝ) : 1 + |x| ≤ 2 * Real.exp (x ^ 2) := by
  have h1 : x ^ 2 + 1 ≤ Real.exp (x ^ 2) := Real.add_one_le_exp _
  have h2 : |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  nlinarith [sq_nonneg x]
end GlobalTheory.CompanionTheory.HalfWeight
