-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightUnfold.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:42.214112+00:00
-- url     : https://prove2.me/submissions/c5b7d866-c701-4d51-adc7-a92d51208132

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold
namespace GlobalTheory.CompanionTheory.HalfWeightUnfold
theorem _root_.solution (Xd Pd Cd A T Y g Dh Rc Q n KU Kwi Lm Lp dm dp Kv : ℂ) (h1 : Xd * Pd = Cd)
    (h2 : Q * Rc * n = KU * Kwi) (h3 : Lm * Lp = 1) (h4 : dm * dp = Dh) (h5 : Kv = Lp * dp * KU) :
    (Xd * Q * A) * (Pd * g * Dh * Rc * T) * (Y * n) =
      A * T * (Y * Lm * Kwi) * (Cd * dm * g * Kv) := by
  subst h1 h5 h4
  linear_combination (Xd * Pd * A * g * (dm * dp) * T * Y) * h2 -
    (A * T * Y * Kwi * Xd * Pd * dm * g * dp * KU) * h3
end GlobalTheory.CompanionTheory.HalfWeightUnfold
