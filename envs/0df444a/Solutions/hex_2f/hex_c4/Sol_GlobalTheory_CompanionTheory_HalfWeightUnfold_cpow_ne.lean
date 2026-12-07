-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightUnfold.cpow_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:58.751428+00:00
-- url     : https://prove2.me/submissions/3456e09a-873e-4551-8d9c-20c6ebdd0520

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
theorem _root_.solution {Q : ℂ} (hQ : Q ≠ 0) (x : ℂ) : Q ^ x ≠ 0 := by
  rw [cpow_def_of_ne_zero hQ]; exact exp_ne_zero _
end GlobalTheory.CompanionTheory.HalfWeightUnfold
