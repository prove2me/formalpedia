-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unfolding.Tz11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:59.102654+00:00
-- url     : https://prove2.me/submissions/ccad1087-77b7-45dd-b463-4be171c87dbf

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne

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
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}
namespace GlobalTheory.CompanionTheory.Unfolding
theorem _root_.solution (n : ℤ) (g : SL(2, ℤ)) : (T ^ n * g) 1 1 = g 1 1 :=
  congrFun (T_pow_mul_apply_one n g) 1
end GlobalTheory.CompanionTheory.Unfolding
