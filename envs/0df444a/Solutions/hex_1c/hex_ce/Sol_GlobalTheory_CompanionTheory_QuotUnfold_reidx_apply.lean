-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotUnfold.reidx_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:48:43.668568+00:00
-- url     : https://prove2.me/submissions/0bce3738-d6f1-42d6-903a-67a523476485

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
namespace GlobalTheory.CompanionTheory.QuotUnfold
theorem _root_.solution {K : Type*} [Group K] (S : Subgroup K) (q : K ⧸ S) (s : S) :
    reidx S (q, s) = (s : K) * q.out⁻¹ := rfl
end GlobalTheory.CompanionTheory.QuotUnfold
