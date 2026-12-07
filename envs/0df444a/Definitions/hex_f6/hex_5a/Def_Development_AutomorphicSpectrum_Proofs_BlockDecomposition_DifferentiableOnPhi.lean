-- Prove2me | Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:47.779739+00:00
-- url     : https://prove2.me/theorems/f65ab986-0846-587a-a23f-d56e1ad399f8
-- title:
--   Differentiable On Phi
-- statement:
--   Definitions and structural lemmas for Differentiable On Phi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
namespace GlobalTheory.CompanionTheory.HalfWeight
noncomputable def maj (σ t : ℝ) : ℝ := (1 + ‖t‖ ^ 2) ^ (-σ / 2)
end GlobalTheory.CompanionTheory.HalfWeight


