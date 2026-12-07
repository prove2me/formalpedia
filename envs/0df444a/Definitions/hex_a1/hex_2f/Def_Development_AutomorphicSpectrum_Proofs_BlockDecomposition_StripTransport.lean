-- Prove2me | Definitions.hex_a1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripTransport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripTransport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:50.976193+00:00
-- url     : https://prove2.me/theorems/a12fa9de-e9ae-5dbf-ad80-4b5fa3df766c
-- title:
--   Strip Transport
-- statement:
--   Definitions and structural lemmas for Strip Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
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
open MeasureTheory Complex Set
open scoped ComplexConjugate Real
open Ad3 Ad3.S
namespace GlobalTheory.CompanionTheory.HalfWt
end GlobalTheory.CompanionTheory.HalfWt


