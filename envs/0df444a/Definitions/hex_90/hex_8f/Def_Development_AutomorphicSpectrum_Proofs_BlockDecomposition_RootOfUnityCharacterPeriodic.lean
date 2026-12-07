-- Prove2me | Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:12.20326+00:00
-- url     : https://prove2.me/theorems/908f61a9-d1dd-546c-9681-5a635889851d
-- title:
--   Root Of Unity Character Periodic
-- statement:
--   Definitions and structural lemmas for Root Of Unity Character Periodic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean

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
open Ad3 Ad3.S
namespace GlobalTheory.CompanionTheory.HalfWeight
open Finset
noncomputable def e1 (d : ℕ) (m : ℤ) : ℂ := ee ((m : ℂ) / d)
end GlobalTheory.CompanionTheory.HalfWeight


