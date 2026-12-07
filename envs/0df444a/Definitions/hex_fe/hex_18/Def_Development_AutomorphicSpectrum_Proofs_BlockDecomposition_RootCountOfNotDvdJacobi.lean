-- Prove2me | Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:57.274286+00:00
-- url     : https://prove2.me/theorems/fe18fc2a-7efc-56b2-a3ad-b5c9ec35bd32
-- title:
--   Root Count Of Not Dvd Jacobi
-- statement:
--   Definitions and structural lemmas for Root Count Of Not Dvd Jacobi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean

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
open Finset
namespace GlobalTheory.CompanionTheory.SqrtCount
noncomputable def rootCount (n : ℤ) (e : ℕ) : ℕ := Nat.card {x : ZMod e // x ^ 2 = (n : ZMod e)}
end GlobalTheory.CompanionTheory.SqrtCount


