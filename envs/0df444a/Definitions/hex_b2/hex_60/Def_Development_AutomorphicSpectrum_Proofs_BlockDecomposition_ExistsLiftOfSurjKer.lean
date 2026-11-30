-- Prove2me | Definitions.hex_b2.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftOfSurjKer
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftOfSurjKer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:50.229815+00:00
-- url     : https://prove2.me/theorems/b2609377-2d7c-4084-ad6c-5878e3832d3a
-- title:
--   Exists Lift Of Surj Ker
-- statement:
--   Definitions and structural lemmas for Exists Lift Of Surj Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.ColimLift
variable {G : ℕ → Type} [∀ n, CommRing (G n)] (f : ∀ n, G n →+* G (n + 1))
  {L : Type} [CommRing L] (ι : ∀ n, G n →+* L)
  (t : ∀ n k, G n → G (n + k))
end GlobalTheory.CompanionTheory.ColimLift


