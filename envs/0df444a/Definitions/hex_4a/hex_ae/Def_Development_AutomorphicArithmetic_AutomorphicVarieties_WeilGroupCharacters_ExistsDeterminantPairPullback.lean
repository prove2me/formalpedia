-- Prove2me | Definitions.hex_4a.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairPullback
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairPullback
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:45:53.9478+00:00
-- url     : https://prove2.me/theorems/4aae4de2-cc57-532b-b83a-605321ed439d
-- title:
--   Exists Determinant Pair Pullback
-- statement:
--   Definitions and structural lemmas for Exists Determinant Pair Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/ExistsDeterminantPairPullback.lean

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
namespace UpperTheory.V.W.FramePullback
section Det
variable {n : ℕ} {A G H : Type} [CommRing A] [Group G] [Group H]
end Det
variable {l : ℕ} [Fact l.Prime] {F' F : GFrame l} (h : FHom F' F)
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O] (R : Type) [CommRing R] [Algebra O R]
end UpperTheory.V.W.FramePullback


