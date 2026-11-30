-- Prove2me | Definitions.hex_68.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_RelPair
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_RelPair
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:59:23.571582+00:00
-- url     : https://prove2.me/theorems/688f567d-6015-5834-8417-9d4cb06ed10e
-- title:
--   Rel Pair
-- statement:
--   Definitions and structural lemmas for Rel Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/RelPair.lean

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa.Det
section Quad
variable {F : Type} [Field F] {n m : ℕ}
abbrev Quad (F : Type) (n m : ℕ) :=
  Matrix (Fin n) (Fin n) F × (Fin m → Matrix (Fin n) (Fin n) F) × (Fin m → Matrix (Fin n) (Fin n) F) ×
    Matrix (Fin n) (Fin n) F
def mulQ (x y : Quad F n m) : Quad F n m :=
  (x.1 * y.1, fun k => x.2.1 k * y.1 + x.1 * y.2.1 k, fun k => x.2.2.1 k * y.1 + x.1 * y.2.2.1 k,
    x.2.2.2 * y.1 + x.1 * y.2.2.2 + ∑ k, (x.2.1 k * y.2.2.1 k + x.2.2.1 k * y.2.1 k))
end Quad
end UpperTheory.V.Pa.Det


