-- Prove2me | Definitions.hex_fb.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_GlobalTheory
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_GlobalTheory
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:25.714016+00:00
-- url     : https://prove2.me/theorems/fb6d01ac-68d4-56c2-ac8a-8ea4a5f7bfda
-- title:
--   Global Theory
-- statement:
--   Definitions and structural lemmas for Global Theory, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/GlobalTheory.lean

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.LineM
variable {k : Type} [Field k]
def GlobalTheory (X : M4 k) : Prop := ∀ i j : Fin 4, (i.1 < 2 ∨ 2 ≤ j.1) → X i j = 0
def Par (X : M4 k) : Prop := ∀ i j : Fin 4, i.1 < 2 → 2 ≤ j.1 → X i j = 0
noncomputable def comb (A B : M4 k) : M4 k[X] := Matrix.of fun i j => C (A i j) + X * C (B i j - A i j)
end UpperTheory.V.Ws.LineM


