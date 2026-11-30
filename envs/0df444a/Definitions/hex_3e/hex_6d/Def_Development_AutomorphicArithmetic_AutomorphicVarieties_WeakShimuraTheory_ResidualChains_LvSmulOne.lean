-- Prove2me | Definitions.hex_3e.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_LvSmulOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_LvSmulOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:02.850168+00:00
-- url     : https://prove2.me/theorems/3e6dc332-e8ed-57fe-b9ec-53c8ed111063
-- title:
--   Lv Smul One
-- statement:
--   Definitions and structural lemmas for Lv Smul One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/LvSmulOne.lean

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
namespace UpperTheory.V.Ws.Chain.Levi
variable {k : Type} [Field k]
def Par (X : M4 k) : Prop := ∀ i j : Fin 4, i.1 < 2 → 2 ≤ j.1 → X i j = 0
def lv (X : M4 k) : M4 k := Matrix.of fun i j => if (i.1 < 2 ↔ j.1 < 2) then X i j else 0
end UpperTheory.V.Ws.Chain.Levi


