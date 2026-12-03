-- Prove2me | Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T21:00:13.008899+00:00
-- url     : https://prove2.me/theorems/8d8ea8d0-74d0-5198-8ce8-fbd9dd424180
-- title:
--   Burnside
-- statement:
--   Definitions and structural lemmas for Burnside, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IrreducibleSpans/Burnside.lean

import Mathlib
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BurnsideEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Schema
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
noncomputable def entryBasis (n : Type*) [Fintype n] (R : Type*) [CommRing R] :
    Module.Basis (n × n) R (Matrix n n R) :=
  Module.Basis.ofEquivFun
    { toFun := fun m p => m p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end KStar.Schema


