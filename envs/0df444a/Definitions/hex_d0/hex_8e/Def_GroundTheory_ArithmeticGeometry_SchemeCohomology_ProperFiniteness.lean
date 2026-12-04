-- Prove2me | Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:14:31.292484+00:00
-- url     : https://prove2.me/theorems/d08e0f21-7978-5e7b-b299-392691715bee
-- title:
--   Proper Finiteness
-- statement:
--   Definitions and structural lemmas for Proper Finiteness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperFiniteness.lean

import Mathlib
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
end
end GroundTheory.Arith.SchemeCoh


