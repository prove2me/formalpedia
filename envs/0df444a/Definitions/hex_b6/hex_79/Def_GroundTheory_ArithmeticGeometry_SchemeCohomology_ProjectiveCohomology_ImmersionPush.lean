-- Prove2me | Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:17:50.610299+00:00
-- url     : https://prove2.me/theorems/b6799a24-4866-5cd9-8dd0-dac1638ca249
-- title:
--   Immersion Push
-- statement:
--   Definitions and structural lemmas for Immersion Push, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
section Span
abbrev freeM (Y : Scheme.{u}) (κ : Type u) : Y.Modules := SheafOfModules.free κ
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}
end Span
end
end GroundTheory.Arith.SchemeCoh


