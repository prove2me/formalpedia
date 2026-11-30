-- Prove2me | Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:48.2257+00:00
-- url     : https://prove2.me/theorems/d7a608f6-6985-5ea7-9b01-d9e49248b46b
-- title:
--   Coh Finite
-- statement:
--   Definitions and structural lemmas for Coh Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CohFinite.lean

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w' u
noncomputable section
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
def FiniteH (F : X.Modules) : Prop :=
  ∀ p : ℕ, Module.Finite A (Sheaf.H.{w'} (modulesAb F) p)
variable {A}
variable [IsNoetherianRing A]
end
end GroundTheory.Arith.SchemeCoh


