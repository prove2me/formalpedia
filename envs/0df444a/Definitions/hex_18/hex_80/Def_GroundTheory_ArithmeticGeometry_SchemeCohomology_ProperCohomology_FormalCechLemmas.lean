-- Prove2me | Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:48:55.129217+00:00
-- url     : https://prove2.me/theorems/1880cd92-1f3f-54f8-83cc-52e82ea652ca
-- title:
--   Formal Cech Lemmas
-- statement:
--   Definitions and structural lemmas for Formal Cech Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechLemmas.lean

import Mathlib
import Definitions.hex_b2.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegreeCech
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
  {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) (p : ℕ)
end
end GroundTheory.Arith.SchemeCoh


