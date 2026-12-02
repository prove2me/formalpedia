-- Prove2me | Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
-- name    : GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T17:27:05.708659+00:00
-- url     : https://prove2.me/theorems/7b254162-2f3f-5356-9acc-4317611a3816
-- title:
--   Weierstrass Genus
-- statement:
--   Definitions and structural lemmas for Weierstrass Genus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassGenus.lean

import Mathlib
import Definitions.hex_b7.hex_35.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCechCurve
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
namespace GroundTheory.Arith.Modular
section Restrict
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
end Restrict
namespace Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
section Scalars
end Scalars
end Weierstrass
namespace Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
section CoverFacts
noncomputable instance curveOver : (Curve W).Over (Spec (.of R)) := ⟨toSpec W⟩
end CoverFacts
section Genus
variable {K : Type u} [Field K] (W : WeierstrassCurve K)
end Genus
end Weierstrass
end GroundTheory.Arith.Modular


