-- Prove2me | Definitions.hex_36.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnif
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnif
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:43.082712+00:00
-- url     : https://prove2.me/theorems/36bf83ba-80eb-45c8-8fa8-4d3ac9551542
-- title:
--   Tangent Space Equiv Hol Unif
-- statement:
--   Definitions and structural lemmas for Tangent Space Equiv Hol Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TangentSpaceEquivHolUnif.lean

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HodgeLin
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Spec (CommRingCat.of ℂ) ⟶ X}
  {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ G.left}
abbrev tanEquiv (hp : IsGrpPullback A G z φ) : (epsR ℂ ⟶ A) ≃* (epsAt z ⟶ G) :=
  LiePull.pts hp (T := epsR ℂ) (g := (epsAt z).hom) rfl
end GlobalTheory.CompanionTheory.Ar.HodgeLin


