-- Prove2me | Definitions.hex_77.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricLiftActionGeometricFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricLiftActionGeometricFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:20:46.256897+00:00
-- url     : https://prove2.me/theorems/7755c197-64e7-5d07-9401-449d10a0e20b
-- title:
--   Exists Symmetric Lift Action Geometric Fibre
-- statement:
--   Definitions and structural lemmas for Exists Symmetric Lift Action Geometric Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymmetricLiftActionGeometricFibre.lean

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
namespace GlobalTheory.ZH.ClassWeight
section General
open ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.ThetaPtMove
variable {B B' : Scheme.{0}} {G : Over B} [GrpObj G] {A : Over B'} [GrpObj A]
  {f : B' ⟶ B} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over B'} {T₀ : Over B} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left} {w : LB.Iso L₁ (L₀.pull φ)}
end General
end GlobalTheory.ZH.ClassWeight
end


