-- Prove2me | Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:07:16.408683+00:00
-- url     : https://prove2.me/theorems/a86c4a78-0556-5ae1-81e5-675163344736
-- title:
--   Cubical Law Right
-- statement:
--   Definitions and structural lemmas for Cubical Law Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
def tup {T : Over S} (x x' y : T ⟶ A) : T ⟶ powObj A 3 := lift x (lift x' (lift y (toUnit T)))
section
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T T' : Over S}
def cubε : thK.{0} → ℤ := thε
def cubφ (x x' y : T ⟶ A) : thK.{0} → (T.left ⟶ A.left) := fun I => (lift x (lift x' y)).left ≫ thφ A (x3 A) I
def cubG (x x' y : T ⟶ A) : LB.Gen (LB.LinComb L.L (cubφ x x' y) cubε) :=
  LB.pullGen L.L (thφ A (x3 A)) thε c.t (lift x (lift x' y)).left
attribute [irreducible] cubG cubφ cubε
end
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hp : Function.Surjective (powObj A 3).hom.appTop.hom)
  {O : Type} [CommRing O] [StarRing O] (o : OAct O A) {K : Type} [Fintype K] {φ : O → K → ((A ⊗ A).left ⟶ A.left)} {ε : K → ℤ}
  (w : ∀ a, LB.Gen (LB.LinComb L.L (φ a) ε)) (hw : ∀ a, (w a).IsGen)
  (hW : ∀ a {T : Over S} (x y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U),
    ∏ i, h ((lift x y).left ≫ φ a i) ^ ε i = h (x * (y ≫ o.act (star a))).left * (h x.left)⁻¹ *
      (h (y ≫ o.act (star a)).left)⁻¹ * ((h ((x ≫ o.act a) * y).left)⁻¹ * h (x ≫ o.act a).left * h y.left))
  {T : Over S} {z : T.left} {J : (T.left ⟶ A.left) → L.L.ι} (hJ : Good L.L z J)
  (h1 : ∀ a, val₂ (w a) z J (1 : T ⟶ A) 1 = 1)
include c hp hw hW hJ h1
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


