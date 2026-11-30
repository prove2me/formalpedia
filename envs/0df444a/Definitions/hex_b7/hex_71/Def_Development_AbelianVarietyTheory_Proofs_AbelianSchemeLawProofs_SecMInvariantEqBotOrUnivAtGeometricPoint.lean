-- Prove2me | Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:44:55.057503+00:00
-- url     : https://prove2.me/theorems/b7714769-a2fc-54df-a9b1-857e1bb350a2
-- title:
--   Sec MInvariant Eq Bot Or Univ At Geometric Point
-- statement:
--   Definitions and structural lemmas for Sec MInvariant Eq Bot Or Univ At Geometric Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace GeomPointSections
section Transfer
variable {X X' Y Y' : Scheme.{0}}
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
end Transfer
section Relation
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
def PullRel (w : LB.Iso L' (L.pull F)) (φ' : K → (Y' ⟶ X')) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (h : Y' ⟶ Y)
    (f : ∀ p, Γ(Y, LB.wchart L φ p)) (f' : ∀ q, Γ(Y', LB.wchart L' φ' q)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) p q, h (r z) ∈ LB.wchart L φ p → r z ∈ LB.wchart L' φ' q →
    gs (r ≫ h) z (LB.wchart L φ p) (f p) = (pw w φ' ε r z p q).val * gs r z (LB.wchart L' φ' q) (f' q)
variable {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
end Relation
section Action
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {n : ℤ} {T : Over S}
end Action
section BaseChange
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left}
  {g : A'.left ⟶ A.left} {w : LB.Iso L' (L.pull g)} {T : Over S} {T' : Over S'}
  {h : (T' ⊗ A').left ⟶ (T ⊗ A).left} {k : (T ⊗ A).left ⟶ (T' ⊗ A').left}
end BaseChange
section Geometry
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A']
  {g : A'.left ⟶ A.left}
end Geometry
end GeomPointSections
end GlobalTheory


