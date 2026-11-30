-- Prove2me | Definitions.hex_46.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_QuotSchemeLocalOfQuotSchemeSt
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_QuotSchemeLocalOfQuotSchemeSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:06:13.471322+00:00
-- url     : https://prove2.me/theorems/467022e4-5202-588c-b233-f0026cff98c8
-- title:
--   Quot Scheme Local Of Quot Scheme St
-- statement:
--   Definitions and structural lemmas for Quot Scheme Local Of Quot Scheme St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/QuotSchemeLocalOfQuotSchemeSt.lean

import Mathlib
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_d2.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusQuotientTorsionLift
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TQCompare
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.TorusQuotientTorsionLift
section Clauses
variable {S S' : Scheme.{0}} {X : Type} [AddCommGroup X]
end Clauses
section At
variable (X : Type) [AddCommGroup X]
def ActGradeAt : Prop := ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G]
  (i : splitTorus S X ⟶ G), IsMonHom i → ∀ V : G.left.Opens, IsAffineOpen V →
  (snd (splitTorus S X) G).left ⁻¹ᵁ V ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ V →
  (∀ u : Γ(G.left, V), ∃ a : X →₀ Γ(G.left, V), (∀ χ, IsWt i V (a χ) χ) ∧ u = a.sum fun _ x => x) ∧
  ∀ a : X →₀ Γ(G.left, V), (∀ χ, IsWt i V (a χ) χ) → (a.sum fun _ x => x) = 0 → a = 0
def TQUniqAt : Prop := ∀ (S S' : Scheme.{0}) (f : S' ⟶ S) (G : Over S) [GrpObj G]
  (G' : Over S') [GrpObj G'] (F : G'.left ⟶ G.left), IsGrpPullback G' G f F → ∀ (Q : TQ G X) (Q' : TQ G' X),
  TorusCompat f F Q'.i Q.i → ∃ β : Q'.B.left ⟶ Q.B.left, Q'.q.left ≫ β = F ≫ Q.q.left ∧ IsGrpPullback Q'.B Q.B f β
def TQUniqIdAt : Prop := ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (Q Q' : TQ G X),
  TorusCompat (𝟙 S) (𝟙 G.left) Q'.i Q.i →
    ∃ β : Q'.B.left ⟶ Q.B.left, Q'.q.left ≫ β = 𝟙 G.left ≫ Q.q.left ∧ IsGrpPullback Q'.B Q.B (𝟙 S) β
def TQBaseAt : Prop := ∀ (S S' : Scheme.{0}) (f : S' ⟶ S) (G : Over S) [GrpObj G]
  (G' : Over S') [GrpObj G'] (F : G'.left ⟶ G.left), IsGrpPullback G' G f F → ∀ Q : TQ G X,
  ∃ Q' : TQ G' X, TorusCompat f F Q'.i Q.i
end At
def ForAllGroups (P : ∀ (X : Type) [AddCommGroup X], Prop) : Prop := ∀ (X : Type) [AddCommGroup X], P X
def ForLattices (P : ∀ (X : Type) [AddCommGroup X], Prop) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X], P X
def PointLiftComm : Prop :=
  ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (X : Type) [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (Q : TQ G X) (R : Type) [CommRing R] [IsLocalRing R] (p : Spec (CommRingCat.of R) ⟶ S)
    (b : pt p ⟶ Q.B), ∃ x : pt p ⟶ G, x ≫ Q.q = b
def TQDimOfExists : Prop :=
  ∀ (S : Scheme.{0}) [Nonempty S] (G : Over S) [GrpObj G] (X : Type) [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (Q : TQ G X), (∃ g, SmoothOfRelativeDimension g G.hom) →
    (∃ g', SmoothOfRelativeDimension g' Q.B.hom) →
    (∀ g' : ℕ, SmoothOfRelativeDimension (g' + Module.finrank ℤ X) G.hom ↔ SmoothOfRelativeDimension g' Q.B.hom) ∧
    (Nonempty S → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → Module.finrank ℤ X ≤ g)
def QuotSchemeLocal : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (J : Ideal A), IsNilpotent J →
  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over (Spec (CommRingCat.of A))) [GrpObj G]
  [IsCommMonObj G] [Smooth G.hom] (G₀ : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G₀] (F : G₀.left ⟶ G.left),
  IsGrpPullback G₀ G (red J) F → ∀ (Q₀ : TQ G₀ X) (i : splitTorus _ X ⟶ G), IsMonHom i → TorusCompat (red J) F Q₀.i i →
  ∃ (B : Over (Spec (CommRingCat.of A))) (q : G ⟶ B) (j : Q₀.B.left ⟶ B.left),
    IsPullback j Q₀.B.hom B.hom (red J) ∧ Q₀.q.left ≫ j = F ≫ q.left ∧ IsAffineHom q.left ∧
    ∀ b : B.left, ∃ V : B.left.Opens, b ∈ V ∧ IsAffineOpen V ∧
      (∀ a : Γ(G.left, q.left ⁻¹ᵁ V), IsWt i _ a 0 ↔ ∃ c, (q.left.app V).hom c = a) ∧ Function.Injective (q.left.app V).hom ∧
      (snd (splitTorus _ X) G).left ⁻¹ᵁ (q.left ⁻¹ᵁ V) ≤ ((fst (splitTorus _ X) G ≫ i) * snd _ G).left ⁻¹ᵁ (q.left ⁻¹ᵁ V) ∧
      ∃ u : Multiplicative X →* Γ(G.left, q.left ⁻¹ᵁ V)ˣ, ∀ χ, IsWt i _ (u (Multiplicative.ofAdd χ)).val χ
end GlobalTheory.TQCompare
end


