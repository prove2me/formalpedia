-- Prove2me | Definitions.hex_c9.hex_45.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_HeckeInFamilies
-- name    : Development_AbelianVarietyTheory_Statements_HeckeInFamilies_HeckeInFamilies
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T02:58:57.160865+00:00
-- url     : https://prove2.me/theorems/c94512af-7d9e-5ec8-8a32-985ea4e3163c
-- title:
--   Hecke In Families
-- statement:
--   Definitions and structural lemmas for Hecke In Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeInFamilies/HeckeInFamilies.lean

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.HkFam
def HeckeInFamilies : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (𝔓 : Ideal (𝓞 E)) (p i : ℕ), 1 ≤ D.p + D.q → admitted l 𝔓 p →
    (∃ Z : Corr Xo 𝔓 p i, IsFinite Z.π₂ ∧ Etale Z.π₂ ∧ (i ≤ D.p + D.q → Surjective Z.π₁ ∧ Surjective Z.π₂) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (y : Sp k ⟶ Xo.X) (C : Subgroup (Over.mk y ⟶ Xo.univ.t.G)),
        Xo.univ.t.HeckeKer (Over.mk y) D 𝔓 p i C → (∃! z : Sp k ⟶ Z.Hk, Z.toKerScheme.Carries z y C) ∧
          ∀ z : Sp k ⟶ Z.Hk, Z.toKerScheme.Carries z y C → PointQuot Xo p y (z ≫ Z.π₂) C) ∧
    ∀ (S : Scheme.{0}) (s : S ⟶ Sp (KA l)) (o : Ob D l s) (C : Over S) (j : C ⟶ o.t.G), IsReduced S → IsFinite C.hom →
      Etale C.hom → IsClosedImmersion j.left → HeckeSet D o.t 𝔓 p i (Set.range j.left) →
      ∃! f : S ⟶ Xo.X, f ≫ Xo.s = s ∧ ∃ (o' : Ob D l s) (_ : ObjMap o' Xo.univ f) (ψ : o.t.G ⟶ o'.t.G),
        IsIsog o o' p ψ ∧ IsPullback j (toUnit C) ψ η[o'.t.G]
end GlobalTheory.HkFam
end


