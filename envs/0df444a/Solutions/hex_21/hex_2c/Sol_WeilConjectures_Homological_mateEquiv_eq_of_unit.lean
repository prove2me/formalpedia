-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_eq_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:05.395229+00:00
-- url     : https://prove2.me/submissions/093eb99b-f221-4f70-ac96-36dc12e35f57

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_eq_of_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace WeilConjectures.Homological

section MateUnit

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- A mate is determined by its compatibility with the units -/
theorem _root_.solution (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c, G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c)) :
    mateEquiv adj₁ adj₂ α = β := by
  have key : ∀ γ : TwoSquare R₁ H G R₂, (∀ c, G.map (adj₁.unit.app c) ≫ γ.app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c)) → ∀ d, γ.app d =
        adj₂.unit.app (G.obj (R₁.obj d)) ≫ R₂.map (α.app (R₁.obj d)) ≫
          R₂.map (H.map (adj₁.counit.app d)) := by
    intro γ hγ d
    have n := γ.naturality (adj₁.counit.app d)
    have e1 : G.map (adj₁.unit.app (R₁.obj d) ≫ R₁.map (adj₁.counit.app d)) = 𝟙 _ := by
      simp
    have e2 : G.map (adj₁.unit.app (R₁.obj d) ≫ R₁.map (adj₁.counit.app d)) ≫ γ.app d =
        G.map (adj₁.unit.app (R₁.obj d)) ≫ γ.app (L₁.obj (R₁.obj d)) ≫
          R₂.map (H.map (adj₁.counit.app d)) :=
      ((congrArg (· ≫ γ.app d) (G.map_comp _ _)).trans (Category.assoc _ _ _)).trans
        (congrArg (G.map (adj₁.unit.app (R₁.obj d)) ≫ ·) n)
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ γ.app d) e1.symm)).trans
      (e2.trans ((reassoc_of% (hγ (R₁.obj d))) (R₂.map (H.map (adj₁.counit.app d)))))
  ext d
  exact (key _ (unit_mateEquiv adj₁ adj₂ α) d).trans (key β h d).symm

end MateUnit

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

section Aux

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]

variable [EnoughInjectives B]

end Aux

section Faisceaux

variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

end Faisceaux

section Abstrait

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives C]
  [EnoughInjectives D]
  {F : A ⥤ B}
  {J : B ⥤ D}
  {I : A ⥤ C}
  {G : C ⥤ D}
  {RI : C ⥤ A}
  {RJ : D ⥤ B}
  [F.Additive]
  [J.Additive]
  [I.Additive]
  [G.Additive]
  [RI.Additive]
  [RJ.Additive]
  [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]
  [PreservesFiniteLimits I]
  [PreservesFiniteColimits I]
  [I.PreservesInjectiveObjects]
  [RI.PreservesInjectiveObjects]
  [G.PreservesInjectiveObjects]
  [F.PreservesInjectiveObjects]

end Abstrait

variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

end WeilConjectures.Etale
end

end
