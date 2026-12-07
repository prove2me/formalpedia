-- Prove2me | solution 1 for WeilConjectures.Homological.derivedHomology_natIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:09.625194+00:00
-- url     : https://prove2.me/submissions/bbff3dd1-80f2-4950-ae67-00c816a07475

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Theorems.hex_76.hex_28.Thm_WeilConjectures_Homological_cochainHomologyNatIso_naturality
import Theorems.hex_80.hex_ba.Thm_WeilConjectures_Homological_derivedHomologyNatIso_hom_Q
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedHomology_natIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedNatIso_Q)


namespace WeilConjectures.Homological

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]


end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

omit [Abelian C] in
private lemma chainNat {P Q R S T T' U U' V W : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ R)
    (h : R ⟶ T) (k : T ⟶ U) (g : U ⟶ V) (h' : Q ⟶ T') (m' : T' ⟶ T) (k' : T' ⟶ U') (ea : U' ⟶ U)
    (f : U' ⟶ W) (e' : W ⟶ V) (hcd : c ≫ d = 𝟙 R) (hn : b ≫ h = h' ≫ m') (cn : k' ≫ ea = m' ≫ k)
    (en : f ≫ e' = ea ≫ g) :
    a ≫ b ≫ c ≫ d ≫ h ≫ k ≫ g = a ≫ h' ≫ k' ≫ f ≫ e' := by
  rw [reassoc_of% hcd, reassoc_of% hn, en, reassoc_of% cn]

/-- Cohomology of the derived isomorphism induced by an isomorphism of exact functors -/
theorem _root_.solution {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) (i : ℤ) (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor B i).map ((derivedNatIso e).hom.app M) ≫ (dHN G i).hom.app M =
      (dHN F i).hom.app M ≫ e.hom.app ((DerivedCategory.homologyFunctor A i).obj M) := by
  let τ₁ : F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B i ⟶
      DerivedCategory.homologyFunctor A i ⋙ G :=
    Functor.whiskerRight (derivedNatIso e).hom _ ≫ (dHN G i).hom
  let τ₂ : F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B i ⟶
      DerivedCategory.homologyFunctor A i ⋙ G :=
    (dHN F i).hom ≫ Functor.whiskerLeft _ e.hom
  have key : τ₁ = τ₂ := by
    refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (fun P ↦ ?_)
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [derivedNatIso_Q, derivedHomologyNatIso_hom_Q, derivedHomologyNatIso_hom_Q]
    have hn := (DerivedCategory.homologyFunctorFactors B i).hom.naturality
      ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P)
    have cn := cochainHomologyNatIso_naturality e.hom i P
    have en := e.hom.naturality ((DerivedCategory.homologyFunctorFactors A i).inv.app P)
    simp only [Functor.comp_map] at hn en
    simp only [Functor.map_comp, Category.assoc]
    exact chainNat _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact CategoryTheory.Functor.map_id _ _) hn cn en
  have := congr_app key M
  simpa [τ₁, τ₂] using this

end DerivedFun

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end Carre

section CarreSingle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end CarreSingle

end WeilConjectures.Homological
end

end
