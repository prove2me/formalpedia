-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:49.141039+00:00
-- url     : https://prove2.me/submissions/7b261c1f-f3ab-4221-9ee7-4a783bbb4caf

import Mathlib
import Theorems.hex_f0.hex_bc.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_homology_single_resolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Finiteness (homologyMapExactIso)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso derivedPushReadbackIso)

namespace WeilConjectures.Homological

section Complexes


variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

end Complexes

section Resolution

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A} (R : InjectiveResolution X) (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- Cohomology of the abstract derived base change map, composed form -/
theorem _root_.solution (n : ℕ) {W Z : C} {W' Z' : D}
    (σ : ((P.mapHomologicalComplex _).obj R.cocomplex).homology n ≅ W) (τ : W ⟶ Z)
    (σ' : ((P'.mapHomologicalComplex _).obj R'.cocomplex).homology n ≅ W') (τ' : W' ⟶ Z')
    (b : L₂.obj Z ⟶ Z')
    (β : (L₂.mapHomologicalComplex _).obj ((P.mapHomologicalComplex _).obj R.cocomplex) ⟶
      (P'.mapHomologicalComplex _).obj R'.cocomplex)
    (hβ : ∀ k, β.f k = ((mateEquiv adj₁ adj₂).symm ε.hom).app (R.cocomplex.X k) ≫ P'.map (ψ.f k))
    (hb : (homologyMapExactIso L₂ ((P.mapHomologicalComplex _).obj R.cocomplex) n).inv ≫
        HomologicalComplex.homologyMap β n ≫ σ'.hom ≫ τ' = L₂.map (σ.hom ≫ τ) ≫ b) :
    (exactPlusHomologyNatIso L₂ n).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X)) ≫
          (derivedPushReadbackIso P' R' n ≪≫ σ').hom ≫ τ' =
      L₂.map ((derivedPushReadbackIso P R n ≪≫ σ).hom ≫ τ) ≫ b := by
  have hm : (NatTrans.mapHomologicalComplex
        ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℕ)).app R.cocomplex ≫
      (P'.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ = β := by
    ext k
    rw [hβ k]
    rfl
  rw [Iso.trans_hom, Category.assoc,
    reassoc_of% exactLeftDerivedBaseChange_homology_single_resolution adj₁ adj₂ ε R R' ψ hψ n, hm,
    hb, Iso.trans_hom]
  simp only [Functor.map_comp, Category.assoc]
end Resolution

end WeilConjectures.Homological
end

end
