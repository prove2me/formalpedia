-- Prove2me | solution 1 for WeilConjectures.Homological.baseChangeHomology_shiftNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:47.425406+00:00
-- url     : https://prove2.me/submissions/a05144ef-8caa-44c2-904c-a7bbe6d1670e

import Mathlib
import Definitions.hex_22.hex_bc.Def_WeilConjectures_Homological_BaseChangeHomology
import Theorems.hex_4f.hex_6a.Thm_WeilConjectures_Homological_baseChange_shift_core
import Theorems.hex_85.hex_9a.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_shift
import Theorems.hex_fa.hex_c0.Thm_WeilConjectures_Homological_rightDerivedSingleShiftNat_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.baseChangeHomology_shiftNat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

namespace WeilConjectures.Homological

local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat

section Lecture

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

end Lecture

section Pas

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

omit [Abelian A] [Abelian B] [Abelian C] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
  [EnoughInjectives D] [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive]
  [P'.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁] [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂] [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects] in
private lemma chainStep {E : Type*} [Category* E] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₁ Y₂ Y₃ Y₄ Y₅ Z₁ Z₂ Z₃ W₁ : E}
    (l₁ : X₀ ⟶ X₁) (l₂ : X₁ ⟶ X₂) (l₃ : X₂ ⟶ X₃) (l₄ : X₃ ⟶ X₄) (l₅ : X₄ ⟶ X₅) (l₆ : X₅ ⟶ X₆)
    (r₁ : X₀ ⟶ Y₁) (r₂ : Y₁ ⟶ Y₂) (r₃ : Y₂ ⟶ Y₃) (r₄ : Y₃ ⟶ Y₄) (r₅ : Y₄ ⟶ Y₅) (r₆ : Y₅ ⟶ X₆)
    (p₁ : X₂ ⟶ Z₁) (p₂ : Z₁ ⟶ Z₂) (p₃ : Z₂ ⟶ X₄) (q₁ : Z₂ ⟶ Z₃) (q₂ : Z₃ ⟶ Y₅)
    (s₁ : Y₁ ⟶ W₁) (s₂ : W₁ ⟶ Z₁) (F1 : l₃ ≫ l₄ = p₁ ≫ p₂ ≫ p₃)
    (F2 : p₃ ≫ l₅ ≫ l₆ = q₁ ≫ q₂ ≫ r₆) (F3 : l₁ ≫ l₂ ≫ p₁ = r₁ ≫ s₁ ≫ s₂)
    (F4 : s₁ ≫ s₂ ≫ p₂ ≫ q₁ ≫ q₂ = r₂ ≫ r₃ ≫ r₄ ≫ r₅) :
    l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ = r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅ ≫ r₆ := by
  rw [reassoc_of% F1, F2, reassoc_of% F3, reassoc_of% F4]

omit [Abelian A] [Abelian B] [Abelian C] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
  [EnoughInjectives D] [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive]
  [P'.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁] [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂] [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects] in
private lemma chain3 {E : Type*} [Category* E] {X₀ X₁ X₂ X₃ Y₁ Y₂ : E} (x₁ : X₀ ⟶ X₁)
    (x₂ : X₁ ⟶ X₂) (i₀ : X₀ ⟶ Y₁) (i₁ : X₁ ⟶ Y₂) (i₂ : X₂ ⟶ X₃) (y₁ : Y₁ ⟶ Y₂) (y₂ : Y₂ ⟶ X₃)
    (n₁ : x₁ ≫ i₁ = i₀ ≫ y₁) (n₂ : x₂ ≫ i₂ = i₁ ≫ y₂) : x₁ ≫ x₂ ≫ i₂ = i₀ ≫ y₁ ≫ y₂ := by
  rw [n₂, reassoc_of% n₁]

/-- The cohomological base change maps commute with the one-step shift identification -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
    (i k : ℤ) (N : A) :
    L₂.map ((sN P i k).hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε (i + 1) (k + 1) N =
      baseChangeHomology adj₁ adj₂ ε i k N ≫ (sN P' i k).hom.app (L₁.obj N) := by
  let K := (DerivedCategory.Plus.singleFunctor A (i + 1)).obj N
  let Y := P.rightDerivedFunctorPlus.obj K
  have hd := exactPlusHomologyNatIso_shift L₂ 1 k (k + 1) (by omega) Y
  have F1 : L₂.map (((DerivedCategory.Plus.homologyFunctor C 0).shiftIso 1 k (k + 1) (by omega)).hom.app Y) ≫
      (exactPlusHomologyNatIso L₂ (k + 1)).inv.app Y =
      (exactPlusHomologyNatIso L₂ k).inv.app (Y⟦(1 : ℤ)⟧) ≫
        (DerivedCategory.Plus.homologyFunctor D k).map (((pullPlus L₂).commShiftIso (1 : ℤ)).hom.app Y) ≫
        ((DerivedCategory.Plus.homologyFunctor D 0).shiftIso 1 k (k + 1) (by omega)).hom.app
          ((pullPlus L₂).obj Y) := by
    rw [← cancel_epi ((exactPlusHomologyNatIso L₂ k).hom.app (Y⟦(1 : ℤ)⟧)), Iso.hom_inv_id_app_assoc,
      ← reassoc_of% hd, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have F2 := ((DerivedCategory.Plus.homologyFunctor D 0).shiftIso 1 k (k + 1) (by omega)).hom.naturality
    ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app K ≫
      P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ (i + 1)).hom.app N))
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at F2
  have n1 := (exactPlusHomologyNatIso L₂ k).inv.naturality (P.rightDerivedFunctorPlus.map
    (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N))
  have n2 := (exactPlusHomologyNatIso L₂ k).inv.naturality ((rfShift P).app K)
  simp only [Functor.comp_map] at n1 n2
  have F3 : L₂.map ((DerivedCategory.Plus.homologyFunctor C k).map (P.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N))) ≫
      L₂.map ((DerivedCategory.Plus.homologyFunctor C k).map ((rfShift P).app K)) ≫
      (exactPlusHomologyNatIso L₂ k).inv.app (Y⟦(1 : ℤ)⟧) =
      (exactPlusHomologyNatIso L₂ k).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj N)) ≫
        (DerivedCategory.Plus.homologyFunctor D k).map ((pullPlus L₂).map (P.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N))) ≫
        (DerivedCategory.Plus.homologyFunctor D k).map ((pullPlus L₂).map ((rfShift P).app K)) := by
    exact chain3 _ _ _ _ _ _ _ n1 n2
  have F4 := congrArg (DerivedCategory.Plus.homologyFunctor D k).map (baseChange_shift_core adj₁ adj₂ ε i N)
  simp only [Functor.map_comp] at F4
  simp only [baseChangeHomology, rightDerivedSingleShiftNat_hom_app, Functor.map_comp, Category.assoc]
  exact chainStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 F2.symm F3 F4

end Pas

end WeilConjectures.Homological
end

end
