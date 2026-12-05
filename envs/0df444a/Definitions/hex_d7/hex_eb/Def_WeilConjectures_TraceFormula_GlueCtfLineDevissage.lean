-- Prove2me | Definitions.hex_d7.hex_eb.Def_WeilConjectures_TraceFormula_GlueCtfLineDevissage
-- name    : WeilConjectures_TraceFormula_GlueCtfLineDevissage
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:24:49.35485+00:00
-- url     : https://prove2.me/theorems/d7eb9d31-94ac-58ee-9a0c-4d50c9293a15
-- title:
--   Shifts and good pushforwards
-- statement:
--   - $RF$ preserves zero objects; `rfShift` is an isomorphism (instance) and `homologyRfShiftIso`: $H^q(RF(K[1]))\cong H^{q+1}(RF(K))$.
--   - `PushGood f c K`: all $H^q(Rf_*K)$ are constructible torsion and vanish for $q>c$.
--   - `singleShiftIso'`: $G[-a]\cong G[-b][1]$ for $a+1=b$.
--   - `CT G`: $G$ is constructible torsion and killed by $n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_b0.Def_WeilConjectures_TraceFormula_GlueCtfLineCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Shifts and good pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale ZeroObject Opposite
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine
open CoefficientComplex CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Shift

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

theorem isZero_rightDerivedPlus_of_isZero {K : DerivedCategory.Plus C} (hK : IsZero K) :
    IsZero (F.rightDerivedFunctorPlus.obj K) := by
  have h := Additivity.rfMapTriangle_distinguished F _ (contractible_distinguished K)
  have h3 : IsZero ((Additivity.rfMapTriangle F).obj (contractibleTriangle K)).obj₃ := by
    refine (Triangle.isZero₃_iff_isIso₁ _ h).2 ?_
    change IsIso (F.rightDerivedFunctorPlus.map (𝟙 K))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have h0 : IsZero (F.rightDerivedFunctorPlus.obj 0) := h3
  exact h0.of_iso (F.rightDerivedFunctorPlus.mapIso hK.isoZero)

/-- The shift comparison of a right derived functor is an isomorphism. Registered as an instance. -/
instance isIso_rfShift_app (K : DerivedCategory.Plus C) :
    IsIso ((Additivity.rfShift F).app K) := by
  have hT := rot_of_distTriang _ (contractible_distinguished K)
  have h := Additivity.rfMapTriangle_distinguished F _ hT
  have h2 : IsZero ((Additivity.rfMapTriangle F).obj (contractibleTriangle K).rotate).obj₂ :=
    isZero_rightDerivedPlus_of_isZero F (isZero_zero _)
  have h3 := (Triangle.isZero₂_iff_isIso₃ _ h).1 h2
  have hm : IsIso ((contractibleTriangle K).rotate.mor₃) := by
    change IsIso (-((shiftFunctor (DerivedCategory.Plus C) (1 : ℤ)).map (𝟙 K)))
    rw [CategoryTheory.Functor.map_id]
    exact ⟨⟨-𝟙 _, by simp, by simp⟩⟩
  have : IsIso (F.rightDerivedFunctorPlus.map ((contractibleTriangle K).rotate.mor₃)) :=
    inferInstance
  have h3' : IsIso (F.rightDerivedFunctorPlus.map ((contractibleTriangle K).rotate.mor₃) ≫
      (Additivity.rfShift F).app K) := h3
  exact IsIso.of_isIso_comp_left
    (F.rightDerivedFunctorPlus.map ((contractibleTriangle K).rotate.mor₃)) _

/-- `H^q(RF(K⟦1⟧)) ≅ H^{q+1}(RF(K))`. -/
def homologyRfShiftIso (K : DerivedCategory.Plus C) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D q).obj
        (F.rightDerivedFunctorPlus.obj (K⟦(1 : ℤ)⟧)) ≅
      (DerivedCategory.Plus.homologyFunctor D (q + 1)).obj (F.rightDerivedFunctorPlus.obj K) :=
  (DerivedCategory.Plus.homologyFunctor D q).mapIso (asIso ((Additivity.rfShift F).app K)) ≪≫
    ((DerivedCategory.Plus.homologyFunctor D 0).shiftIso (1 : ℤ) q (q + 1) (by omega)).app _

end Shift

section Good

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- All `H^q(Rf_* K)` are constructible torsion, and zero above degree `c`. -/
def PushGood (c : ℤ) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)) : Prop :=
  ∀ q : ℤ, IsConstructibleTorsion ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((Proj.derivedPush f).obj K)) ∧
    (c < q → IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((Proj.derivedPush f).obj K)))

variable {f}

/-- `G` placed in degree `a` is `G` placed in degree `b`, shifted by one, when `a + 1 = b`. -/
def singleShiftIso' (G : SmallEtaleAbelianSheaf Y) (a b : ℤ) (h : a + 1 = b) :
    (DerivedCategory.Plus.singleFunctor _ a).obj G ≅
      ((DerivedCategory.Plus.singleFunctor _ b).obj G)⟦(1 : ℤ)⟧ :=
  (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 a b (by omega)).app G).symm

end Good

section P1

attribute [local instance] ULift.algebra'

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A] [Algebra K₀ A]
  [Algebra.FiniteType K₀ A] (n : ℕ)

/-- `G` is constructible torsion and killed by `n`. -/
def CT (G : SmallEtaleAbelianSheaf (P1 A)) : Prop := IsConstructibleTorsion G ∧ n • 𝟙 G = 0

end P1

end WeilConjectures.TraceFormula.Glue


