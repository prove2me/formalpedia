-- Prove2me | Definitions.hex_af.hex_81.Def_WeilConjectures_CurveTrace_Nonreduced_IntegerTensorRight
-- name    : WeilConjectures_CurveTrace_Nonreduced_IntegerTensorRight
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:31.614672+00:00
-- url     : https://prove2.me/theorems/af819d82-aaa8-5258-9453-933a09fbf29b
-- title:
--   Tensoring abelian groups with a fixed group, and the coefficient twist as a functor
-- statement:
--   * `integerTensorRight A` is the functor $F\mapsto F\otimes_{\mathbb Z}A$ on abelian groups; it is left adjoint to $T\mapsto\operatorname{Hom}(A,T)$ (`integerHomRight`, `integerTensorAdjunction`).\n* `coefficientTwistFunctor X n` is the functor $F\mapsto$ (sheaf associated with $V\mapsto F\otimes\mu_n(V)$) from abelian groups to étale sheaves on $X$; it preserves colimits.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.5 (tag 0038), p. 37 (left adjoints preserve colimits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tensoring abelian groups with a fixed group, and the coefficient twist as a functor -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Two maps out of `A ⊗[ℤ] B` agreeing on pure tensors are equal. -/
private theorem tensorAb_hom_ext {A B C : Ab.{1}}
    {f g : AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ C}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ[ℤ] b) = g (a ⊗ₜ[ℤ] b)) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (TensorProduct.ext' h))

/-- The functor `F ↦ F ⊗[ℤ] A` on abelian groups. -/
def integerTensorRight (A : Ab.{1}) : Ab.{1} ⥤ Ab.{1} where
  obj F := AddCommGrpCat.of (F ⊗[ℤ] A)
  map f := AddCommGrpCat.ofHom (TensorProduct.map f.hom.toIntLinearMap LinearMap.id).toAddMonoidHom
  map_id F := tensorAb_hom_ext (fun _ _ => rfl)
  map_comp f g := tensorAb_hom_ext (fun _ _ => rfl)

/-- The functor `T ↦ (A →+ T)` on abelian groups. -/
private def integerHomRight (A : Ab.{1}) : Ab.{1} ⥤ Ab.{1} where
  obj B := AddCommGrpCat.of (A →+ B)
  map f := AddCommGrpCat.ofHom {
    toFun v := f.hom.comp v
    map_zero' := by ext a; exact f.hom.map_zero
    map_add' x y := by ext a; exact f.hom.map_add _ _ }
  map_id X := by ext f x; rfl
  map_comp f g := by ext h x; rfl

/-- Currying an additive map out of `F ⊗[ℤ] A`. -/
private def curryTensorAdd {F A T : Type 1}
    [AddCommGroup F] [AddCommGroup A] [AddCommGroup T] (f : F ⊗[ℤ] A →+ T) :
    F →+ A →+ T where
  toFun a := {
    toFun b := f (a ⊗ₜ[ℤ] b)
    map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
    map_add' b c := by rw [TensorProduct.tmul_add, map_add] }
  map_zero' := by
    ext b
    change f ((0 : F) ⊗ₜ[ℤ] b) = 0
    rw [TensorProduct.zero_tmul, map_zero]
  map_add' a b := by
    ext c
    change f ((a + b) ⊗ₜ[ℤ] c) = f (a ⊗ₜ[ℤ] c) + f (b ⊗ₜ[ℤ] c)
    rw [TensorProduct.add_tmul, map_add]

/-- Uncurrying a biadditive map into an additive map out of `F ⊗[ℤ] A`. -/
private def uncurryTensorAdd {F A T : Type 1}
    [AddCommGroup F] [AddCommGroup A] [AddCommGroup T] (g : F →+ A →+ T) :
    F ⊗[ℤ] A →+ T :=
  TensorProduct.liftAddHom g (by
    intro r a b
    exact (congrArg (fun h : A →+ T => h b) (g.map_zsmul r a)).trans
      ((g a).map_zsmul r b).symm)

/-- The bijection between maps `F ⊗ A ⟶ T` and maps `F ⟶ Hom(A, T)`. -/
private def integerTensorEquiv (A F T : Ab.{1}) :
    ((integerTensorRight A).obj F ⟶ T) ≃ (F ⟶ (integerHomRight A).obj T) where
  toFun f := AddCommGrpCat.ofHom (curryTensorAdd f.hom)
  invFun g := AddCommGrpCat.ofHom (uncurryTensorAdd g.hom)
  left_inv f := tensorAb_hom_ext (fun _ _ => rfl)
  right_inv g := by ext a b; rfl

/-- The adjunction `(- ⊗[ℤ] A) ⊣ Hom(A, -)`. -/
private def integerTensorAdjunction (A : Ab.{1}) :
    integerTensorRight A ⊣ integerHomRight A :=
  Adjunction.mkOfHomEquiv {
    homEquiv F T := integerTensorEquiv A F T
    homEquiv_naturality_left_symm := by
      intros
      apply tensorAb_hom_ext
      intro a b
      rfl
    homEquiv_naturality_right := by
      intros
      ext a b
      rfl }

/-- `F ↦ F ⊗[ℤ] A` is a left adjoint. -/
instance instIsLeftAdjointAbIntegerTensorRight (A : Ab.{1}) : (integerTensorRight A).IsLeftAdjoint :=
  (integerTensorAdjunction A).isLeftAdjoint

/-- The map of presheaves `F ⊗ μ_n ⟶ G ⊗ μ_n` induced by `F ⟶ G`. -/
private def coefficientPresheafMap (X : Scheme.{0}) (n : ℕ)
    {A B : Ab.{1}} (f : A ⟶ B) :
    coefficientPresheaf X n A ⟶ coefficientPresheaf X n B where
  app V := AddCommGrpCat.ofHom
    (TensorProduct.map f.hom.toIntLinearMap LinearMap.id).toAddMonoidHom
  naturality := by
    intro V W α
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    rfl

/-- The functor `F ↦ (V ↦ F ⊗ μ_n(V))` from abelian groups to presheaves. -/
private def coefficientPresheafFunctor (X : Scheme.{0}) (n : ℕ) :
    Ab.{1} ⥤ (X.Etaleᵒᵖ ⥤ Ab.{1}) where
  obj A := coefficientPresheaf X n A
  map f := coefficientPresheafMap X n f
  map_id A := by
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    rfl

/-- The functor `F ↦ F ⊗ μ_n` into presheaves preserves colimits. -/
private instance instPreservesColimitsOfSizeAbFunctorOppositeEtaleCoefficientPresheafFunctor (X : Scheme.{0}) (n : ℕ) :
    PreservesColimitsOfSize.{1,1} (coefficientPresheafFunctor X n) := by
  apply preservesColimits_of_evaluation
  intro V
  let e : integerTensorRight ((mu X n).obj.obj V) ≅
      coefficientPresheafFunctor X n ⋙ (evaluation _ _).obj V :=
    NatIso.ofComponents (fun A => Iso.refl _) (by intro A B f; simp; rfl)
  exact preservesColimits_of_natIso e

/-- The functor `F ↦ coefficientTwist X n F` from abelian groups to étale sheaves. -/
def coefficientTwistFunctor (X : Scheme.{0}) (n : ℕ) : Ab.{1} ⥤ SmallEtaleAbelianSheaf X :=
  coefficientPresheafFunctor X n ⋙ presheafToSheaf (smallEtaleSiteTopology X) Ab.{1}

/-- The coefficient twist functor preserves colimits. -/
instance instPreservesColimitsOfSizeAbSmallEtaleAbelianSheafCoefficientTwistFunctor (X : Scheme.{0}) (n : ℕ) :
    PreservesColimitsOfSize.{1,1} (coefficientTwistFunctor X n) :=
  inferInstanceAs (PreservesColimitsOfSize.{1,1}
    (coefficientPresheafFunctor X n ⋙ presheafToSheaf (smallEtaleSiteTopology X) Ab.{1}))

end WeilConjectures.CurveTrace.Nonreduced


