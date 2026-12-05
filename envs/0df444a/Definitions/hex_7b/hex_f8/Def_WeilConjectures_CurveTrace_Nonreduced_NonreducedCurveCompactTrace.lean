-- Prove2me | Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace
-- name    : WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:38.808805+00:00
-- url     : https://prove2.me/theorems/7bf88e72-cfcf-5491-b165-c1f44b4b2489
-- title:
--   Normalized components and coefficient twists for the trace of a possibly non-reduced curve
-- statement:
--   Let $j:X\to P$ be an open immersion and $p:P\to\operatorname{Spec}k$.\n\n* `NormalizedComponents j p` assigns to each irreducible component $Z$ of $X$ an integral scheme $C_Z$ with a finite map $C_Z\to P_{\mathrm{red}}$ such that $C_Z\to\operatorname{Spec}k$ is proper and smooth of relative dimension $1$, mapping the generic point of $C_Z$ to that of $Z$ with bijective residue field map: a normalization of each component.\n* For an abelian group $F$, `coefficientTwist X n F` is the étale sheaf associated with $V\mapsto F\otimes_{\mathbb Z}\mu_n(V)$, with the insertion $F\to\operatorname{Hom}(\mu_n,F\otimes\mu_n)$, $a\mapsto(x\mapsto a\otimes x)$.\n* `coefficientPairing` and `coefficientExtension` are the induced maps $F\otimes H^2_c(X,\mu_n)\to H^2_c(X,F\otimes\mu_n)$, and `tensorContraction` sends $a\otimes z\mapsto T(z)\,a$ for an additive $T:H\to\mathbb Z/n$ and $F$ killed by $n$.\n\nFor an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306, and 1.1.3.4, p. 306; Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 33.27.1 (tag 0BXR), p. 49. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_b2.Def_WeilConjectures_CurveTrace_CurveTraceGenericMultiplicities
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Normalized components and coefficient twists for the trace of a possibly non-reduced curve -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
namespace WeilConjectures.CurveTrace.Nonreduced

/-- For each irreducible component of `X`, an integral curve with a finite map to the reduction of `P`, proper and smooth of relative dimension one over `k`, whose generic point maps to the generic point of the component with bijective residue field map. -/
structure NormalizedComponents {k : Type} [hk : Field k] {X P : Scheme.{0}}
    (j : X ⟶ P) (p : P ⟶ Spec (.of k)) where
  curve : irreducibleComponents X → Scheme.{0}
  integral (i : irreducibleComponents X) : IsIntegral (curve i)
  map (i : irreducibleComponents X) : curve i ⟶ reduction P
  finite (i : irreducibleComponents X) : IsFinite (map i)
  proper (i : irreducibleComponents X) :
    IsProper (map i ≫ reductionInclusion P ≫ p)
  smooth (i : irreducibleComponents X) :
    SmoothOfRelativeDimension 1 (map i ≫ reductionInclusion P ≫ p)
  generic_image (i : irreducibleComponents X) :
    letI hIntegral : IsIntegral (curve i) := integral i
    (map i ≫ reductionInclusion P) (genericPoint (curve i)) =
      j i.property.1.genericPoint
  generic_residue (i : irreducibleComponents X) :
    letI hIntegral : IsIntegral (curve i) := integral i
    Function.Bijective ((map i).residueFieldMap (genericPoint (curve i)))

/-- The presheaf `V ↦ F ⊗[ℤ] μ_n(V)` on the small étale site of `X`. -/
def coefficientPresheaf (X : Scheme.{0}) (n : ℕ) (F : Type 1) [hF : AddCommGroup F] :
    X.Etaleᵒᵖ ⥤ Ab.{1} where
  obj V := AddCommGrpCat.of (F ⊗[ℤ] ((WeilConjectures.Etale.mu X n).obj.obj V))
  map f := AddCommGrpCat.ofHom (TensorProduct.map (LinearMap.id : F →ₗ[ℤ] F)
    (((WeilConjectures.Etale.mu X n).obj.map f).hom.toIntLinearMap)).toAddMonoidHom
  map_id V := by
    rw [((mu X n).obj).map_id V]
    ext z
    refine TensorProduct.induction_on z ?_ (fun a b => ?_) (fun x y hx hy => ?_)
    · simp only [map_zero]
    · simp only [AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
        LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap, AddCommGrpCat.hom_id,
        AddMonoidHom.id_apply]
    · simp only [map_add, hx, hy]
  map_comp f g := by
    rw [((mu X n).obj).map_comp f g]
    ext z
    refine TensorProduct.induction_on z ?_ (fun a b => ?_) (fun x y hx hy => ?_)
    · simp only [map_zero]
    · simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply,
        AddMonoidHom.coe_toIntLinearMap]
    · simp only [map_add, hx, hy]

/-- The étale sheaf associated with `V ↦ F ⊗[ℤ] μ_n(V)`. -/
def coefficientTwist (X : Scheme.{0}) (n : ℕ) (F : Type 1) [hF : AddCommGroup F] :
    SmallEtaleAbelianSheaf X :=
  (presheafToSheaf (smallEtaleSiteTopology X) Ab.{1}).obj (coefficientPresheaf X n F)

/-- For `a : F`, the presheaf map `μ_n → F ⊗ μ_n`, `x ↦ a ⊗ x`; additive in `a`. -/
private def tensorCoefficientInsertion (X : Scheme.{0}) (n : ℕ) (F : Type 1)
    [AddCommGroup F] :
    F →+ ((WeilConjectures.Etale.mu X n).obj ⟶ coefficientPresheaf X n F) where
  toFun a := {
    app V := AddCommGrpCat.ofHom {
      toFun x := a ⊗ₜ[ℤ] x
      map_zero' := by simp only [TensorProduct.tmul_zero] <;> rfl
      map_add' x y := TensorProduct.tmul_add a x y }
    naturality := by intro V W f; ext x; rfl }
  map_zero' := by
    ext V x
    change (0 : F) ⊗ₜ[ℤ] x = 0
    exact TensorProduct.zero_tmul F x
  map_add' a b := by
    ext V x
    change (a + b) ⊗ₜ[ℤ] x = a ⊗ₜ[ℤ] x + b ⊗ₜ[ℤ] x
    exact TensorProduct.add_tmul a b x

/-- For `a : F`, the sheaf map `μ_n → coefficientTwist X n F`, `x ↦ a ⊗ x`; additive in `a`. -/
def coefficientInsertion (X : Scheme.{0}) (n : ℕ) (F : Type 1) [AddCommGroup F] :
    F →+ (WeilConjectures.Etale.mu X n ⟶ coefficientTwist X n F) where
  toFun a := ⟨tensorCoefficientInsertion X n F a ≫
    toSheafify (smallEtaleSiteTopology X) (coefficientPresheaf X n F)⟩
  map_zero' := by
    apply (sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1}).map_injective
    exact ((Preadditive.rightComp (WeilConjectures.Etale.mu X n).obj
      (toSheafify (smallEtaleSiteTopology X) (coefficientPresheaf X n F))).comp
        (tensorCoefficientInsertion X n F)).map_zero
  map_add' a b := by
    apply (sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1}).map_injective
    exact ((Preadditive.rightComp (WeilConjectures.Etale.mu X n).obj
      (toSheafify (smallEtaleSiteTopology X) (coefficientPresheaf X n F))).comp
        (tensorCoefficientInsertion X n F)).map_add a b

/-- The functor `compactH j 2` is additive. -/
instance compactTwoAdditive {X P : Scheme.{0}} (j : X ⟶ P)
    [hOpen : IsOpenImmersion j] : (compactH j 2).Additive := by
  have : (shriek j).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

/-- The pairing `F → H²_c(X, μ_n) → H²_c(X, F ⊗ μ_n)` induced by `coefficientInsertion`. -/
def coefficientPairing {X P : Scheme.{0}} (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (n : ℕ) (F : Type 1) [hF : AddCommGroup F] :
    F →+ HcTwo j n →+ ((compactH j 2).obj (coefficientTwist X n F)) where
  toFun a := ((compactH j 2).map (coefficientInsertion X n F a)).hom
  map_zero' := by
    change ((compactH j 2).map (coefficientInsertion X n F 0)).hom = 0
    rw [map_zero, Functor.map_zero] <;> rfl
  map_add' a b := by
    change ((compactH j 2).map (coefficientInsertion X n F (a + b))).hom = _
    rw [map_add, Functor.map_add] <;> rfl

/-- The additive map `F ⊗[ℤ] H²_c(X, μ_n) → H²_c(X, F ⊗ μ_n)` induced by `coefficientPairing`. -/
def coefficientExtension {X P : Scheme.{0}} (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (n : ℕ) (F : Type 1) [hF : AddCommGroup F] :
    (F ⊗[ℤ] HcTwo j n) →+ ((compactH j 2).obj (coefficientTwist X n F)) :=
  TensorProduct.liftAddHom (coefficientPairing j n F)
    (by intro r a z; simp only [map_zsmul, AddMonoidHom.zsmul_apply])

/-- For `F` killed by `n` and `T : H →+ ZMod n`, the additive map `F ⊗[ℤ] H → F`, `a ⊗ z ↦ T z • a`. -/
def tensorContraction (n : ℕ) (F : Type 1) [hF : AddCommGroup F]
    (hKilled : ∀ a : F, n • a = 0) {H : Type 1} [hH : AddCommGroup H]
    (T : H →+ ZMod n) : F ⊗[ℤ] H →+ F := by
  letI hModule : Module (ZMod n) F := AddCommGroup.zmodModule hKilled
  let B : F →+ H →+ F := {
    toFun a := {
      toFun z := T z • a
      map_zero' := by rw [map_zero, zero_smul]
      map_add' x y := by rw [map_add, add_smul] }
    map_zero' := by ext z; exact smul_zero _
    map_add' a b := by ext z; exact smul_add _ _ _ }
  exact TensorProduct.liftAddHom B
    (by intro r a z; simp only [map_zsmul, AddMonoidHom.zsmul_apply])

variable {k : Type} [hk : Field k] [hAlg : IsAlgClosed k]
  {X P : Scheme.{0}} {j : X ⟶ P} [hOpen : IsOpenImmersion j]
  {p : P ⟶ Spec (.of k)} {n : ℕ} [hnz : NeZero n] {hn : (n : k) ≠ 0}

end WeilConjectures.CurveTrace.Nonreduced


