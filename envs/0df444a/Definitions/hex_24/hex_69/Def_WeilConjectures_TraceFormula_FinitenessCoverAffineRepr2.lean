-- Prove2me | Definitions.hex_24.hex_69.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr2
-- name    : WeilConjectures_TraceFormula_FinitenessCoverAffineRepr2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:39.666265+00:00
-- url     : https://prove2.me/theorems/2469cc0b-e84b-5f30-ab1e-9a72734dbe96
-- title:
--   Maps into spectra of tensor products
-- statement:
--   - `tensorLift2`: the ring map $S\otimes_RT\to B$ induced by $f:S\to B$, $g:T\to B$ agreeing on $R$.
--   - `pairHom2`: for étale $R$-algebras $S,T$, the map from an étale $Y$ to $\operatorname{Spec}(S\otimes_RT)$ induced by maps to $\operatorname{Spec}S$ and $\operatorname{Spec}T$, with its two projections (`pairHom2_inl`, `pairHom2_inr`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps into spectra of tensor products -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}

section Pair

variable {S T : Type u} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]

/-- The ring map `S ⊗[R] T → B` induced by two ring maps agreeing on `R`. -/
def tensorLift2 {B : Type u} [CommRing B] (f : S →+* B) (g : T →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R T)) : S ⊗[R] T →+* B :=
  letI : Algebra R B := (f.comp (algebraMap R S)).toAlgebra
  (Algebra.TensorProduct.lift (R := R) (S := R) (A := S) (B := T) (C := B)
    { f with commutes' := fun _ ↦ rfl }
    { g with commutes' := fun r ↦ (DFunLike.congr_fun h r).symm }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

lemma tensorLift2_tmul {B : Type u} [CommRing B] (f : S →+* B) (g : T →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R T)) (a : S) (b : T) :
    tensorLift2 f g h (a ⊗ₜ b) = f a * g b := by
  simp [tensorLift2]

lemma tensorLift2_comp_inl {B : Type u} [CommRing B] (f : S →+* B) (g : T →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R T)) :
    (tensorLift2 f g h).comp (Algebra.TensorProduct.includeLeft (S := R) : S →ₐ[R] S ⊗[R] T).toRingHom
      = f := by
  ext a
  simp [tensorLift2_tmul]

lemma tensorLift2_comp_inr {B : Type u} [CommRing B] (f : S →+* B) (g : T →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R T)) :
    (tensorLift2 f g h).comp (Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T).toRingHom
      = g := by
  ext a
  simp [tensorLift2_tmul]

lemma tensorLift2_comp_algebraMap {B : Type u} [CommRing B] (f : S →+* B) (g : T →+* B)
    (h : f.comp (algebraMap R S) = g.comp (algebraMap R T)) :
    (tensorLift2 f g h).comp (algebraMap R (S ⊗[R] T)) = f.comp (algebraMap R S) := by
  ext r
  simp [Algebra.TensorProduct.algebraMap_apply, tensorLift2_tmul]

variable [Algebra.Etale R S] [Algebra.Etale R T]

/-- The map `Y ⟶ Spec (S ⊗[R] T)` induced by maps to `Spec S` and `Spec T`. -/
def pairHom2 {Y : Z.Etale} (b₁ : Y ⟶ obj θ S) (b₂ : Y ⟶ obj θ T) : Y ⟶ obj θ (S ⊗[R] T) :=
  have h : (ringOf b₁.left).hom.comp (algebraMap R S) = (ringOf b₂.left).hom.comp (algebraMap R T) :=
    (ringOf_hom_comp b₁).trans (ringOf_hom_comp b₂).symm
  MorphismProperty.Over.homMk
    (Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (tensorLift2 _ _ h))) (by
      change _ ≫ Spec.map _ ≫ θ.inv = _
      rw [← Category.assoc, Category.assoc Y.left.toSpecΓ, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, tensorLift2_comp_algebraMap, ringOf_hom_comp b₁]
      change (Y.left.toSpecΓ ≫ Spec.map (ringOf ((Y.hom : Y.left ⟶ Z) ≫ θ.hom))) ≫ θ.inv = _
      rw [← eq_toSpecΓ_comp]
      simp) trivial

lemma pairHom2_left {Y : Z.Etale} (b₁ : Y ⟶ obj θ S) (b₂ : Y ⟶ obj θ T) :
    ∃ φ : S ⊗[R] T →+* Γ(Y.left, ⊤),
      (pairHom2 b₁ b₂).left = Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ∧
      φ.comp (Algebra.TensorProduct.includeLeft (S := R) : S →ₐ[R] S ⊗[R] T).toRingHom =
        (ringOf b₁.left).hom ∧
      φ.comp (Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T).toRingHom =
        (ringOf b₂.left).hom :=
  ⟨_, rfl, tensorLift2_comp_inl _ _ _, tensorLift2_comp_inr _ _ _⟩

lemma pairHom2_inl {Y : Z.Etale} (b₁ : Y ⟶ obj θ S) (b₂ : Y ⟶ obj θ T) :
    pairHom2 b₁ b₂ ≫ homOf θ (Algebra.TensorProduct.includeLeft (S := R) : S →ₐ[R] S ⊗[R] T) =
      b₁ := by
  apply MorphismProperty.Over.Hom.ext
  obtain ⟨φ, h, h1, -⟩ := pairHom2_left b₁ b₂
  change (pairHom2 b₁ b₂).left ≫ Spec.map _ = _
  rw [h, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  conv_rhs => rw [eq_toSpecΓ_comp b₁.left]
  congr 2
  exact congrArg CommRingCat.ofHom h1 |>.trans rfl

lemma pairHom2_inr {Y : Z.Etale} (b₁ : Y ⟶ obj θ S) (b₂ : Y ⟶ obj θ T) :
    pairHom2 b₁ b₂ ≫ homOf θ (Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T) = b₂ := by
  apply MorphismProperty.Over.Hom.ext
  obtain ⟨φ, h, -, h2⟩ := pairHom2_left b₁ b₂
  change (pairHom2 b₁ b₂).left ≫ Spec.map _ = _
  rw [h, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  conv_rhs => rw [eq_toSpecΓ_comp b₂.left]
  congr 2
  exact congrArg CommRingCat.ofHom h2 |>.trans rfl

end Pair

variable {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

lemma ptMap_famf (hx : IsFrame x) {Y : Z.Etale} (τ : Y ⟶ obj θ (S ⊗[R] Cf hx)) (y : Y.left)
    (a : AddAut M₀) :
    ptMap τ.left y (famf hx a) = if a = hf hx (τ.left y) then 1 else 0 := by
  have hfam := (isOrth_famf hx).map (ptMap τ.left y)
  have hidx : hf hx (τ.left y) = hfam.idx := by
    rw [hf_apply]
    rfl
  split_ifs with ha
  · rw [ha, hidx]
    exact hfam.idx_spec
  · have h0 := hfam.orth a hfam.idx (by rw [← hidx]; exact ha)
    have h1 := hfam.idx_spec
    rw [h1, mul_one] at h0
    exact h0

lemma eq_sum_famf (hx : IsFrame x) (t : S ⊗[R] Cf hx) :
    t = ∑ a, famf hx a * ((descEquivG (cocycleF hx) t a) ⊗ₜ[R] (1 : Cf hx)) := by
  apply (descEquivG (cocycleF hx)).injective
  rw [map_sum]
  conv_lhs => rw [eq_sum_single_mul (descEquivG (cocycleF hx) t)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, AlgEquiv.apply_symm_apply, descEquivG_tmul]
  congr 1
  ext b
  simp

lemma ringOf_qf (hx : IsFrame x) {Y : Z.Etale} (τ : Y ⟶ obj θ (S ⊗[R] Cf hx)) (s : S) :
    (ringOf (τ ≫ qf hx).left).hom s = (ringOf τ.left).hom (s ⊗ₜ 1) := by
  change (ringOf (τ.left ≫ Spec.map (CommRingCat.ofHom (incLf hx).toRingHom))).hom s = _
  rw [ringOf_comp_Spec_map]
  rfl

lemma ptMap_eq_resid {Y : Scheme.{u}} {T : CommRingCat.{u}} (m : Y ⟶ Spec T) (y : Y) (t : T) :
    ptMap m y t = resid y ((ringOf m).hom t) := rfl

end WeilConjectures.TraceFormula.Finiteness


