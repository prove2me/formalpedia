-- Prove2me | Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit
-- name    : WeilConjectures_P1Proper_TensorBaseChangeLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:41:41.939135+00:00
-- url     : https://prove2.me/theorems/8092e864-4802-4fcd-be81-ec123c88c83f
-- title:
--   Base change along subalgebras and the filtered colimit of finitely generated subalgebras, for tensor products
-- statement:
--   Let $R_0$ be a noetherian ring, $R$ and $S$ finite type algebras ($R_0\to R\to S$), and for an $R_0$-algebra $C$ write $R_C=R\otimes_{R_0}C$, $S_C=R_C\otimes_RS$.
--   - `rmap`, `smap`: the maps induced by an $R_0$-algebra map $C\to C'$; `bcEquiv`: $(R\otimes_{R_0}C)\otimes_RM\cong C\otimes_{R_0}M$, natural in $C$.
--   - An element of $C\otimes_{R_0}M$ vanishing for $C=B$ vanishes already for a finitely generated subalgebra (`exists_fg_eq_zero`); monic polynomials, Kähler differentials and flatness behave compatibly under these maps.
--
--   These are steps of the descent of finite étale algebras $S_B/R_B$ to a finitely generated subalgebra $T\subseteq B$ (limit argument).
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change along subalgebras and the filtered colimit of finitely generated subalgebras, for tensor products -/

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

universe u

section BaseChange

variable {R₀ : Type u} [CommRing R₀] {R : Type u} [CommRing R] [Algebra R₀ R]

/-- The map `R ⊗[R₀] C → R ⊗[R₀] C'` induced by `C →ₐ[R₀] C'`. -/
abbrev rmap {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C'] [Algebra R₀ C']
    (f : C →ₐ[R₀] C') : R ⊗[R₀] C →ₐ[R] R ⊗[R₀] C' :=
  Algebra.TensorProduct.map (AlgHom.id R R) f

variable (R) (M : Type u) [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]

/-- The isomorphism `(R ⊗[R₀] C) ⊗[R] M ≃ C ⊗[R₀] M`. -/
def bcEquiv (C : Type u) [CommRing C] [Algebra R₀ C] :
    (R ⊗[R₀] C) ⊗[R] M ≃ₗ[R₀] C ⊗[R₀] M :=
  ((TensorProduct.comm R _ M).restrictScalars R₀ ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R R M C).restrictScalars R₀) ≪≫ₗ
      TensorProduct.comm R₀ M C

lemma bcEquiv_tmul (C : Type u) [CommRing C] [Algebra R₀ C] (r : R) (c : C) (m : M) :
    bcEquiv R M C ((r ⊗ₜ[R₀] c) ⊗ₜ[R] m) = c ⊗ₜ[R₀] (r • m) := by
  simp [bcEquiv]

variable {R} in
lemma bcEquiv_natural {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C'] [Algebra R₀ C']
    (f : C →ₐ[R₀] C') (x : (R ⊗[R₀] C) ⊗[R] M) :
    bcEquiv R M C' (LinearMap.rTensor M (rmap (R := R) f).toLinearMap x) =
      LinearMap.rTensor M f.toLinearMap (bcEquiv R M C x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul r c => simp [bcEquiv_tmul]

end BaseChange

section Limits

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

theorem exists_fg_eq_zero (M : Type u) [AddCommGroup M] [Module R M] [Module R₀ M]
    [IsScalarTower R₀ R M] {T : Subalgebra R₀ B} (hT : T.FG) (x : (R ⊗[R₀] T) ⊗[R] M)
    (hx : LinearMap.rTensor M (rmap (R := R) T.val).toLinearMap x = 0) :
    ∃ (T' : Subalgebra R₀ B) (h : T ≤ T'), T'.FG ∧
      LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion h)).toLinearMap x = 0 := by
  have h0 : LinearMap.rTensor M T.val.toLinearMap (bcEquiv R M T x) =
      LinearMap.rTensor M T.val.toLinearMap 0 := by
    rw [← bcEquiv_natural, hx, map_zero, map_zero]
  obtain ⟨T', h, hT', h1⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hT h0
  refine ⟨T', h, hT', (bcEquiv R M T').injective ?_⟩
  rw [bcEquiv_natural, map_zero]
  simpa using h1

lemma rmap_comp_inclusion {T T' T'' : Subalgebra R₀ B} (h : T ≤ T') (h' : T' ≤ T'') :
    (rmap (R := R) (Subalgebra.inclusion h')).comp (rmap (R := R) (Subalgebra.inclusion h)) =
      rmap (R := R) (Subalgebra.inclusion (h.trans h')) := by
  rw [← Algebra.TensorProduct.map_comp]; rfl

lemma rmap_val_comp_inclusion {T T' : Subalgebra R₀ B} (h : T ≤ T') :
    (rmap (R := R) T'.val).comp (rmap (R := R) (Subalgebra.inclusion h)) = rmap (R := R) T.val := by
  rw [← Algebra.TensorProduct.map_comp]; rfl

lemma rTensor_rmap_inclusion_trans (M : Type u) [AddCommGroup M] [Module R M]
    {T T' T'' : Subalgebra R₀ B} (h : T ≤ T') (h' : T' ≤ T'') (x : (R ⊗[R₀] T) ⊗[R] M) :
    LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion h')).toLinearMap
      (LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion h)).toLinearMap x) =
    LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion (h.trans h'))).toLinearMap x := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap,
    rmap_comp_inclusion]

lemma rmap_val_inclusion {T T' : Subalgebra R₀ B} (h : T ≤ T') (x : R ⊗[R₀] T) :
    rmap (R := R) T'.val (rmap (R := R) (Subalgebra.inclusion h) x) = rmap (R := R) T.val x := by
  rw [← AlgHom.comp_apply, rmap_val_comp_inclusion]

end Limits

section Steps

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

/-- The map `(R ⊗[R₀] C) ⊗[R] S → (R ⊗[R₀] C') ⊗[R] S` induced by `C →ₐ[R₀] C'`. -/
abbrev smap {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C'] [Algebra R₀ C']
    (f : C →ₐ[R₀] C') : (R ⊗[R₀] C) ⊗[R] S →ₐ[R] (R ⊗[R₀] C') ⊗[R] S :=
  Algebra.TensorProduct.map (rmap (R := R) f) (AlgHom.id R S)

lemma smap_apply_eq_rTensor {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C']
    [Algebra R₀ C'] (f : C →ₐ[R₀] C') (x : (R ⊗[R₀] C) ⊗[R] S) :
    smap (R := R) (S := S) f x = LinearMap.rTensor S (rmap (R := R) f).toLinearMap x := rfl

lemma smap_comp_algebraMap {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C']
    [Algebra R₀ C'] (f : C →ₐ[R₀] C') :
    (smap (R := R) (S := S) f).toRingHom.comp (algebraMap (R ⊗[R₀] C) ((R ⊗[R₀] C) ⊗[R] S)) =
      (algebraMap (R ⊗[R₀] C') ((R ⊗[R₀] C') ⊗[R] S)).comp (rmap (R := R) f).toRingHom := by
  ext a <;> simp [Algebra.TensorProduct.algebraMap_apply, smap, rmap]

lemma smap_one_tmul {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C']
    [Algebra R₀ C'] (f : C →ₐ[R₀] C') (y : S) :
    smap (R := R) (S := S) f ((1 : R ⊗[R₀] C) ⊗ₜ[R] y) = (1 : R ⊗[R₀] C') ⊗ₜ[R] y := by
  simp

lemma smap_aeval {C C' : Type u} [CommRing C] [Algebra R₀ C] [CommRing C']
    [Algebra R₀ C'] (f : C →ₐ[R₀] C') (q : Polynomial (R ⊗[R₀] C)) (y : S) :
    smap (R := R) (S := S) f (Polynomial.aeval ((1 : R ⊗[R₀] C) ⊗ₜ[R] y) q) =
      Polynomial.aeval ((1 : R ⊗[R₀] C') ⊗ₜ[R] y) (q.map (rmap (R := R) f).toRingHom) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, ← smap_comp_algebraMap,
    ← smap_one_tmul f y]
  exact Polynomial.hom_eval₂ q _ (smap (R := R) (S := S) f).toRingHom _

lemma exists_monic_map_eq {T : Subalgebra R₀ B} (p : Polynomial (R ⊗[R₀] B)) (hp : p.Monic)
    (x : ℕ → R ⊗[R₀] T) (hx : ∀ i < p.natDegree, rmap (R := R) T.val (x i) = p.coeff i) :
    ∃ q : Polynomial (R ⊗[R₀] T), q.Monic ∧ q.map (rmap (R := R) T.val).toRingHom = p := by
  classical
  let n := p.natDegree
  let q : Polynomial (R ⊗[R₀] T) :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
  refine ⟨q, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  conv_rhs => rw [hp.as_sum]
  simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C ((rmap (R := R) T.val).toRingHom (x i)) *
    Polynomial.X ^ i) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hx i (Finset.mem_range.mp hi)]

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

lemma tensorKaehlerEquivBase_one_tmul_D (C : Type u) [CommRing C] [Algebra R₀ C] (y : S) :
    KaehlerDifferential.tensorKaehlerEquivBase R (R ⊗[R₀] C) S ((R ⊗[R₀] C) ⊗[R] S)
      ((1 : R ⊗[R₀] C) ⊗ₜ[R] KaehlerDifferential.D R S y) =
      KaehlerDifferential.D (R ⊗[R₀] C) ((R ⊗[R₀] C) ⊗[R] S) ((1 : R ⊗[R₀] C) ⊗ₜ[R] y) := by
  rw [KaehlerDifferential.tensorKaehlerEquivBase_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

lemma rTensor_rmap_one_tmul (M : Type u) [AddCommGroup M] [Module R M] {C C' : Type u}
    [CommRing C] [Algebra R₀ C] [CommRing C'] [Algebra R₀ C'] (f : C →ₐ[R₀] C') (m : M) :
    LinearMap.rTensor M (rmap (R := R) f).toLinearMap ((1 : R ⊗[R₀] C) ⊗ₜ[R] m) =
      (1 : R ⊗[R₀] C') ⊗ₜ[R] m := by
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

omit [Algebra R₀ R] in

lemma formallyUnramified_of_D_eq_zero {A P : Type u} [CommRing A] [CommRing P] [Algebra A P]
    (h : ∀ z, KaehlerDifferential.D A P z = 0) : Algebra.FormallyUnramified A P := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have hall : ∀ c, c ∈ Submodule.span P (Set.range (KaehlerDifferential.D A P)) → c = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx => obtain ⟨z, rfl⟩ := hx; exact h z
    | zero => rfl
    | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
    | smul r _ _ h => rw [h, smul_zero]
  rw [KaehlerDifferential.span_range_derivation] at hall
  rw [hall a Submodule.mem_top, hall b Submodule.mem_top]

end Unramified

section Flat

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

lemma flat_tensor_of_algHom {R₁ R' : Type u} [CommRing R₁] [Algebra R R₁] [CommRing R']
    [Algebra R R'] (ρ : R₁ →ₐ[R] R') [Module.Flat R₁ (R₁ ⊗[R] S)] :
    Module.Flat R' (R' ⊗[R] S) := by
  let _ : Algebra R₁ R' := ρ.toRingHom.toAlgebra
  have : IsScalarTower R R₁ R' := IsScalarTower.of_algebraMap_eq fun r ↦ (ρ.commutes r).symm
  have : Module.Flat R' (R' ⊗[R₁] (R₁ ⊗[R] S)) := Module.Flat.baseChange R₁ R' _
  exact Module.Flat.of_linearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R₁ R' R' S).symm

end Flat

section Main

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Main

end WeilConjectures.P1Proper.LimitDescent


