-- Prove2me | solution 1 for DistMonogamy.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:55:14.895052+00:00
-- url     : https://prove2.me/submissions/599733b2-a0b6-4db2-b3c1-8d327534bb9e

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

open Matrix MatrixMap
open scoped Kronecker ComplexOrder

namespace DistMonogamy
namespace L3

/-- splitting `Fin (m i * m' i)` coordinatewise into `Fin (m i) × Fin (m' i)` -/
def splitEquiv {ι : Type*} (m m' : ι → ℕ) :
    ((i : ι) → Fin (m i * m' i)) ≃ ((i : ι) → Fin (m i)) × ((i : ι) → Fin (m' i)) where
  toFun z := (fun i => (finProdFinEquiv.symm (z i)).1, fun i => (finProdFinEquiv.symm (z i)).2)
  invFun p := fun i => finProdFinEquiv (p.1 i, p.2 i)
  left_inv z := by
    funext i
    dsimp only
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := by
    ext i <;> simp

lemma kron_id_left_apply {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (a a' : A) (b b' : B) :
    (MatrixMap.id A ℂ ⊗ₖₘ Φ) X (a, b) (a', b') =
      ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b' * X (a, c) (a', c') := by
  rw [kron_def]
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

lemma kron_single_apply {W₁ W₂ B D : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] [Fintype B] [Fintype D]
    (R : MatrixMap W₁ B ℂ) (R' : MatrixMap W₂ D ℂ) (u u' : W₁ × W₂) (b b' : B) (d d' : D) :
    (R ⊗ₖₘ R') (Matrix.single u u' 1) (b, d) (b', d') =
      R (Matrix.single u.1 u'.1 1) b b' * R' (Matrix.single u.2 u'.2 1) d d' := by
  have h : (Matrix.single u u' (1 : ℂ)) = Matrix.single u.1 u'.1 1 ⊗ₖ Matrix.single u.2 u'.2 1 := by
    rw [single_kronecker_single, mul_one]
  rw [h, kron_map_of_kron_state]
  rfl

/-- the marginal of a product extension is the product of the marginals -/
lemma glue_split {ι : Type*} [DecidableEq ι] (m m' : ι → ℕ) (S : Finset ι)
    (w : (i : {i // i ∈ S}) → Fin (m i * m' i)) (y : (i : {i // i ∉ S}) → Fin (m i * m' i)) :
    splitEquiv m m' (glue S w y) =
      (glue S (splitEquiv (fun i : {i // i ∈ S} => m i) (fun i => m' i) w).1
          (splitEquiv (fun i : {i // i ∉ S} => m i) (fun i => m' i) y).1,
        glue S (splitEquiv (fun i : {i // i ∈ S} => m i) (fun i => m' i) w).2
          (splitEquiv (fun i : {i // i ∉ S} => m i) (fun i => m' i) y).2) := by
  ext i
  · simp only [splitEquiv, Equiv.coe_fn_mk, glue]
    split_ifs <;> rfl
  · simp only [splitEquiv, Equiv.coe_fn_mk, glue]
    split_ifs <;> rfl

theorem main (p q : ℕ) {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype C] [DecidableEq C] [Fintype D]
    (ρ : Matrix (A × B) (A × B) ℂ) (τ : Matrix (C × D) (C × D) ℂ)
    (hρ : PQExtendible p q ρ) (hτ : PQExtendible p q τ) :
    PQExtendible p q (tensorStates ρ τ) := by
  classical
  obtain ⟨m, σ, hσ, hS⟩ := hρ
  obtain ⟨m', σ', hσ', hS'⟩ := hτ
  let e := splitEquiv m m'
  let Ξ : Matrix ((A × C) × ((i : Fin (p + q)) → Fin (m i * m' i)))
      ((A × C) × ((i : Fin (p + q)) → Fin (m i * m' i))) ℂ :=
    fun x y => σ (x.1.1, (e x.2).1) (y.1.1, (e y.2).1) * σ' (x.1.2, (e x.2).2) (y.1.2, (e y.2).2)
  let F : ((A × C) × ((i : Fin (p + q)) → Fin (m i * m' i))) ≃
      ((A × ((i : Fin (p + q)) → Fin (m i))) × (C × ((i : Fin (p + q)) → Fin (m' i)))) :=
    ((Equiv.refl _).prodCongr e).trans (Equiv.prodProdProdComm A C _ _)
  have hΞ : Ξ = (σ ⊗ₖ σ').submatrix F F := by
    ext x y
    rfl
  refine ⟨fun i => m i * m' i, Ξ, ⟨?_, ?_⟩, ?_⟩
  · rw [hΞ, posSemidef_submatrix_equiv]
    exact hσ.1.kronecker hσ'.1
  · rw [hΞ]
    have htr : ((σ ⊗ₖ σ').submatrix F F).trace = (σ ⊗ₖ σ').trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Fintype.sum_equiv F _ _ (fun _ => rfl)
    rw [htr, trace_kronecker, hσ.2, hσ'.2, mul_one]
  · intro S hScard
    obtain ⟨R, hR, hRρ⟩ := hS S hScard
    obtain ⟨R', hR', hRτ⟩ := hS' S hScard
    let eS := splitEquiv (fun i : {i // i ∈ S} => m i) (fun i => m' i)
    let eT := splitEquiv (fun i : {i // i ∉ S} => m i) (fun i => m' i)
    let P : MatrixMap ((i : {i // i ∈ S}) → Fin (m i * m' i))
        (((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∈ S}) → Fin (m' i))) ℂ :=
      MatrixMap.submatrix ℂ eS.symm
    refine ⟨(R ⊗ₖₘ R') ∘ₗ P, ⟨?_, ?_⟩, ?_⟩
    · exact MatrixMap.IsCompletelyPositive.comp (IsCompletelyPositive.submatrix (R := ℂ) eS.symm)
        (hR.1.kron hR'.1)
    · apply IsTracePreserving.comp _ (IsTracePreserving.kron hR.2 hR'.2)
      intro X
      simp only [P, MatrixMap.submatrix_apply, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Fintype.sum_equiv eS.symm _ _ (fun _ => rfl)
    · -- the marginal of `Ξ`
      have hmarg : ∀ (a a' : A) (c c' : C) (w w' : (i : {i // i ∈ S}) → Fin (m i * m' i)),
          marginal S Ξ ((a, c), w) ((a', c'), w') =
            marginal S σ (a, (eS w).1) (a', (eS w').1) *
              marginal S σ' (c, (eS w).2) (c', (eS w').2) := by
        intro a a' c c' w w'
        simp only [marginal, Ξ, e]
        simp only [glue_split]
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv eT _ _ (fun _ => rfl)
      ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
      rw [kron_id_left_apply]
      have hP : ∀ w w' : (i : {i // i ∈ S}) → Fin (m i * m' i),
          ((R ⊗ₖₘ R') ∘ₗ P) (Matrix.single w w' 1) (b, d) (b', d') =
            R (Matrix.single (eS w).1 (eS w').1 1) b b' *
              R' (Matrix.single (eS w).2 (eS w').2 1) d d' := by
        intro w w'
        simp only [LinearMap.comp_apply, P, MatrixMap.submatrix_apply, submatrix_single_equiv,
          Equiv.symm_symm]
        exact kron_single_apply R R' (eS w) (eS w') b b' d d'
      simp only [hP, hmarg]
      have hρe := congrFun (congrFun hRρ (a, b)) (a', b')
      have hτe := congrFun (congrFun hRτ (c, d)) (c', d')
      rw [kron_id_left_apply] at hρe hτe
      show _ = ρ (a, b) (a', b') * τ (c, d) (c', d')
      rw [← hρe, ← hτe]
      -- reindex the double sum through `eS`
      have hre : ∀ f : (((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∈ S}) → Fin (m' i))) →
          (((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∈ S}) → Fin (m' i))) → ℂ,
          ∑ w, ∑ w', f (eS w) (eS w') = ∑ u, ∑ u', f u u' := by
        intro f
        rw [← Fintype.sum_equiv eS (fun w => ∑ w', f (eS w) (eS w')) (fun u => ∑ u', f u u')]
        intro w
        exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
      rw [hre (fun u u' => R (Matrix.single u.1 u'.1 1) b b' * R' (Matrix.single u.2 u'.2 1) d d' *
        (marginal S σ (a, u.1) (a', u'.1) * marginal S σ' (c, u.2) (c', u'.2)))]
      simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))

end L3
end DistMonogamy

open DistMonogamy

theorem solution (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype C] [DecidableEq C] [Fintype D]
    (ρ : Matrix (A × B) (A × B) ℂ) (τ : Matrix (C × D) (C × D) ℂ)
    (hρ : PQExtendible p q ρ) (hτ : PQExtendible p q τ) :
    PQExtendible p q (tensorStates ρ τ) :=
  L3.main p q ρ τ hρ hτ
