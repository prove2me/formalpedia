-- Prove2me | Definitions.hex_fe.hex_6d.Def_BrownOzawa_BlockOperator
-- name    : BrownOzawa_BlockOperator
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T11:11:18.267602+00:00
-- url     : https://prove2.me/theorems/fe6d2857-19e1-5309-9c48-a7b3631ee4b3
-- title:
--   Operator matrices $M_n(\mathbb B(H))$ acting on $H^n$
-- statement:
--   Let $H$ be a complex Hilbert space and $n\in\mathbb N$.
--
--   1. `Hn H n` is $H^n=H\oplus\cdots\oplus H$, the $\ell^2$ direct sum of $n$ copies of $H$.
--   2. `blockOp T` is, for a matrix $T=[T_{pq}]\in M_n(\mathbb B(H))$, the operator on $H^n$ given by $(T\xi)_p=\sum_q T_{pq}\xi_q$.
--   3. `blockHom n` is $T\mapsto$ `blockOp T` as a $*$-homomorphism $M_n(\mathbb B(H))\to\mathbb B(H^n)$, and `blockHomU n` is the same map as a unital $*$-homomorphism.
--
--   **Formalization Note** $M_n(\mathbb B(H))$ is Mathlib's `CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)` and $H^n$ is `PiLp 2 (fun _ : Fin n => H)`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Section 1.6, Theorem 1.6.1 (positivity of operator matrices used in the proof). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Mathlib

/-!
# Positivity in `Mₙ(𝔹(H))` through `𝔹(Hⁿ)`

A matrix `T ∈ Mₙ(𝔹(H))` acts on `Hⁿ = H ⊕ ⋯ ⊕ H` by `(T ξ)ₚ = ∑_q T_pq ξ_q`. This gives an
injective ⋆-homomorphism `Mₙ(𝔹(H)) → 𝔹(Hⁿ)` (`BrownOzawa.blockHom`). Injective ⋆-homomorphisms
between C⋆-algebras are order embeddings, so

`BrownOzawa.cstarMatrix_clm_nonneg_iff`: `T ≥ 0 ↔ ∑_{p,q} ⟪ξ_p, T_pq ξ_q⟫ ≥ 0` for all `ξ ∈ Hⁿ`.

This is how positivity of operator matrices is checked in the proof of Arveson's extension
theorem, where the matrices are only known through their quadratic forms.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- `Hⁿ`, the `ℓ²` direct sum of `n` copies of `H`. -/
abbrev Hn (n : ℕ) := PiLp 2 (fun _ : Fin n => H)

/-- The operator on `Hⁿ` of a matrix of operators: `(T ξ)ₚ = ∑_q T_pq ξ_q`. -/
def blockOp {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) : Hn H n →L[ℂ] Hn H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun p => ∑ q, T p q ∘L PiLp.proj 2 (fun _ : Fin n => H) q)

omit [CompleteSpace H] in
lemma blockOp_apply {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) (x : Hn H n)
    (p : Fin n) : (blockOp T x) p = ∑ q, T p q (x q) := by
  simp [blockOp]

omit [CompleteSpace H] in
lemma inner_blockOp {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) (x y : Hn H n) :
    ⟪x, blockOp T y⟫_ℂ = ∑ p, ∑ q, ⟪x p, T p q (y q)⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [blockOp_apply, inner_sum]

/-- `T ↦ blockOp T` as a ⋆-homomorphism `Mₙ(𝔹(H)) → 𝔹(Hⁿ)`. -/
def blockHom (n : ℕ) : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) →⋆ₙₐ[ℂ] (Hn H n →L[ℂ] Hn H n) where
  toFun := blockOp
  map_smul' c T := by
    ext x p
    simp [blockOp_apply, Finset.smul_sum]
  map_zero' := by
    ext x p
    simp [blockOp_apply]
  map_add' S T := by
    ext x p
    simp [blockOp_apply, Finset.sum_add_distrib]
  map_mul' S T := by
    ext x p
    change blockOp (S * T) x p = blockOp S (blockOp T x) p
    simp_rw [blockOp_apply, CStarMatrix.mul_apply, sum_apply,
      map_sum]
    exact Finset.sum_comm
  map_star' T := by
    refine (eq_adjoint_iff _ _).mpr fun x y => ?_
    change ⟪blockOp (star T) x, y⟫_ℂ = ⟪x, blockOp T y⟫_ℂ
    rw [inner_blockOp, PiLp.inner_apply]
    simp_rw [blockOp_apply, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [CStarMatrix.star_apply, star_eq_adjoint, adjoint_inner_left]

lemma blockHom_apply {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    blockHom (H := H) n T = blockOp T := rfl



omit [CompleteSpace H] in
lemma blockOp_one {n : ℕ} : blockOp (1 : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) = 1 := by
  ext x p
  rw [blockOp_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

/-- `blockHom` is unital. -/
def blockHomU (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) →⋆ₐ[ℂ] (Hn H n →L[ℂ] Hn H n) :=
  { blockHom (H := H) n with
    map_one' := blockOp_one
    commutes' := fun c => by
      change blockOp (algebraMap ℂ _ c) = algebraMap ℂ _ c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change blockHom (H := H) n (c • 1) = c • 1
      rw [map_smul, blockHom_apply, blockOp_one] }







end BrownOzawa


