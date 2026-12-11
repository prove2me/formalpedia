-- Prove2me | solution 1 for Golovanov2026ParallelSum.weighted_cycle_realization
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T15:14:47.089675+00:00
-- url     : https://prove2.me/submissions/76c9a9ef-e508-441e-a24e-d26e8229678f

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

/-!
# Weighted-cycle realization of nilpotent targets (k = 0 case of Golovanov, Theorem 3.1)

This file formalizes the "weighted-cycle case" of the construction in
Y. Golovanov, *Parallel sums of nilpotent elements: exact realization and structured
eigenvalue splitting*, arXiv:2611.33877, Section 3 (the case `k = 0`).

The target is a nilpotent matrix `J` presented in "cut-shift" form: we are given a
single cycle `σ` of `Fin d` and a set `cuts` of `≥ 2` positions.  The matrix `J`
acts by `e_y ↦ e_{σ y}` when the target `σ y` is not a cut, and by `0` otherwise.  This is
the target `J = J_{n₁} ⊕ ⋯ ⊕ J_{n_j}` of the paper after ordering the Jordan chains along
the big cycle; the cuts are the `j` block boundaries (one of them, `e₀`, plays the role of
the closing edge `L`, the others form `K`).

The construction is the paper's:
`N = n J + L`, `C = c J + K` with `n = 1 + t`, `c = 1 + t⁻¹` for some `t ∉ {0, -1}`.
Then `N + C` is the weighted cycle `S`, invertible, and `N S⁻¹ C = J`.

The theorem `solution` below is a self-contained sub-result of
`Golovanov2026ParallelSum.complete_realization`: it supplies the `k = 0` step of the
sufficiency direction (nilpotent target) in a basis-free form valid over every infinite
field, including characteristic two.
-/

open scoped BigOperators

namespace Golovanov2026ParallelSum

open Matrix

variable {F : Type*} [Field F]
variable {d : ℕ}

/-- The permutation matrix acting by `e_y ↦ e_{σ y}`. -/
noncomputable def wcPermMat (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) F :=
  (σ⁻¹).permMatrix F

@[simp] lemma wcPermMat_apply (σ : Equiv.Perm (Fin d)) (x y : Fin d) :
    wcPermMat (F := F) σ x y = if x = σ y then (1 : F) else 0 := by
  rw [wcPermMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_some_iff]
  change (if σ.symm x = y then (1 : F) else 0) = if x = σ y then (1 : F) else 0
  by_cases h : x = σ y
  · have hσ : σ.symm x = y := by rw [h]; simp
    rw [if_pos hσ, if_pos h]
  · have hσ : σ.symm x ≠ y := by
      intro hh
      apply h
      calc x = σ (σ.symm x) := by simp
        _ = σ y := by rw [hh]
    rw [if_neg hσ, if_neg h]

lemma wcPermMat_mul_inv (σ : Equiv.Perm (Fin d)) :
    wcPermMat (F := F) σ * σ.permMatrix F = 1 := by
  have h := Matrix.permMatrix_mul (R := F) (σ := σ) (τ := σ⁻¹)
  simpa [wcPermMat, Matrix.permMatrix_one] using h.symm

lemma wcPermMat_inv_mul (σ : Equiv.Perm (Fin d)) :
    σ.permMatrix F * wcPermMat (F := F) σ = 1 := by
  have h := Matrix.permMatrix_mul (R := F) (σ := σ⁻¹) (τ := σ)
  simpa [wcPermMat, Matrix.permMatrix_one] using h.symm

@[simp] lemma wcPermMat_mulVec_single (σ : Equiv.Perm (Fin d)) (y : Fin d) :
    wcPermMat (F := F) σ *ᵥ Pi.single y (1 : F) = Pi.single (σ y) (1 : F) := by
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, wcPermMat_apply, Pi.single_apply]

/-- One step of a weighted permutation matrix on a basis vector. -/
lemma diagonal_permMat_mulVec_single (σ : Equiv.Perm (Fin d)) (w : Fin d → F) (y : Fin d) :
    (diagonal w * wcPermMat (F := F) σ) *ᵥ Pi.single y (1 : F) =
      w (σ y) • Pi.single (σ y) (1 : F) := by
  rw [← Matrix.mulVec_mulVec, wcPermMat_mulVec_single, Matrix.diagonal_mulVec_single]
  ext x
  simp [Pi.smul_apply, Pi.single_apply]

/-- Powers of a weighted permutation matrix on a basis vector: the walk follows `σ` and
accumulates the weights met on the way. -/
lemma pow_diagonal_permMat_mulVec_single (σ : Equiv.Perm (Fin d)) (w : Fin d → F) (k : ℕ)
    (y : Fin d) :
    ((diagonal w * wcPermMat (F := F) σ) ^ k) *ᵥ Pi.single y (1 : F) =
      (∏ i ∈ Finset.range k, w ((σ^[i + 1]) y)) • Pi.single ((σ^[k]) y) (1 : F) := by
  induction k generalizing y with
  | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      simp
  | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, diagonal_permMat_mulVec_single, Matrix.mulVec_smul,
        ih (σ y)]
      have hiter : ∀ i, (σ^[i + 1]) (σ y) = (σ^[i + 2]) y := by
        intro i
        rw [show i + 2 = (i + 1) + 1 by omega, Function.iterate_add_apply]
        rfl
      have hlast : (σ^[k]) (σ y) = (σ^[k + 1]) y := by
        rw [Function.iterate_add_apply]
        simp
      rw [Finset.prod_range_succ', mul_comm]
      simp only [hiter, hlast, smul_smul]
      have h0 : w ((σ^[0 + 1]) y) = w (σ y) := by simp
      rw [h0]

/-- If a weight vanishes somewhere on the forward `σ`-orbit of `y` within `d` steps, then
the `d`-th power of the weighted permutation matrix kills the basis vector `e_y`. -/
lemma pow_diagonal_permMat_mulVec_eq_zero (σ : Equiv.Perm (Fin d)) (w : Fin d → F)
    (y : Fin d) (h : ∃ i ∈ Finset.range d, w ((σ^[i + 1]) y) = 0) :
    ((diagonal w * wcPermMat (F := F) σ) ^ d) *ᵥ Pi.single y (1 : F) = 0 := by
  rw [pow_diagonal_permMat_mulVec_single]
  obtain ⟨i, hi, hw⟩ := h
  rw [Finset.prod_eq_zero hi hw, zero_smul]

/-- A weighted permutation matrix whose weight vanishes on the forward orbit of every
vector is nilpotent (with `d`-th power zero). -/
lemma pow_diagonal_permMat_eq_zero (σ : Equiv.Perm (Fin d)) (w : Fin d → F)
    (h : ∀ y : Fin d, ∃ i ∈ Finset.range d, w ((σ^[i + 1]) y) = 0) :
    (diagonal w * wcPermMat (F := F) σ) ^ d = 0 := by
  ext x y
  have hcol := congrFun (pow_diagonal_permMat_mulVec_eq_zero (F := F) σ w y (h y)) x
  rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hcol

/-- `(diagonal a · P) · (Q · diagonal b) = diagonal (a * b)` when `P Q = 1`. -/
lemma diagonal_mul_perm_mul_diag {d : ℕ} (a b : Fin d → F)
    (P Q : Matrix (Fin d) (Fin d) F) (hPQ : P * Q = 1) :
    (diagonal a * P) * (Q * diagonal b) = diagonal (fun x => a x * b x) := by
  calc
    (diagonal a * P) * (Q * diagonal b) = diagonal a * (P * Q) * diagonal b := by
      noncomm_ring
    _ = diagonal a * diagonal b := by rw [hPQ, Matrix.mul_one]
    _ = diagonal (fun x => a x * b x) := by rw [Matrix.diagonal_mul_diagonal]

/-- `diagonal a · (diagonal b · P) = diagonal (a * b) · P`. -/
lemma diagonal_mul_diag_mul {d : ℕ} (a b : Fin d → F)
    (P : Matrix (Fin d) (Fin d) F) :
    diagonal a * (diagonal b * P) = diagonal (fun x => a x * b x) * P := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

/-- In an infinite field there is a scalar `t` with `t ≠ 0` and `t ≠ -1`. -/
lemma exists_t_ne_zero_ne_neg_one [Infinite F] : ∃ t : F, t ≠ 0 ∧ t ≠ -1 := by
  have hinf : (Set.univ : Set F).Infinite := Set.infinite_univ
  have hfin : ({0, -1} : Set F).Finite := (Set.finite_singleton (-1)).insert 0
  obtain ⟨t, -, ht⟩ := hinf.exists_notMem_finite hfin
  refine ⟨t, ?_, ?_⟩
  · intro h; exact ht (by simp [h])
  · intro h; exact ht (by simp [h])

end Golovanov2026ParallelSum

open Golovanov2026ParallelSum
open Matrix

/-- **Weighted-cycle case (`k = 0`) of Golovanov's Theorem 3.1.**

Let `F` be an infinite field, `d ≥ 2`, `σ` a single cycle of `Fin d` (encoded by: the
forward orbit of every `y` of length `d` covers `Fin d`).  Let `cuts` be a set of at
least two positions, with a distinguished `e₀ ∈ cuts`.  The cut-shift
`J x y = 1` iff `x = σ y` and `x` is not a cut, is a nilpotent residue: it is
`N (N+C)⁻¹ C` for nilpotent `N, C` with `N + C` invertible.

This is the `k = 0` case of the construction in arXiv:2611.33877, Section 3, written in
basis-free form (the paper's `J = J_{n₁} ⊕ ⋯ ⊕ J_{n_j}` is the cut-shift of the big
cycle through the Jordan chains, with the cuts at the block boundaries). -/
theorem solution {F : Type*} [Field F] [Infinite F] (d : ℕ) (_hm : 2 ≤ d)
    (σ : Equiv.Perm (Fin d))
    (hσ : ∀ y c : Fin d, ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ (σ^[k]) y = c)
    (cuts : Finset (Fin d)) (e₀ : Fin d) (he₀ : e₀ ∈ cuts) (hcard : 2 ≤ cuts.card) :
    IsNilpotentResidue (Matrix.of fun x y => if x ∉ cuts ∧ x = σ y then (1 : F) else 0) := by
  obtain ⟨t, ht0, htm⟩ := exists_t_ne_zero_ne_neg_one (F := F)
  let n : F := 1 + t
  let c : F := 1 + t⁻¹
  have hn : n ≠ 0 := by
    intro h
    apply htm
    have : t = -1 := by linear_combination h
    exact this
  have hc : c ≠ 0 := by
    intro h
    apply htm
    have h1 : t⁻¹ = -1 := by linear_combination h
    have h2 : (1 : F) = -t := by
      calc (1 : F) = t * t⁻¹ := (mul_inv_cancel₀ ht0).symm
        _ = t * (-1) := by rw [h1]
        _ = -t := by ring
    linear_combination h2
  have hnc : n * c = n + c := by
    simp only [n, c]
    field_simp [ht0]
    ring
  have hnc0 : n + c ≠ 0 := by
    rw [← hnc]
    exact mul_ne_zero hn hc
  let wJ : Fin d → F := fun x => if x ∈ cuts then 0 else 1
  let wN : Fin d → F := fun x => if x ∈ cuts then (if x = e₀ then 1 else 0) else n
  let wC : Fin d → F := fun x => if x ∈ cuts then (if x = e₀ then 0 else 1) else c
  let wS : Fin d → F := fun x => if x ∈ cuts then 1 else n + c
  let P : Matrix (Fin d) (Fin d) F := wcPermMat (F := F) σ
  let N : Matrix (Fin d) (Fin d) F := diagonal wN * P
  let C : Matrix (Fin d) (Fin d) F := diagonal wC * P
  let X : Matrix (Fin d) (Fin d) F := σ.permMatrix F * diagonal (fun x => (wS x)⁻¹)
  have hPP : P * σ.permMatrix F = 1 := wcPermMat_mul_inv σ
  have hQP : σ.permMatrix F * P = 1 := wcPermMat_inv_mul σ
  have hwS : ∀ x, wS x ≠ 0 := by
    intro x
    by_cases hx : x ∈ cuts
    · simp [wS, hx]
    · simp [wS, hx, hnc0]
  have hit_of_mem : ∀ (y cc : Fin d), cc ∈ cuts →
      ∃ i ∈ Finset.range d, (σ^[i + 1]) y = cc := by
    intro y cc hcc
    obtain ⟨k, hk1, hk2, hk3⟩ := hσ y cc
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [show k - 1 + 1 = k by omega]; exact hk3
  have herase_pos : 0 < (cuts.erase e₀).card := by
    rw [Finset.card_erase_of_mem he₀]
    omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp herase_pos
  rw [Finset.mem_erase] at hc₀
  have hNnil : IsNilpotent N := by
    refine ⟨d, ?_⟩
    change (diagonal wN * wcPermMat (F := F) σ) ^ d = 0
    apply pow_diagonal_permMat_eq_zero
    intro y
    obtain ⟨i, hi, hmem⟩ := hit_of_mem y c₀ hc₀.2
    refine ⟨i, hi, ?_⟩
    rw [hmem]
    simp [wN, hc₀.1, hc₀.2]
  have hCnil : IsNilpotent C := by
    refine ⟨d, ?_⟩
    change (diagonal wC * wcPermMat (F := F) σ) ^ d = 0
    apply pow_diagonal_permMat_eq_zero
    intro y
    obtain ⟨i, hi, he⟩ := hit_of_mem y e₀ he₀
    refine ⟨i, hi, ?_⟩
    rw [he]
    simp [wC, he₀]
  have hwNC : (wN + wC : Fin d → F) = wS := by
    funext x
    by_cases hx : x ∈ cuts
    · by_cases he : x = e₀
      · simp [wN, wC, wS, he, he₀]
      · simp [wN, wC, wS, hx, he]
    · simp [wN, wC, wS, hx]
  have hNC : N + C = diagonal wS * P := by
    change diagonal wN * P + diagonal wC * P = diagonal wS * P
    rw [← Matrix.add_mul, Matrix.diagonal_add]
    change diagonal (wN + wC) * P = diagonal wS * P
    rw [hwNC]
  have hSX : (diagonal wS * P) * X = 1 := by
    change (diagonal wS * P) * (σ.permMatrix F * diagonal (fun x => (wS x)⁻¹)) = 1
    rw [diagonal_mul_perm_mul_diag wS (fun x => (wS x)⁻¹) P (σ.permMatrix F) hPP]
    rw [show (fun x => wS x * (wS x)⁻¹) = (fun _ => (1 : F)) from funext fun x => mul_inv_cancel₀ (hwS x)]
    exact diagonal_one
  have hSinv : (diagonal wS * P)⁻¹ = X := Matrix.inv_eq_right_inv hSX
  have hw : (fun x => wN x * (wS x)⁻¹ * wC x) = wJ := by
    funext x
    by_cases hx : x ∈ cuts
    · by_cases he : x = e₀
      · simp [wN, wC, wS, wJ, he, he₀]
      · simp [wN, wC, wS, wJ, hx, he]
    · simp only [wN, wC, wS, wJ, hx, if_false]
      calc n * (n + c)⁻¹ * c = (n * c) * (n + c)⁻¹ := by ring
        _ = (n + c) * (n + c)⁻¹ := by rw [hnc]
        _ = 1 := mul_inv_cancel₀ hnc0
  have hPar : N * (N + C)⁻¹ * C = diagonal wJ * P := by
    rw [hNC, hSinv]
    change (diagonal wN * P) * (σ.permMatrix F * diagonal (fun x => (wS x)⁻¹)) *
      (diagonal wC * P) = diagonal wJ * P
    rw [diagonal_mul_perm_mul_diag wN (fun x => (wS x)⁻¹) P (σ.permMatrix F) hPP]
    rw [diagonal_mul_diag_mul (fun x => wN x * (wS x)⁻¹) wC P]
    rw [show (fun x => (wN x * (wS x)⁻¹) * wC x) = wJ from hw]
  have hJ : (Matrix.of fun x y => if x ∉ cuts ∧ x = σ y then (1 : F) else 0) =
      diagonal wJ * P := by
    ext x y
    rw [Matrix.diagonal_mul]
    simp only [P, wcPermMat_apply, Matrix.of_apply, wJ]
    by_cases hx : x ∈ cuts <;> by_cases hxy : x = σ y <;> simp [hx, hxy]
  refine ⟨N, C, hNnil, hCnil, ?_, ?_⟩
  · rw [hNC]
    exact isUnit_iff_exists_inv.mpr ⟨X, hSX⟩
  · change (Matrix.of fun x y => if x ∉ cuts ∧ x = σ y then (1 : F) else 0) =
      N * (N + C)⁻¹ * C
    rw [hPar]
    exact hJ
