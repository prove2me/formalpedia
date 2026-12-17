-- Prove2me | solution 1 for WSSRobust.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:31:29.181943+00:00
-- url     : https://prove2.me/submissions/a6b287fc-06c0-4203-a9b6-045507655009

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

open WSSRobust
open QAlgorithms QAlgorithms.Schur

namespace Lemma10Aux

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
lemma traceNorm_hermitian (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold traceNorm
  have hsa : IsSelfAdjoint A := hA
  have h1 : Aᴴ * A = A ^ 2 := by rw [hA.eq, sq]
  rw [h1, ← cfc_comp_pow (R := ℝ) Real.sqrt 2 A (ha := hsa)]
  have h2 : (fun x : ℝ => Real.sqrt (x ^ 2)) = fun x => |x| := by
    funext x; exact Real.sqrt_sq_eq_abs x
  rw [h2, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  simp

/-- `Tr[A h] = Σ_i λ_i (U† h U)_{ii}` for the eigen-decomposition `A = U diag(λ) U†`. -/
lemma trace_mul_eq (A h : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (A * h).trace = ∑ i, (hA.eigenvalues i : ℂ) *
      ((star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) * h *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)) i i := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- Diagonal entries of `U† h U` are convex combinations of the eigenvalues of `h`. -/
lemma diag_entry (h : Matrix ι ι ℂ) (hh : h.IsHermitian) (U : Matrix ι ι ℂ)
    (hU : star U * U = 1) (i : ι) :
    (star U * h * U) i i = ((∑ j, hh.eigenvalues j *
        Complex.normSq ((star (hh.eigenvectorUnitary : Matrix ι ι ℂ) * U) j i) : ℝ) : ℂ) ∧
    ∑ j, Complex.normSq ((star (hh.eigenvectorUnitary : Matrix ι ι ℂ) * U) j i) = 1 := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hVdef
  have hV : V * star V = 1 := Unitary.coe_mul_star_self _
  set W : Matrix ι ι ℂ := star V * U with hWdef
  have hsW : star W = star U * V := by
    rw [hWdef, StarMul.star_mul, star_star]
  have hdecomp : star U * h * U = star W * diagonal (RCLike.ofReal ∘ hh.eigenvalues) * W := by
    conv_lhs => rw [hh.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hsW, hWdef]
    simp only [Matrix.mul_assoc]
    rfl
  have hWW : star W * W = 1 := by
    rw [hsW, hWdef]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU]
  constructor
  · rw [hdecomp]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_conj_mul_self, mul_right_comm]
    show star (W j i) * W j i * ((hh.eigenvalues j : ℝ) : ℂ) =
      ((hh.eigenvalues j : ℝ) : ℂ) * (star (W j i) * W j i)
    ring
  · have h1 : (star W * W) i i = 1 := by rw [hWW, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    have h2 : ((∑ j, Complex.normSq (W j i) : ℝ) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.normSq_eq_conj_mul_self, Matrix.star_apply, RCLike.star_def]
    exact_mod_cast h2

end Lemma10Aux

open Lemma10Aux in
/-- Lemma 10 (Only the spread of h matters), arXiv:2610.03582v3, p. 10, eq. (17). Let `A` be
Hermitian and traceless and `h` Hermitian (on any finite-dimensional space). Then
`|Tr[A h]| ≤ ½ ‖A‖₁ · spread(h)`. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (A h : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hA0 : A.trace = 0) (hh : h.IsHermitian) :
    ‖(A * h).trace‖ ≤ 1 / 2 * traceNorm A * spread h := by
  classical
  -- notation
  have hspread : spread h = (⨆ j, hh.eigenvalues j) - (⨅ j, hh.eigenvalues j) := by
    rw [spread, dif_pos hh]
  have htn : traceNorm A = ∑ i, |hA.eigenvalues i| := traceNorm_hermitian A hA
  have hU : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self _
  -- the diagonal entries `m i`
  set m : ι → ℝ := fun i => ∑ j, hh.eigenvalues j *
      Complex.normSq ((star (hh.eigenvectorUnitary : Matrix ι ι ℂ) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j i) with hmdef
  have hm : ∀ i, (star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * h *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)) i i = (m i : ℂ) := fun i =>
    (diag_entry h hh _ hU i).1
  have hw : ∀ i, ∑ j, Complex.normSq ((star (hh.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j i) = 1 := fun i => (diag_entry h hh _ hU i).2
  have hmax : ∀ i, m i ≤ ⨆ j, hh.eigenvalues j := by
    intro i
    have hb : ∀ j, hh.eigenvalues j ≤ ⨆ j, hh.eigenvalues j := fun j =>
      le_ciSup (Set.finite_range _).bddAbove j
    calc m i ≤ ∑ j, (⨆ j, hh.eigenvalues j) *
          Complex.normSq ((star (hh.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j i) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hb j) (Complex.normSq_nonneg _)
      _ = ⨆ j, hh.eigenvalues j := by rw [← Finset.mul_sum, hw i, mul_one]
  have hmin : ∀ i, (⨅ j, hh.eigenvalues j) ≤ m i := by
    intro i
    have hb : ∀ j, (⨅ j, hh.eigenvalues j) ≤ hh.eigenvalues j := fun j =>
      ciInf_le (Set.finite_range _).bddBelow j
    calc (⨅ j, hh.eigenvalues j) = ∑ j, (⨅ j, hh.eigenvalues j) *
          Complex.normSq ((star (hh.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j i) := by
          rw [← Finset.mul_sum, hw i, mul_one]
      _ ≤ m i := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hb j) (Complex.normSq_nonneg _)
  have htr : (A * h).trace = ((∑ i, hA.eigenvalues i * m i : ℝ) : ℂ) := by
    rw [trace_mul_eq A h hA]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [hm i]
  have hsum0 : ∑ i, hA.eigenvalues i = 0 := by
    have h1 := hA.trace_eq_sum_eigenvalues
    rw [hA0] at h1
    have h2 := congrArg Complex.re h1
    simp at h2
    linarith
  rw [htr, Complex.norm_real, Real.norm_eq_abs, htn, hspread]
  set c : ℝ := ((⨆ j, hh.eigenvalues j) + (⨅ j, hh.eigenvalues j)) / 2 with hc
  have hshift : ∑ i, hA.eigenvalues i * m i = ∑ i, hA.eigenvalues i * (m i - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
  rw [hshift]
  calc |∑ i, hA.eigenvalues i * (m i - c)| ≤ ∑ i, |hA.eigenvalues i * (m i - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |hA.eigenvalues i| * |m i - c| := by simp only [abs_mul]
    _ ≤ ∑ i, |hA.eigenvalues i| *
          (((⨆ j, hh.eigenvalues j) - (⨅ j, hh.eigenvalues j)) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith [hmax i, hmin i]
    _ = 1 / 2 * (∑ i, |hA.eigenvalues i|) *
          ((⨆ j, hh.eigenvalues j) - (⨅ j, hh.eigenvalues j)) := by
        rw [← Finset.sum_mul]; ring
