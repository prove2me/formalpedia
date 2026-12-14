-- Prove2me | solution 1 for EisertEntQIT.Negativity.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:59:42.429056+00:00
-- url     : https://prove2.me/submissions/38ce6907-6359-4dd4-94c4-079c0f32d54a

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

set_option autoImplicit false

open EisertEntQIT.Negativity
open Matrix

namespace P2M_15cf4bb9

variable {d : Type} [Fintype d] [DecidableEq d]

lemma trace_cfc {M : Matrix d d ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace = ∑ j, ((f (hM.eigenvalues j) : ℝ) : ℂ) := by
  rw [hM.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

lemma traceNorm_eq_sum_sqrt (X : Matrix d d ℂ) :
    traceNorm X = ∑ j, Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues j) := by
  unfold traceNorm matAbs
  rw [trace_cfc (isHermitian_conjTranspose_mul_self X)]
  simp

lemma cfc_sqrt_sq {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    cfc Real.sqrt (Mᴴ * M) = cfc (fun x : ℝ => |x|) M := by
  have h1 : Mᴴ * M = M ^ 2 := by rw [hM.eq, sq]
  have hsa : IsSelfAdjoint M := hM.isSelfAdjoint
  rw [h1, ← cfc_comp_pow Real.sqrt 2 M]
  congr 1
  funext x
  exact Real.sqrt_sq_eq_abs x

lemma traceNorm_hermitian {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    traceNorm M = ∑ j, |hM.eigenvalues j| := by
  unfold traceNorm matAbs
  rw [cfc_sqrt_sq hM, trace_cfc hM]
  simp

lemma matAbs_hermitian {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    matAbs B = (hB.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun k => ((|hB.eigenvalues k| : ℝ) : ℂ)) *
      star (hB.eigenvectorUnitary : Matrix d d ℂ) := by
  unfold matAbs
  rw [cfc_sqrt_sq hB, hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma mul_star_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have := Complex.mul_conj' z
  push_cast
  exact this

lemma re_trace_le_traceNorm (X : Matrix d d ℂ) : X.trace.re ≤ traceNorm X := by
  set hP := isHermitian_conjTranspose_mul_self X
  set V : Matrix d d ℂ := (hP.eigenvectorUnitary : Matrix d d ℂ) with hV
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have hdiag : star V * (Xᴴ * X) * V = diagonal (RCLike.ofReal ∘ hP.eigenvalues) := by
    have := hP.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have htr : X.trace = (star V * X * V).trace := by
    rw [trace_mul_cycle, hVV', Matrix.one_mul]
  rw [traceNorm_eq_sum_sqrt, htr, trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro j _
  set Y := X * V with hYdef
  have hentry : (star V * X * V) j j = ∑ i, star (V i j) * Y i j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  rw [diag_apply, hentry]
  have h1 : ∑ i, ‖V i j‖ ^ 2 = 1 := by
    have := congrFun (congrFun hVV j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h' : (∑ i, ((‖V i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      rw [star_apply]
      push_cast
      rw [← Complex.conj_mul']
      rfl
    exact_mod_cast h'
  have h2 : ∑ i, ‖Y i j‖ ^ 2 = hP.eigenvalues j := by
    have := congrFun (congrFun hdiag j) j
    have hY : star V * (Xᴴ * X) * V = Yᴴ * Y := by
      simp only [hYdef, conjTranspose_mul, Matrix.mul_assoc, star_eq_conjTranspose]
    rw [hY, diagonal_apply_eq, Matrix.mul_apply] at this
    have h' : (∑ i, ((‖Y i j‖ ^ 2 : ℝ) : ℂ)) = ((hP.eigenvalues j : ℝ) : ℂ) := by
      rw [show ((hP.eigenvalues j : ℝ) : ℂ) = (RCLike.ofReal ∘ hP.eigenvalues) j from rfl,
        ← this]
      apply Finset.sum_congr rfl
      intro i _
      rw [conjTranspose_apply]
      push_cast
      rw [← Complex.conj_mul']
      rfl
    exact_mod_cast h'
  calc (∑ i, star (V i j) * Y i j).re ≤ ‖∑ i, star (V i j) * Y i j‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖V i j‖ * ‖Y i j‖ := by
        refine (norm_sum_le _ _).trans ?_
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (hP.eigenvalues j) := by
        apply Real.le_sqrt_of_sq_le
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖V i j‖) (fun i => ‖Y i j‖)
        rw [h1, h2, one_mul] at this
        exact this

lemma main_ineq (A B : Matrix d d ℂ) (hB : B.IsHermitian) :
    traceNorm (A * B * Aᴴ) ≤ (A * matAbs B * Aᴴ).trace.re := by
  have hM : (A * B * Aᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose A hB
  rw [traceNorm_hermitian hM]
  set W : Matrix d d ℂ := (hM.eigenvectorUnitary : Matrix d d ℂ) with hWdef
  set V : Matrix d d ℂ := (hB.eigenvectorUnitary : Matrix d d ℂ) with hVdef
  have hWW' : W * star W = 1 := Unitary.coe_mul_star_self _
  have hdiagM : star W * (A * B * Aᴴ) * W = diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    have := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hBspec : B = V * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star V := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have habs := matAbs_hermitian hB
  set C := star W * A * V with hCdef
  have hC : Cᴴ = star V * Aᴴ * W := by
    simp only [hCdef, conjTranspose_mul, Matrix.mul_assoc, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
  have hM' : star W * (A * B * Aᴴ) * W =
      C * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Cᴴ := by
    rw [hC]
    conv_lhs => rw [hBspec]
    simp only [hCdef, Matrix.mul_assoc]
  have hAbs' : star W * (A * matAbs B * Aᴴ) * W =
      C * diagonal (fun k => ((|hB.eigenvalues k| : ℝ) : ℂ)) * Cᴴ := by
    rw [hC, habs]
    simp only [hCdef, Matrix.mul_assoc]
    rfl
  have htr : (star W * (A * matAbs B * Aᴴ) * W).trace = (A * matAbs B * Aᴴ).trace := by
    rw [trace_mul_cycle, hWW', Matrix.one_mul]
  have entry : ∀ (f : d → ℝ) (j : d),
      (C * diagonal (fun k => ((f k : ℝ) : ℂ)) * Cᴴ) j j =
        ∑ k, ((f k * ‖C j k‖ ^ 2 : ℝ) : ℂ) := by
    intro f j
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_diagonal, conjTranspose_apply, mul_assoc, mul_comm ((f k : ℂ)), ← mul_assoc,
      mul_star_eq]
    push_cast
    ring
  rw [← htr, hAbs', trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro j _
  have hμ : ((hM.eigenvalues j : ℝ) : ℂ) = ∑ k, ((hB.eigenvalues k * ‖C j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← entry]
    rw [show (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) = RCLike.ofReal ∘ hB.eigenvalues from rfl,
      ← hM', hdiagM, diagonal_apply_eq]
    rfl
  have hμ' : hM.eigenvalues j = ∑ k, hB.eigenvalues k * ‖C j k‖ ^ 2 := by
    exact_mod_cast hμ
  rw [diag_apply, entry, hμ']
  rw [show (∑ k, ((|hB.eigenvalues k| * ‖C j k‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ k, |hB.eigenvalues k| * ‖C j k‖ ^ 2 by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact Complex.ofReal_re _]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖C j k‖)]

end P2M_15cf4bb9

open P2M_15cf4bb9 in
theorem solution (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    traceNorm (A * B * Aᴴ) ≤ traceNorm (Aᴴ * A * matAbs B) := by
  refine (main_ineq A B hB).trans ?_
  have : (A * matAbs B * Aᴴ).trace = (Aᴴ * A * matAbs B).trace := by
    rw [trace_mul_cycle]
  rw [this]
  exact re_trace_le_traceNorm _
