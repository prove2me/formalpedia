-- Prove2me | solution 1 for QEntropyRemainder.ineq_2_9
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:43:53.944894+00:00
-- url     : https://prove2.me/submissions/db9583e2-4674-480e-9dc3-945ffa9c1d2b

import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions

open scoped Matrix ComplexOrder
open Matrix QEntropyRemainder
open QAlgorithms (IsDensityMatrix)

namespace QEntropyRemainder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

/-- Express the trace of the product in the two eigenbases. -/
private theorem trace_cfc_mul {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace.re =
      ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
        Complex.normSq ((star (hA.eigenvectorUnitary : Matrix n n ℂ) *
          (hB.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let X := diagonal (fun i => (f (hA.eigenvalues i) : ℂ))
  let Y := diagonal (fun j => (g (hB.eigenvalues j) : ℂ))
  let C := star U * V
  suffices htrace : (cfc f A * cfc g B).trace = (X * C * Y * star C).trace by
    rw [htrace]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Y, X, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (((f (hA.eigenvalues i) : ℂ) * C i j * (g (hB.eigenvalues j) : ℂ)) *
      (star C) j i).re = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    change (((f (hA.eigenvalues i) : ℂ) * C i j * (g (hB.eigenvalues j) : ℂ)) *
      (starRingEnd ℂ) (C i j)).re = _
    rw [mul_right_comm (f (hA.eigenvalues i) : ℂ), mul_assoc,
      Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [spectral_cfc hA f, spectral_cfc hB g]
  change (U * X * star U * (V * Y * star V)).trace = _
  calc
    _ = (U * (X * C * Y * star V)).trace := by simp only [C, mul_assoc]
    _ = ((X * C * Y * star V) * U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [C, star_mul, star_star, mul_assoc]

private theorem spectral_support {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsub : SuppLE A B) (i j : n)
    (hj : hB.eigenvalues j = 0) :
    hA.eigenvalues i * Complex.normSq ((star (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.eigenvectorUnitary : Matrix n n ℂ)) i j) = 0 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let X := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hker : B *ᵥ ⇑(hB.eigenvectorBasis j) = 0 := by
    rw [hB.mulVec_eigenvectorBasis, hj, zero_smul]
  have hAker := hsub _ hker
  rw [← hB.eigenvectorUnitary_mulVec] at hAker
  change A *ᵥ (V *ᵥ Pi.single j 1) = 0 at hAker
  have hcolumn : (star U * (A * V)) *ᵥ Pi.single j 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAker, Matrix.mulVec_zero]
  have hdiagonal : star U * (A * V) = X * (star U * V) := by
    have hAeq : A = U * X * star U := by
      exact (cfc_id ℝ A hA.isSelfAdjoint).symm.trans (spectral_cfc hA id)
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    calc
      _ = (star U * U) * X * star U * V := by rw [hAeq]; simp only [mul_assoc]
      _ = _ := by rw [hU, one_mul, mul_assoc]
  rw [hdiagonal, Matrix.mulVec_single_one] at hcolumn
  have hij := congrFun hcolumn i
  change (X * (star U * V)) i j = 0 at hij
  rw [show X = diagonal (fun i => (hA.eigenvalues i : ℂ)) from rfl, Matrix.diagonal_mul,
    mul_eq_zero, Complex.ofReal_eq_zero] at hij
  change hA.eigenvalues i * Complex.normSq ((star U * V) i j) = 0
  rcases hij with hi | hij
  · rw [hi, zero_mul]
  · rw [hij, Complex.normSq_zero, mul_zero]

/-- Scalar Jensen inequality for the eigenvalue pairs. Zero weights contribute zero. -/
private theorem spectral_jensen {ι : Type*} [Fintype ι] (r s w : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, r i * w i = 1) (hsub : ∀ i, s i = 0 → r i * w i = 0) :
    -2 * Real.log (∑ i, Real.sqrt (r i) * Real.sqrt (s i) * w i) ≤
      ∑ i, r i * (Real.log (r i) - Real.log (s i)) * w i := by
  let p (i : ι) := r i * w i
  let x (i : ι) := (Real.log (s i) - Real.log (r i)) / 2
  have heval (i : ι) : p i * Real.exp (x i) = Real.sqrt (r i) * Real.sqrt (s i) * w i := by
    by_cases hri : r i = 0
    · simp [p, hri]
    by_cases hsi : s i = 0
    · simp [p, hsub i hsi, hsi]
    have hpos : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm hri)
    have hsqrt : Real.sqrt (r i) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    change (r i * w i) * Real.exp ((Real.log (s i) - Real.log (r i)) / 2) = _
    rw [← Real.log_div hsi hri, Real.exp_half,
      Real.exp_log (div_pos (lt_of_le_of_ne (hs i) (Ne.symm hsi)) hpos), Real.sqrt_div (hs i)]
    field_simp [hsqrt]
    linear_combination (Real.sqrt (s i) * w i) * (Real.mul_self_sqrt (hr i)).symm
  have hj := convexOn_exp.map_sum_le (t := (Finset.univ : Finset ι))
    (w := p) (p := x) (fun i _ => mul_nonneg (hr i) (hw i)) ht (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, heval] at hj
  have hpos := (Real.exp_pos _).trans_le hj
  have hlog := (Real.log_le_log_iff (Real.exp_pos _) hpos).2 hj
  rw [Real.log_exp] at hlog
  have hsum : ∑ i, p i * x i =
      -(∑ i, r i * (Real.log (r i) - Real.log (s i)) * w i) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [p, x]
    ring
  rw [hsum] at hlog
  linarith

end QEntropyRemainder

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hsupp : SuppLE ρ σ) :
    relEntropy ρ σ ≥ -2 * Real.log (msqrt ρ * msqrt σ).trace.re := by
  let hA := hρ.1.isHermitian
  let hB := hσ.1.isHermitian
  let r (ij : n × n) := hA.eigenvalues ij.1
  let s (ij : n × n) := hB.eigenvalues ij.2
  let w (ij : n × n) := Complex.normSq ((star (hA.eigenvectorUnitary : Matrix n n ℂ) *
    (hB.eigenvectorUnitary : Matrix n n ℂ)) ij.1 ij.2)
  have hcfcρ : cfc (id : ℝ → ℝ) ρ = ρ := cfc_id ℝ ρ hA.isSelfAdjoint
  have hcfcσ : cfc (fun _ : ℝ => 1) σ = 1 := cfc_const_one ℝ σ hB.isSelfAdjoint
  have ht : ∑ ij, r ij * w ij = 1 := by
    have h := trace_cfc_mul hA hB id (fun _ => 1)
    rw [hcfcρ, hcfcσ, mul_one, hρ.2, Complex.one_re] at h
    simpa only [Fintype.sum_prod_type, r, w, id_eq, mul_one] using h.symm
  have hroot : (msqrt ρ * msqrt σ).trace.re =
      ∑ ij, Real.sqrt (r ij) * Real.sqrt (s ij) * w ij := by
    simpa only [msqrt, Fintype.sum_prod_type, r, s, w] using
      trace_cfc_mul hA hB Real.sqrt Real.sqrt
  have hD : relEntropy ρ σ = ∑ ij, r ij * (Real.log (r ij) - Real.log (s ij)) * w ij := by
    have hself := trace_cfc_mul hA hB (fun x => x * Real.log x) (fun _ => 1)
    have hcross := trace_cfc_mul hA hB id Real.log
    have hfin : (spectrum ℝ ρ).Finite := Matrix.finite_real_spectrum
    have hprod : cfc (fun x => x * Real.log x) ρ = ρ * cfc Real.log ρ := by
      have h := cfc_mul id Real.log ρ (hfin.continuousOn id) (hfin.continuousOn Real.log)
      rw [hcfcρ] at h
      exact h
    rw [hcfcσ, mul_one, hprod] at hself
    rw [hcfcρ] at hcross
    rw [relEntropy, mlog, mlog, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hself, hcross]
    simp only [Fintype.sum_prod_type, r, s, w, mul_one, id_eq, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
  rw [hroot, hD]
  exact spectral_jensen r s w (fun ij => hρ.1.eigenvalues_nonneg ij.1)
    (fun ij => hσ.1.eigenvalues_nonneg ij.2) (fun _ => Complex.normSq_nonneg _) ht
    (fun ij hj => spectral_support hA hB hsupp ij.1 ij.2 hj)
