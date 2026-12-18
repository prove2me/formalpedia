-- Prove2me | solution 1 for SharpQMix.theorem_2_iii
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:24:42.245034+00:00
-- url     : https://prove2.me/submissions/58358cef-e979-4899-bfac-338ff69b3ae4

import Mathlib
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_7a.hex_50.Def_SharpQMix_Rates
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_66.hex_ac.Thm_SharpQMix_eq_16

open scoped Matrix ComplexOrder MatrixOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The functional calculus of a Hermitian matrix in its eigenbasis. -/
lemma cfc_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((g (hX.eigenvalues k) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hX.cfc_eq g]
  simp [Matrix.IsHermitian.cfc, Function.comp_def]

lemma spec_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [Function.comp_def]

lemma trace_conj (U D : Matrix n n ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma trace_cfc (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    (cfc g X).trace = ∑ i, ((g (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_diag X hX g, trace_conj _ _ (Unitary.star_mul_self_of_mem (hX.eigenvectorUnitary).prop),
    Matrix.trace_diagonal]


end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

lemma integrableOn_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => (a + max r 0)⁻¹ * (b + max r 0)⁻¹) (Set.Ioi 0) := by
  set m := min a b with hm
  have hm0 : 0 < m := lt_min ha hb
  have hg : IntegrableOn (fun r : ℝ => ((m + r) ^ 2)⁻¹) (Set.Ioi 0) := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -(m + r)⁻¹) (((m + x) ^ 2)⁻¹) x := by
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx
      have hne : m + x ≠ 0 := by positivity
      have h := (((hasDerivAt_id x).const_add m).inv hne).neg
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
    refine integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) (l := 0) ?_
    have : Tendsto (fun r : ℝ => m + r) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp this).neg
  refine hg.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      refine Continuous.mul ?_ ?_
      · exact Continuous.inv₀ (by fun_prop) (fun r => by have := le_max_right r 0; positivity)
      · exact Continuous.inv₀ (by fun_prop) (fun r => by have := le_max_right r 0; positivity)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [max_eq_left hr0.le, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [pow_two, mul_inv]
    have h1 : (a + r)⁻¹ ≤ (m + r)⁻¹ := by
      apply inv_anti₀ (by positivity); have := min_le_left a b; linarith
    have h2 : (b + r)⁻¹ ≤ (m + r)⁻¹ := by
      apply inv_anti₀ (by positivity); have := min_le_right a b; linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)


end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma eig_nonneg_of_psd (X : Matrix n n ℂ) (hX : X.PosSemidef) (k : n) :
    0 ≤ hX.1.eigenvalues k := hX.eigenvalues_nonneg k

lemma sum_eig_eq_trace (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ∑ k, hX.eigenvalues k = X.trace.re := by
  rw [hX.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

lemma eig_le_one_of_density (X : Matrix n n ℂ) (hX : X.PosSemidef) (h1 : X.trace = 1) (k : n) :
    hX.1.eigenvalues k ≤ 1 := by
  have hs := sum_eig_eq_trace X hX.1
  rw [h1, Complex.one_re] at hs
  rw [← hs]
  exact Finset.single_le_sum (f := fun k => hX.1.eigenvalues k) (fun j _ => hX.eigenvalues_nonneg j)
    (Finset.mem_univ k)

/-- `(X + r)⁻¹` in the eigenbasis. -/
lemma inv_shift_diag (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    (X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
      (hX.1.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) *
          star (hX.1.eigenvectorUnitary : Matrix n n ℂ) := by
  set U := (hX.1.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hX.1.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hX.1.eigenvectorUnitary).prop
  have hpos : ∀ k, 0 < hX.1.eigenvalues k + r := fun k => by
    have := hX.eigenvalues_nonneg k; linarith
  apply Matrix.inv_eq_right_inv
  have hXd := spec_diag X hX.1
  have e : X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hXd]
    have : Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) =
        Matrix.diagonal (fun k => ((hX.1.eigenvalues k : ℝ) : ℂ)) +
          ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hU2]
  rw [e]
  have : U * Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) * star U *
      (U * Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) * star U) =
      U * (Matrix.diagonal (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ)) *
        Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ))) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
  rw [this, Matrix.diagonal_mul_diagonal]
  have hd : (fun k => ((hX.1.eigenvalues k + r : ℝ) : ℂ) * (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) =
      fun _ => (1 : ℂ) := by
    funext k
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos k).ne', Complex.ofReal_one]
  rw [hd, show (Matrix.diagonal fun _ : n => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, hU2]

lemma trace_inv_shift (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    ((X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace.re = ∑ k, (hX.1.eigenvalues k + r)⁻¹ := by
  have hU1 : star (hX.1.eigenvectorUnitary : Matrix n n ℂ) *
      (hX.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (hX.1.eigenvectorUnitary).prop
  rw [inv_shift_diag X hX r hr, trace_conj _ _ hU1, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ => Complex.ofReal_re _)

/-- the scalar layer function `x/(1+r) − 1 + r/(x+r)` -/
noncomputable def psi (r x : ℝ) : ℝ := x / (1 + r) - 1 + r / (x + r)

lemma psi_eq (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    psi r x = x * (x - 1) * ((1 + r)⁻¹ * (x + r)⁻¹) := by
  unfold psi
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < x + r := by linarith
  field_simp
  ring

lemma integrable_psi (x : ℝ) (hx : 0 ≤ x) : IntegrableOn (fun r => psi r x) (Set.Ioi 0) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    refine (integrableOn_zero).congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    simp [psi, hr0.ne']
  · have hi : IntegrableOn (fun r : ℝ => x * (x - 1) * ((1 + max r 0)⁻¹ * (x + max r 0)⁻¹))
        (Set.Ioi 0) := (integrableOn_inv_mul 1 x one_pos h).const_mul (x * (x - 1))
    refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    rw [psi_eq r x hr0 h.le]
    simp only [max_eq_left hr0.le]

/-- `∫₀^∞ ψ_r(x) dr = x log x`. -/
lemma integral_psi (x : ℝ) (hx : 0 ≤ x) : ∫ r in Set.Ioi 0, psi r x = x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp only [zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun r hr => ?_)).trans
      (by simp)
    have hr0 : (0 : ℝ) < r := hr
    simp [psi, hr0.ne']
  · set g : ℝ → ℝ := fun r => x * (Real.log (1 + r) - Real.log (x + r)) with hg
    have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g (psi r x) r := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have h1 : (1 + r) ≠ 0 := by linarith
      have h2 : (x + r) ≠ 0 := by linarith
      have d1 := ((hasDerivAt_id r).const_add 1).log h1
      have d2 := ((hasDerivAt_id r).const_add x).log h2
      have := (d1.sub d2).const_mul x
      refine this.congr_deriv ?_
      rw [psi_eq r x hr0 h.le]
      simp only [id]
      field_simp
      ring
    have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
      apply ContinuousAt.continuousWithinAt
      have c1 : ContinuousAt (fun r : ℝ => Real.log (1 + r)) 0 :=
        (continuousAt_const.add continuousAt_id).log (by norm_num)
      have c2 : ContinuousAt (fun r : ℝ => Real.log (x + r)) 0 :=
        (continuousAt_const.add continuousAt_id).log (by simp; linarith)
      exact continuousAt_const.mul (c1.sub c2)
    have hlim : Tendsto g atTop (𝓝 0) := by
      have hq : Tendsto (fun r : ℝ => 1 + (1 - x) / (x + r)) atTop (𝓝 1) := by
        have : Tendsto (fun r : ℝ => (1 - x) / (x + r)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
        simpa using this.const_add 1
      have hl : Tendsto (fun r : ℝ => Real.log (1 + (1 - x) / (x + r))) atTop (𝓝 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
        rw [Real.log_one] at this
        exact this
      have h2 := hl.const_mul x
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      simp only [hg]
      congr 1
      have h1 : (0 : ℝ) < 1 + r := by linarith
      have h3 : (0 : ℝ) < x + r := by linarith
      rw [← Real.log_div h1.ne' h3.ne']
      congr 1
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrable_psi x h.le) hlim]
    simp [hg]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

/-- the integrand of the entropy representation -/
noncomputable def Fr (X : Matrix n n ℂ) (r : ℝ) : ℝ :=
  X.trace.re / (1 + r) - (Fintype.card n : ℝ) +
    r * ((X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace.re

lemma Fr_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    Fr X r = ∑ k, psi r (hX.1.eigenvalues k) := by
  unfold Fr psi
  rw [trace_inv_shift X hX r hr, ← sum_eig_eq_trace X hX.1, Finset.sum_div, Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [div_eq_mul_inv]

lemma vnEntropy_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    FuchsThesis.Holevo.vnEntropy X = -∫ r in Set.Ioi 0, Fr X r := by
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hX.1]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => Fr_eq X hX r hr)]
  rw [integral_finsetSum _ (fun k _ => integrable_psi _ (hX.eigenvalues_nonneg k))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_psi _ (hX.eigenvalues_nonneg k), Real.negMulLog]
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖A k l‖² ≤ A k k · A l l` for `A ≥ 0`. -/
lemma psd_entry_sq_le (A : Matrix n n ℂ) (hA : A.PosSemidef) (k l : n) :
    ‖A k l‖ ^ 2 ≤ (A k k).re * (A l l).re := by
  have h0 : 0 ≤ A := hA.nonneg
  set S := CFC.sqrt A with hS
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A h0
  have hSh : Sᴴ = S := by
    have : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
    rw [← Matrix.star_eq_conjTranspose]; exact this.star_eq
  have hsym : ∀ a b, S b a = star (S a b) := by
    intro a b
    conv_lhs => rw [← hSh]
    rfl
  have hkk : (A k k).re = ∑ j, ‖S k j‖ ^ 2 := by
    rw [← hSS, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsym k j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hll : (A l l).re = ∑ j, ‖S j l‖ ^ 2 := by
    rw [← hSS, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsym j l, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h1 : ‖A k l‖ ≤ ∑ j, ‖S k j‖ * ‖S j l‖ := by
    rw [← hSS, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖S k j‖) (fun j => ‖S j l‖)
  rw [hkk, hll]
  calc ‖A k l‖ ^ 2 ≤ (∑ j, ‖S k j‖ * ‖S j l‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma unitary_entry_le (U : Matrix n n ℂ) (hU : star U * U = 1) (i j : n) : ‖U i j‖ ≤ 1 := by
  have h : (star U * U) j j = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at h
  have h2 : ∑ a, ‖U a j‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    simp only [Matrix.star_apply, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun a => ‖U a j‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- entries of a unitary conjugate are bounded by the entrywise `ℓ¹` norm -/
lemma conj_entry_le (U H : Matrix n n ℂ) (hU : star U * U = 1) (k l : n) :
    ‖(star U * H * U) k l‖ ≤ ∑ a, ∑ b, ‖H a b‖ := by
  have e : (star U * H * U) k l = ∑ a, ∑ b, star (U a k) * H a b * U b l := by
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun b _ => ?_))))
  rw [norm_mul, norm_mul, norm_star]
  have h1 := unitary_entry_le U hU a k
  have h2 := unitary_entry_le U hU b l
  have h3 := norm_nonneg (H a b)
  calc ‖U a k‖ * ‖H a b‖ * ‖U b l‖ ≤ 1 * ‖H a b‖ * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (norm_nonneg _) (by positivity)
    _ = ‖H a b‖ := by ring

/-- the scalar estimate `|(λ+r)⁻² − (1+r)⁻²| √λ ≤ 2 / (r √r (1+r))` for `λ ∈ [0,1]` -/
lemma scalar_dom (lam r : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hr : 0 < r) :
    |((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹| * Real.sqrt lam ≤
      2 / (r * Real.sqrt r * (1 + r)) := by
  have hlr : 0 < lam + r := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hdiff : |((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹| ≤ 2 / ((lam + r) ^ 2 * (1 + r)) := by
    have e : ((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹ =
        (1 - lam) * (1 + lam + 2 * r) / ((lam + r) ^ 2 * (1 + r) ^ 2) := by
      field_simp
      ring
    rw [e, abs_of_nonneg (by apply div_nonneg <;> [apply mul_nonneg <;> linarith; positivity])]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 - lam) * (1 + lam + 2 * r) ≤ 2 * (1 + r) := by nlinarith
    have h4 : 0 < (lam + r) ^ 2 * (1 + r) := by positivity
    nlinarith
  have hsq : Real.sqrt lam * (r * Real.sqrt r) ≤ (lam + r) ^ 2 := by
    have a1 : Real.sqrt lam ≤ Real.sqrt (lam + r) := Real.sqrt_le_sqrt (by linarith)
    have a2 : Real.sqrt r ≤ Real.sqrt (lam + r) := Real.sqrt_le_sqrt (by linarith)
    have a3 : r ≤ lam + r := by linarith
    have a4 : Real.sqrt (lam + r) * Real.sqrt (lam + r) = lam + r := Real.mul_self_sqrt hlr.le
    have b1 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
    calc Real.sqrt lam * (r * Real.sqrt r) ≤ Real.sqrt (lam + r) * ((lam + r) * Real.sqrt (lam + r)) := by
          apply mul_le_mul a1 (mul_le_mul a3 a2 hsr.le hlr.le) (by positivity) (Real.sqrt_nonneg _)
      _ = (lam + r) ^ 2 := by nlinarith [a4]
  calc |((lam + r) ^ 2)⁻¹ - ((1 + r) ^ 2)⁻¹| * Real.sqrt lam
      ≤ 2 / ((lam + r) ^ 2 * (1 + r)) * Real.sqrt lam :=
        mul_le_mul_of_nonneg_right hdiff (Real.sqrt_nonneg _)
    _ ≤ 2 / (r * Real.sqrt r * (1 + r)) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < 2 * (1 + r) := by positivity
        nlinarith [hsq]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_conjD_mul (U X : Matrix n n ℂ) (d : n → ℂ) :
    (U * Matrix.diagonal d * star U * X).trace = ∑ k, d k * (star U * X * U) k k := by
  rw [show U * Matrix.diagonal d * star U * X = U * (Matrix.diagonal d * star U * X) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm U]
  rw [show Matrix.diagonal d * star U * X * U = Matrix.diagonal d * (star U * X * U) by
    simp only [Matrix.mul_assoc]]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- the key domination estimate for the derivative of the entropy integrand -/
lemma dom_bound (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (hA : A.PosSemidef) (hωA : (ω - A).PosSemidef) (r : ℝ) (hr : 0 < r) :
    ‖((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
        (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace‖ ≤
      4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) / (r * Real.sqrt r * (1 + r)) := by
  set U := (hω.1.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam := hω.1.eigenvalues with hlam
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hω.1.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hω.1.eigenvectorUnitary).prop
  set h := ∑ a, ∑ b, ‖H a b‖ with hh
  set c : ℝ := ((1 + r) ^ 2)⁻¹ with hc
  set M := Complex.I • (H * A - A * H) with hM
  set R := (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ with hR
  have hRd : R = U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U :=
    inv_shift_diag ω hω r hr
  have htrM : M.trace = 0 := by
    rw [hM, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H A, sub_self, smul_zero]
  -- `tr(RMR) = Σ_k ((λ_k+r)⁻² − c) (U⋆MU)_kk`
  have hQ : (R * M * R).trace =
      ∑ k, ((((lam k + r) ^ 2)⁻¹ - c : ℝ) : ℂ) * (star U * M * U) k k := by
    have h1 : (R * M * R).trace = (R * R * M).trace := by
      rw [Matrix.trace_mul_comm (R * M) R, Matrix.mul_assoc]
    have h2 : R * R = U * Matrix.diagonal (fun k => ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ)) * star U := by
      rw [hRd]
      have : U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U) =
          U * (Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
      rw [this, Matrix.diagonal_mul_diagonal]
      congr 3
      funext k
      rw [← Complex.ofReal_mul, pow_two, mul_inv]
    have h3 : (star U * M * U).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, htrM]
    rw [h1, h2, trace_conjD_mul]
    have h4 : ∑ k, ((c : ℝ) : ℂ) * (star U * M * U) k k = 0 := by
      rw [← Finset.mul_sum]
      have : ∑ k, (star U * M * U) k k = (star U * M * U).trace := rfl
      rw [this, h3, mul_zero]
    rw [← sub_zero (∑ k, _), ← h4, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast
    ring
  -- conjugated data
  set H' := star U * H * U with hH'
  set A' := star U * A * U with hA'
  have hmulc : ∀ X Y : Matrix n n ℂ, star U * (X * Y) * U = (star U * X * U) * (star U * Y * U) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hU2, Matrix.one_mul]
  have hM' : star U * M * U = Complex.I • (H' * A' - A' * H') := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hmulc, hmulc]
  have hA'psd : A'.PosSemidef := by
    have := hA.conjTranspose_mul_mul_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hωd : star U * ω * U = Matrix.diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [spec_diag ω hω.1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
  have hA'kk : ∀ k, (A' k k).re ≤ lam k := by
    intro k
    have hP : (star U * (ω - A) * U).PosSemidef := by
      have := hωA.conjTranspose_mul_mul_same U
      rwa [← Matrix.star_eq_conjTranspose] at this
    have h0 := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hωd, Complex.sub_re] at h0
    simp at h0
    simpa [hA'] using h0
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hω.eigenvalues_nonneg k
  have hlam1 : ∀ k, lam k ≤ 1 := fun k => eig_le_one_of_density ω hω hω1 k
  have hA'e : ∀ k l, ‖A' k l‖ ≤ Real.sqrt (lam k) ∧ ‖A' l k‖ ≤ Real.sqrt (lam k) := by
    intro k l
    have hkk := hA'kk k
    have hll := hA'kk l
    have hk0 : 0 ≤ (A' k k).re := (Complex.nonneg_iff.mp (hA'psd.diag_nonneg (i := k))).1
    have hl0 : 0 ≤ (A' l l).re := (Complex.nonneg_iff.mp (hA'psd.diag_nonneg (i := l))).1
    have hprod : (A' k k).re * (A' l l).re ≤ lam k := by
      have := hlam1 l
      nlinarith [hlam0 k]
    constructor
    · apply Real.le_sqrt_of_sq_le
      exact (psd_entry_sq_le A' hA'psd k l).trans hprod
    · apply Real.le_sqrt_of_sq_le
      have := psd_entry_sq_le A' hA'psd l k
      nlinarith
  have hH'e : ∀ k l, ‖H' k l‖ ≤ h := fun k l => conj_entry_le U H hU1 k l
  have hh0 : 0 ≤ h := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  -- termwise estimate
  have hterm : ∀ k, ‖((((lam k + r) ^ 2)⁻¹ - c : ℝ) : ℂ) * (star U * M * U) k k‖ ≤
      (Fintype.card n : ℝ) * (2 * h) * (2 / (r * Real.sqrt r * (1 + r))) := by
    intro k
    rw [hM', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hcomm : ‖(H' * A' - A' * H') k k‖ ≤ (Fintype.card n : ℝ) * (2 * h * Real.sqrt (lam k)) := by
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hl : ∀ l, ‖H' k l * A' l k - A' k l * H' l k‖ ≤ 2 * h * Real.sqrt (lam k) := by
        intro l
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have e1 := (hA'e k l).2
        have e2 := (hA'e k l).1
        have f1 := hH'e k l
        have f2 := hH'e l k
        have g1 : ‖H' k l‖ * ‖A' l k‖ ≤ h * Real.sqrt (lam k) :=
          mul_le_mul f1 e1 (norm_nonneg _) hh0
        have g2 : ‖A' k l‖ * ‖H' l k‖ ≤ Real.sqrt (lam k) * h :=
          mul_le_mul e2 f2 (norm_nonneg _) (Real.sqrt_nonneg _)
        linarith
      calc ∑ l, ‖H' k l * A' l k - A' k l * H' l k‖ ≤ ∑ _l : n, 2 * h * Real.sqrt (lam k) :=
            Finset.sum_le_sum (fun l _ => hl l)
        _ = (Fintype.card n : ℝ) * (2 * h * Real.sqrt (lam k)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs := scalar_dom (lam k) r (hlam0 k) (hlam1 k) hr
    calc |((lam k + r) ^ 2)⁻¹ - c| * ‖(H' * A' - A' * H') k k‖
        ≤ |((lam k + r) ^ 2)⁻¹ - c| * ((Fintype.card n : ℝ) * (2 * h * Real.sqrt (lam k))) :=
          mul_le_mul_of_nonneg_left hcomm (abs_nonneg _)
      _ = (Fintype.card n : ℝ) * (2 * h) * (|((lam k + r) ^ 2)⁻¹ - c| * Real.sqrt (lam k)) := by ring
      _ ≤ (Fintype.card n : ℝ) * (2 * h) * (2 / (r * Real.sqrt r * (1 + r))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
  rw [hQ]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `X ↦ Re tr X` as an `ℝ`-linear map -/
noncomputable def trRe : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun X := X.trace.re
  map_add' X Y := by simp [Matrix.trace_add]
  map_smul' c X := by simp [Matrix.trace_smul]

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_trace_re (f : ℝ → Matrix n n ℂ) (f' : Matrix n n ℂ) (t : ℝ)
    (h : HasDerivAt f f' t) : HasDerivAt (fun u => (f u).trace.re) f'.trace.re t := by
  have := (LinearMap.toContinuousLinearMap (trRe (n := n))).hasFDerivAt.comp_hasDerivAt t h
  exact this

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_inv (X : ℝ → Matrix n n ℂ) (X' : Matrix n n ℂ) (t : ℝ)
    (hX : HasDerivAt X X' t) (hU : IsUnit (X t)) :
    HasDerivAt (fun u => (X u)⁻¹) (-((X t)⁻¹ * X' * (X t)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hU
  have hl : HasFDerivAt (𝕜 := ℝ) Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (↑u⁻¹ : Matrix n n ℂ) ↑u⁻¹)) (X t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h := hl.comp_hasDerivAt t hX
  have e : ∀ M : Matrix n n ℂ, M⁻¹ = Ring.inverse M := fun M => Matrix.nonsing_inv_eq_ringInverse M
  have hinv : (↑u⁻¹ : Matrix n n ℂ) = (X t)⁻¹ := by
    rw [e, ← hu, Ring.inverse_unit]
  have hfun : (fun v => (X v)⁻¹) = Ring.inverse ∘ X := by
    funext v
    simp only [Function.comp, e]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [hinv]
  simp

lemma shift_isUnit (X : Matrix n n ℂ) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r) :
    IsUnit (X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
  have h1 : (((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hr)
  exact (Matrix.PosDef.posSemidef_add hX h1).isUnit

/-- the derivative of the entropy integrand -/
noncomputable def dFr (X M : Matrix n n ℂ) (r : ℝ) : ℝ :=
  r * (-((X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * M *
    (X + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace.re

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_Fr (ω : ℝ → Matrix n n ℂ) (M : Matrix n n ℂ) (t r : ℝ) (hr : 0 < r)
    (hω : HasDerivAt ω M t) (hpsd : (ω t).PosSemidef) (hM : M.trace = 0) :
    HasDerivAt (fun u => Fr (ω u) r) (dFr (ω t) M r) t := by
  have h1 := (hasDerivAt_trace_re ω M t hω).div_const (1 + r)
  have h2 := hasDerivAt_inv (fun u => ω u + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) M t
    (hω.add_const _) (shift_isUnit _ hpsd r hr)
  have h3 := (hasDerivAt_trace_re _ _ t h2).const_mul r
  have h4 := (h1.sub_const (Fintype.card n : ℝ)).add h3
  unfold Fr dFr
  refine h4.congr_deriv ?_
  rw [hM, Complex.zero_re, zero_div, zero_add]

/-- integrability of the dominating function `1/(√r (1+r))` -/
lemma integrable_dom : IntegrableOn (fun r : ℝ => 1 / (Real.sqrt r * (1 + r))) (Set.Ioi 0) := by
  set g : ℝ → ℝ := fun r => 2 * Real.arctan (Real.sqrt r) with hg
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (1 / (Real.sqrt x * (1 + x))) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hs := Real.hasDerivAt_sqrt hx0.ne'
    have ha := (Real.hasDerivAt_arctan (Real.sqrt x)).comp x hs
    have := ha.const_mul 2
    refine this.congr_deriv ?_
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    field_simp
    rw [hsq]
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    exact continuous_const.mul (Real.continuous_arctan.comp Real.continuous_sqrt)
  have hlim : Tendsto g atTop (𝓝 (2 * (Real.pi / 2))) := by
    have h1 : Tendsto (fun r => Real.arctan (Real.sqrt r)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_sqrt_atTop
    exact h1.const_mul 2
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    positivity) hlim

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma contOn_psi_sum (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    ContinuousOn (fun r => ∑ k, psi r (hX.1.eigenvalues k)) (Set.Ioi 0) := by
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  have hk := hX.eigenvalues_nonneg k
  unfold psi
  refine ((continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_).sub
    continuousOn_const).add (continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_)
  · intro r hr; have : (0 : ℝ) < r := hr; simp; linarith
  · intro r hr; have : (0 : ℝ) < r := hr; simp; linarith

lemma meas_Fr (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    AEStronglyMeasurable (fun r => Fr X r) (volume.restrict (Set.Ioi 0)) := by
  refine ((contOn_psi_sum X hX).aestronglyMeasurable measurableSet_Ioi).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (Fr_eq X hX r hr).symm

lemma integrable_Fr (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    Integrable (fun r => Fr X r) (volume.restrict (Set.Ioi 0)) := by
  have hi : Integrable (fun r => ∑ k, psi r (hX.1.eigenvalues k)) (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ (fun k _ => integrable_psi _ (hX.eigenvalues_nonneg k))
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (Fr_eq X hX r hr).symm

lemma contOn_dFr (X M : Matrix n n ℂ) (hX : X.PosSemidef) :
    ContinuousOn (fun r => dFr X M r) (Set.Ioi 0) := by
  set U := (hX.1.eigenvectorUnitary : Matrix n n ℂ)
  set G : ℝ → Matrix n n ℂ := fun r =>
    U * Matrix.diagonal (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)) * star U with hG
  have hGc : ContinuousOn G (Set.Ioi 0) := by
    have hd : ContinuousOn (fun r : ℝ => (fun k => (((hX.1.eigenvalues k + r)⁻¹ : ℝ) : ℂ)))
        (Set.Ioi 0) := by
      refine continuousOn_pi.mpr (fun k => ?_)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (continuousOn_const.add continuousOn_id).inv₀ (fun r hr => ?_)
      have := hX.eigenvalues_nonneg k
      have : (0 : ℝ) < r := hr
      simp only [Pi.add_apply, id_eq]
      linarith
    have hdiag := (continuous_id.matrix_diagonal (n := n)).comp_continuousOn hd
    exact (continuousOn_const.mul hdiag).mul continuousOn_const
  have hrepr : ∀ r ∈ Set.Ioi (0 : ℝ), dFr X M r = r * (-(G r * M * G r)).trace.re := by
    intro r hr
    unfold dFr
    rw [inv_shift_diag X hX r hr]
  refine ContinuousOn.congr ?_ hrepr
  refine continuousOn_id.mul ?_
  have h1 : ContinuousOn (fun r => -(G r * M * G r)) (Set.Ioi 0) :=
    ((hGc.mul continuousOn_const).mul hGc).neg
  exact Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_trace).comp_continuousOn h1)

lemma dFr_bound (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (hA : A.PosSemidef) (hωA : (ω - A).PosSemidef) (r : ℝ) (hr : 0 < r) :
    ‖dFr ω (Complex.I • (H * A - A * H)) r‖ ≤
      4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) * (1 / (Real.sqrt r * (1 + r))) := by
  have hb := dom_bound ω A H hω hω1 hA hωA r hr
  unfold dFr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  have h1 : |(-((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
      (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace.re| ≤
      ‖((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
        (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace‖ := by
    rw [Matrix.trace_neg, Complex.neg_re, abs_neg]
    exact Complex.abs_re_le_norm _
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  calc r * |(-((ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * (Complex.I • (H * A - A * H)) *
        (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace.re|
      ≤ r * (4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) / (r * Real.sqrt r * (1 + r))) :=
        mul_le_mul_of_nonneg_left (h1.trans hb) hr.le
    _ = 4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) * (1 / (Real.sqrt r * (1 + r))) := by
        field_simp

open scoped Matrix.Norms.L2Operator in
/-- **Differentiability of the entropy** along a curve `ω_t` of density matrices with
`ω_t' = i[H, A_t]`, `0 ≤ A_t ≤ ω_t`. -/
lemma entropy_hasDerivAt (ω A : ℝ → Matrix n n ℂ) (H : Matrix n n ℂ)
    (hω : ∀ t, (ω t).PosSemidef) (hω1 : ∀ t, (ω t).trace = 1)
    (hA : ∀ t, (A t).PosSemidef) (hωA : ∀ t, (ω t - A t).PosSemidef)
    (hd : ∀ t, HasDerivAt ω (Complex.I • (H * A t - A t * H)) t) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (ω t))
      (-∫ r in Set.Ioi 0, dFr (ω 0) (Complex.I • (H * A 0 - A 0 * H)) r) 0 := by
  set C : ℝ := 4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) with hC
  have hM0 : ∀ t, (Complex.I • (H * A t - A t * H)).trace = 0 := by
    intro t
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H (A t), sub_self, smul_zero]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun t r => Fr (ω t) r) (F' := fun t r => dFr (ω t) (Complex.I • (H * A t - A t * H)) r)
    (x₀ := 0) (bound := fun r => C * (1 / (Real.sqrt r * (1 + r)))) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall (fun t => meas_Fr (ω t) (hω t)))
    (integrable_Fr (ω 0) (hω 0))
    ((contOn_dFr (ω 0) _ (hω 0)).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact dFr_bound (ω t) (A t) H (hω t) (hω1 t) (hA t) (hωA t) r hr)
    (integrable_dom.const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact hasDerivAt_Fr ω _ t r hr (hd t) (hω t) (hM0 t))
  have hfun : (fun t => FuchsThesis.Holevo.vnEntropy (ω t)) =
      fun t => -∫ r in Set.Ioi 0, Fr (ω t) r := funext (fun t => vnEntropy_eq _ (hω t))
  rw [hfun]
  exact key.2.neg

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- `∫₀^∞ r((a+r)⁻² − (b+r)⁻²) dr = log b − log a` -/
lemma integral_g (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹)) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi 0, r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹) = Real.log b - Real.log a := by
  set G : ℝ → ℝ := fun r => Real.log (a + r) + a / (a + r) - Real.log (b + r) - b / (b + r) with hG
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt G (r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹)) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have h1 : a + r ≠ 0 := by linarith
    have h2 : b + r ≠ 0 := by linarith
    have d1 := ((hasDerivAt_id r).const_add a).log h1
    have d2 := (hasDerivAt_const r a).div ((hasDerivAt_id r).const_add a) h1
    have d3 := ((hasDerivAt_id r).const_add b).log h2
    have d4 := (hasDerivAt_const r b).div ((hasDerivAt_id r).const_add b) h2
    have := ((d1.add d2).sub d3).sub d4
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hcont : ContinuousWithinAt G (Set.Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have c1 : ContinuousAt (fun r : ℝ => a + r) 0 := continuousAt_const.add continuousAt_id
    have c2 : ContinuousAt (fun r : ℝ => b + r) 0 := continuousAt_const.add continuousAt_id
    have n1 : a + 0 ≠ 0 := by linarith
    have n2 : b + 0 ≠ 0 := by linarith
    exact (((c1.log n1).add (continuousAt_const.div c1 n1)).sub (c2.log n2)).sub
      (continuousAt_const.div c2 n2)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have t1 : Tendsto (fun r : ℝ => a / (a + r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have t2 : Tendsto (fun r : ℝ => b / (b + r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have hq : Tendsto (fun r : ℝ => 1 + (a - b) / (b + r)) atTop (𝓝 1) := by
      have : Tendsto (fun r : ℝ => (a - b) / (b + r)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
      simpa using this.const_add 1
    have t3 : Tendsto (fun r : ℝ => Real.log (1 + (a - b) / (b + r))) atTop (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      rw [Real.log_one] at this
      exact this
    have hsum := (t3.add t1).sub t2
    simp only [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [hG]
    have h1 : (0 : ℝ) < a + r := by linarith
    have h2 : (0 : ℝ) < b + r := by linarith
    have : Real.log (1 + (a - b) / (b + r)) = Real.log (a + r) - Real.log (b + r) := by
      rw [← Real.log_div h1.ne' h2.ne']
      congr 1
      field_simp
      ring
    rw [this]
    ring
  have hint : IntegrableOn (fun r : ℝ => r * (((a + r) ^ 2)⁻¹ - ((b + r) ^ 2)⁻¹)) (Set.Ioi 0) := by
    rcases le_total a b with hab | hab
    · refine integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun r hr => ?_) hlim
      have hr0 : (0 : ℝ) < r := hr
      apply mul_nonneg hr0.le
      rw [sub_nonneg]
      apply inv_anti₀ (by positivity)
      nlinarith
    · refine integrableOn_Ioi_deriv_of_nonpos hcont hderiv (fun r hr => ?_) hlim
      have hr0 : (0 : ℝ) < r := hr
      apply mul_nonpos_of_nonneg_of_nonpos hr0.le
      rw [sub_nonpos]
      apply inv_anti₀ (by positivity)
      nlinarith
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp only [hG, add_zero]
  rw [div_self ha.ne', div_self hb.ne']
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Identification of the entropy derivative**: `Λ = Re(−i tr(H [A, log ω]))`. -/
lemma Lambda_eq (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hA : A.PosSemidef)
    (hωA : (ω - A).PosSemidef) :
    -∫ r in Set.Ioi 0, dFr ω (Complex.I • (H * A - A * H)) r =
      (-(Complex.I * (H * (A * cfc Real.log ω - cfc Real.log ω * A)).trace)).re := by
  set U := (hω.1.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam := hω.1.eigenvalues with hlam
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hω.1.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hω.1.eigenvectorUnitary).prop
  set H' := star U * H * U with hH'
  set A' := star U * A * U with hA'
  set M := Complex.I • (H * A - A * H) with hM
  have hmulc : ∀ X Y : Matrix n n ℂ, star U * (X * Y) * U = (star U * X * U) * (star U * Y * U) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hU2, Matrix.one_mul]
  have hA'psd : A'.PosSemidef := by
    have := hA.conjTranspose_mul_mul_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hωd : star U * ω * U = Matrix.diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [spec_diag ω hω.1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
  have hA'kk : ∀ k, (A' k k).re ≤ lam k := by
    intro k
    have hP : (star U * (ω - A) * U).PosSemidef := by
      have := hωA.conjTranspose_mul_mul_same U
      rwa [← Matrix.star_eq_conjTranspose] at this
    have h0 := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hωd, Complex.sub_re] at h0
    simp at h0
    simpa [hA'] using h0
  have hA'0 : ∀ k, 0 ≤ (A' k k).re := fun k =>
    (Complex.nonneg_iff.mp (hA'psd.diag_nonneg (i := k))).1
  have hpos : ∀ k l, A' l k ≠ 0 → 0 < lam k ∧ 0 < lam l := by
    intro k l hne
    have hsq := psd_entry_sq_le A' hA'psd l k
    have hn : 0 < ‖A' l k‖ ^ 2 := by positivity
    have hk0 : 0 ≤ lam k := hω.eigenvalues_nonneg k
    have hl0 : 0 ≤ lam l := hω.eigenvalues_nonneg l
    constructor
    · rcases hk0.lt_or_eq with h | h
      · exact h
      · exfalso
        have : (A' k k).re ≤ 0 := by have := hA'kk k; rw [← h] at this; exact this
        have : (A' l l).re * (A' k k).re ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (hA'0 l) this
        linarith
    · rcases hl0.lt_or_eq with h | h
      · exact h
      · exfalso
        have : (A' l l).re ≤ 0 := by have := hA'kk l; rw [← h] at this; exact this
        have : (A' l l).re * (A' k k).re ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg this (hA'0 k)
        linarith
  set c : n → n → ℂ := fun k l => Complex.I * H' k l * A' l k with hc
  set g : n → n → ℝ → ℝ := fun k l r => r * (((lam k + r) ^ 2)⁻¹ - ((lam l + r) ^ 2)⁻¹) with hg
  -- representation of the integrand
  have hrepr : ∀ r ∈ Set.Ioi (0 : ℝ), -dFr ω M r = (∑ k, ∑ l, c k l * ((g k l r : ℝ) : ℂ)).re := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    set R := (ω + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ with hR
    have hRd : R = U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U :=
      inv_shift_diag ω hω r hr0
    have h1 : (R * M * R).trace = (R * R * M).trace := by
      rw [Matrix.trace_mul_comm (R * M) R, Matrix.mul_assoc]
    have h2 : R * R = U * Matrix.diagonal (fun k => ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ)) * star U := by
      rw [hRd]
      have : U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) * star U) =
          U * (Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => (((lam k + r)⁻¹ : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
      rw [this, Matrix.diagonal_mul_diagonal]
      congr 3
      funext k
      rw [← Complex.ofReal_mul, pow_two, mul_inv]
    have hM' : star U * M * U = Complex.I • (H' * A' - A' * H') := by
      rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hmulc, hmulc]
    have htr : (R * M * R).trace = ∑ k, ∑ l, ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Complex.I * (H' k l * A' l k - A' k l * H' l k)) := by
      rw [h1, h2, trace_conjD_mul, hM']
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    unfold dFr
    rw [← hR, Matrix.trace_neg, Complex.neg_re, mul_neg, neg_neg, htr]
    -- rearrange the double sum
    have hsplit : ∑ k, ∑ l, ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Complex.I * (H' k l * A' l k - A' k l * H' l k)) =
        ∑ k, ∑ l, ((((lam k + r) ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (H' k l * A' l k)) -
        ∑ k, ∑ l, ((((lam l + r) ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (H' k l * A' l k)) := by
      rw [Finset.sum_comm (f := fun k l => ((((lam l + r) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Complex.I * (H' k l * A' l k))), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [hsplit, ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [hc, hg]
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  -- termwise integrals
  have hkl : ∀ k l, Integrable (fun r => c k l * ((g k l r : ℝ) : ℂ)) (volume.restrict (Set.Ioi 0)) ∧
      ∫ r in Set.Ioi 0, c k l * ((g k l r : ℝ) : ℂ) =
        c k l * ((Real.log (lam l) - Real.log (lam k) : ℝ) : ℂ) := by
    intro k l
    by_cases h0 : A' l k = 0
    · have hc0 : c k l = 0 := by simp [hc, h0]
      simp [hc0]
    · obtain ⟨hk, hl⟩ := hpos k l h0
      obtain ⟨hi, hv⟩ := integral_g (lam k) (lam l) hk hl
      refine ⟨(hi.ofReal).const_mul (c k l), ?_⟩
      rw [integral_const_mul, integral_complex_ofReal]
      simp only [hg]
      rw [hv]
  have hint : Integrable (fun r => ∑ k, ∑ l, c k l * ((g k l r : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hkl k l).1))
  rw [← integral_neg, setIntegral_congr_fun measurableSet_Ioi hrepr]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [hre, integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hkl k l).1))]
  simp_rw [integral_finsetSum _ (fun l _ => (hkl _ l).1)]
  simp_rw [fun k l => (hkl k l).2]
  -- the right-hand side in the eigenbasis
  have hLd : cfc Real.log ω = U * Matrix.diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) * star U :=
    cfc_diag ω hω.1 Real.log
  have hLc : star U * cfc Real.log ω * U = Matrix.diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) := by
    rw [hLd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
  set D := Matrix.diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) with hD
  have hconj : ∀ X : Matrix n n ℂ, (H * X).trace = (H' * (star U * X * U)).trace := by
    intro X
    rw [hH', ← hmulc, Matrix.trace_mul_comm (star U * (H * X)) U, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul]
  have hX : star U * (A * cfc Real.log ω - cfc Real.log ω * A) * U = A' * D - D * A' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmulc, hmulc, hLc]
  have htrsum : (H' * (A' * D - D * A')).trace = ∑ k, ∑ l, H' k l *
      (A' l k * ((Real.log (lam k) : ℝ) : ℂ) - ((Real.log (lam l) : ℝ) : ℂ) * A' l k) := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.sub_apply, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hconj, hX, htrsum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [hc]
  push_cast
  ring

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma expI_mul_expnegI (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _
    (Commute.neg_right (Commute.refl ((Complex.I * (t : ℂ)) • H))), add_neg_cancel,
    NormedSpace.exp_zero]

lemma expnegI_mul_expI (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _
    (Commute.neg_left (Commute.refl ((Complex.I * (t : ℂ)) • H))), neg_add_cancel,
    NormedSpace.exp_zero]

lemma star_expI (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 2
  simp [Complex.conj_ofReal]

lemma evolve_eq (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) (X : Matrix n n ℂ) :
    SharpQMix.evolve H t X = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * X *
      star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) := by
  unfold SharpQMix.evolve
  rw [star_expI H hH t]

lemma evolve_psd (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) (X : Matrix n n ℂ)
    (hX : X.PosSemidef) : (SharpQMix.evolve H t X).PosSemidef := by
  rw [evolve_eq H hH t X]
  have := hX.conjTranspose_mul_mul_same (star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)))
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at this

lemma evolve_trace (H : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    (SharpQMix.evolve H t X).trace = X.trace := by
  unfold SharpQMix.evolve
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, expnegI_mul_expI, Matrix.one_mul]

lemma evolve_zero (H : Matrix n n ℂ) (X : Matrix n n ℂ) : SharpQMix.evolve H 0 X = X := by
  unfold SharpQMix.evolve
  simp

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_expI (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((Complex.I * (u : ℂ)) • H))
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (Complex.I • H)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t
  have e : ∀ u : ℝ, (Complex.I * (u : ℂ)) • H = u • (Complex.I • H) := by
    intro u
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  simp only [e]
  exact h

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_expnegI (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((-(Complex.I * (u : ℂ))) • H))
      (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * (-(Complex.I • H))) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • H)) t
  have e : ∀ u : ℝ, (-(Complex.I * (u : ℂ))) • H = u • (-(Complex.I • H)) := by
    intro u
    rw [smul_neg, ← Complex.coe_smul, smul_smul, mul_comm, neg_smul]
  simp only [e]
  exact h

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_evolve (H : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    HasDerivAt (fun u => SharpQMix.evolve H u X)
      (Complex.I • (H * SharpQMix.evolve H t X - SharpQMix.evolve H t X * H)) t := by
  unfold SharpQMix.evolve
  have h1 := hasDerivAt_expI H t
  have h2 := hasDerivAt_expnegI H t
  have h := (h1.mul_const X).mul h2
  refine h.congr_deriv ?_
  set E := NormedSpace.exp ((Complex.I * (t : ℂ)) • H)
  set E' := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)
  have hc : E * (Complex.I • H) = (Complex.I • H) * E := by
    have : Commute ((Complex.I * (t : ℂ)) • H) (Complex.I • H) :=
      ((Commute.refl H).smul_left _).smul_right _
    exact (this.exp_left).eq
  rw [hc]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
  abel

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

lemma smul_psd_real (X : Matrix n n ℂ) (hX : X.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    (((c : ℝ) : ℂ) • X).PosSemidef := hX.smul (by exact_mod_cast hc)

open scoped Matrix.Norms.L2Operator in
/-- the entropy derivative along the binary mixture -/
lemma deriv_binaryMix (ρ₁ ρ₂ H : Matrix n n ℂ) (p : ℝ) (hρ₁ : SharpQMix.IsDensity ρ₁)
    (hρ₂ : SharpQMix.IsDensity ρ₂) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hH : H.IsHermitian) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.binaryMix p ρ₁ ρ₂ H t))
      ((-(Complex.I * (H * (((p : ℂ) • ρ₂) * cfc Real.log (((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂) -
        cfc Real.log (((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂) * ((p : ℂ) • ρ₂))).trace)).re) 0 := by
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
  set A : ℝ → Matrix n n ℂ := fun t => (p : ℂ) • SharpQMix.evolve H t ρ₂ with hAdef
  have hZ : ∀ t, (SharpQMix.evolve H t ρ₂).PosSemidef := fun t => evolve_psd H hH t ρ₂ hρ₂.1
  have hA : ∀ t, (A t).PosSemidef := fun t => smul_psd_real _ (hZ t) p hp0
  have hω : ∀ t, (SharpQMix.binaryMix p ρ₁ ρ₂ H t).PosSemidef := fun t =>
    (smul_psd_real ρ₁ hρ₁.1 _ hp1).add (hA t)
  have hω1 : ∀ t, (SharpQMix.binaryMix p ρ₁ ρ₂ H t).trace = 1 := by
    intro t
    unfold SharpQMix.binaryMix
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, evolve_trace, hρ₁.2, hρ₂.2]
    simp
  have hωA : ∀ t, (SharpQMix.binaryMix p ρ₁ ρ₂ H t - A t).PosSemidef := by
    intro t
    unfold SharpQMix.binaryMix
    rw [hAdef, add_sub_cancel_right]
    exact smul_psd_real ρ₁ hρ₁.1 _ hp1
  have hd : ∀ t, HasDerivAt (fun t => SharpQMix.binaryMix p ρ₁ ρ₂ H t)
      (Complex.I • (H * A t - A t * H)) t := by
    intro t
    have h := ((hasDerivAt_evolve H t ρ₂).const_smul (p : ℂ)).const_add (((1 - p : ℝ) : ℂ) • ρ₁)
    unfold SharpQMix.binaryMix
    refine h.congr_deriv ?_
    simp only [hAdef, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [smul_comm]
  have key := entropy_hasDerivAt (fun t => SharpQMix.binaryMix p ρ₁ ρ₂ H t) A H hω hω1 hA hωA hd
  rw [Lambda_eq _ _ H (hω 0) (hA 0) (hωA 0)] at key
  have h0 : SharpQMix.binaryMix p ρ₁ ρ₂ H 0 = ((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂ := by
    unfold SharpQMix.binaryMix
    rw [evolve_zero]
  have hA0 : A 0 = (p : ℂ) • ρ₂ := by
    simp only [hAdef, evolve_zero]
  rw [h0, hA0] at key
  exact key

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
lemma sq_le_norm_sq (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (((‖H‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H * H).PosSemidef := by
  have hsa : IsSelfAdjoint (H * H) := by
    have hs : star H = H := hH
    show star (H * H) = H * H
    rw [star_mul, hs]
  have h1 := hsa.le_algebraMap_norm_self
  have h2 : ‖H * H‖ = ‖H‖ ^ 2 := by
    have := CStarRing.norm_star_mul_self (x := H)
    rw [Matrix.star_eq_conjTranspose, hH.eq] at this
    rw [this, pow_two]
  rw [h2, Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h1
  rw [Complex.coe_smul]
  exact h1

open scoped Matrix.Norms.L2Operator in
/-- `|tr(H X)| ≤ ‖H‖ ‖X‖₁` -/
lemma trace_mul_le (X H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ‖(H * X).trace‖ ≤ SharpQMix.opNorm H * WildeQIT.traceNorm X := by
  have hon : SharpQMix.opNorm H = ‖H‖ := rfl
  rw [hon, Matrix.trace_mul_comm]
  by_cases h0 : ‖H‖ = 0
  · have : H = 0 := norm_eq_zero.mp h0
    subst this
    simp
  have hc : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  set A' : Matrix n n ℂ := (((‖H‖)⁻¹ : ℝ) : ℂ) • H with hA'
  have hA'le : A'ᴴ * A' ≤ 1 := by
    rw [Matrix.le_iff]
    have hAh : A'ᴴ = A' := by
      rw [hA', Matrix.conjTranspose_smul, hH.eq]
      simp [Complex.conj_ofReal]
    rw [hAh, hA', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : (1 : Matrix n n ℂ) - ((((‖H‖)⁻¹ : ℝ) : ℂ) * (((‖H‖)⁻¹ : ℝ) : ℂ)) • (H * H) =
        ((((‖H‖)⁻¹ ^ 2 : ℝ)) : ℂ) • (((‖H‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H * H) := by
      rw [smul_sub, smul_smul]
      congr 1
      · rw [← Complex.ofReal_mul]
        have : ‖H‖⁻¹ ^ 2 * ‖H‖ ^ 2 = 1 := by field_simp
        rw [this, Complex.ofReal_one, one_smul]
      · congr 1
        push_cast
        ring
    rw [e]
    exact (sq_le_norm_sq H hH).smul (by positivity)
  have hd := (BenyOreshkov.AQEC.traceNorm_dual X).2 A' hA'le
  rw [hA', Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos hc] at hd
  rw [inv_mul_le_iff₀ hc] at hd
  exact hd

/-- **Theorem 2 (i), the bound**. -/
lemma part1 (ρ₁ ρ₂ H : Matrix n n ℂ) (p : ℝ) (hρ₁ : SharpQMix.IsDensity ρ₁)
    (hρ₂ : SharpQMix.IsDensity ρ₂) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hH : H.IsHermitian) :
    ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.binaryMix p ρ₁ ρ₂ H t)) Λ 0 ∧
      |Λ| ≤ SharpQMix.opNorm H * Real.binEntropy p := by
  refine ⟨_, deriv_binaryMix ρ₁ ρ₂ H p hρ₁ hρ₂ hp hH, ?_⟩
  set B := ((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • ρ₂ with hB
  set A := (p : ℂ) • ρ₂ with hA
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
  have hApsd : A.PosSemidef := smul_psd_real _ hρ₂.1 p hp0
  have hBA : (B - A).PosSemidef := by
    rw [hB, hA, add_sub_cancel_right]
    exact smul_psd_real _ hρ₁.1 _ hp1
  have hB1 : B.trace = 1 := by
    rw [hB, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ₁.2, hρ₂.2]
    simp
  have hAtr : A.trace.re = p := by
    rw [hA, Matrix.trace_smul, hρ₂.2]
    simp
  have h16 := (SharpQMix.eq_16 A B hApsd hBA hB1 p hAtr).1
  have hX : A * cfc Real.log B - cfc Real.log B * A = SharpQMix.comm A (SharpQMix.matLog B) := rfl
  rw [hX]
  calc |(-(Complex.I * (H * SharpQMix.comm A (SharpQMix.matLog B)).trace)).re|
      ≤ ‖-(Complex.I * (H * SharpQMix.comm A (SharpQMix.matLog B)).trace)‖ := Complex.abs_re_le_norm _
    _ = ‖(H * SharpQMix.comm A (SharpQMix.matLog B)).trace‖ := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    _ ≤ SharpQMix.opNorm H * WildeQIT.traceNorm (SharpQMix.comm A (SharpQMix.matLog B)) :=
        trace_mul_le _ H hH
    _ ≤ SharpQMix.opNorm H * Real.binEntropy p := by
        apply mul_le_mul_of_nonneg_left h16
        exact norm_nonneg _

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **Differentiability of the entropy**, general form: a curve of density matrices with traceless
derivative `M t`, whose integrand derivative is uniformly dominated. -/
lemma entropy_hasDerivAt_gen (ω M : ℝ → Matrix n n ℂ) (C : ℝ)
    (hω : ∀ t, (ω t).PosSemidef) (hd : ∀ t, HasDerivAt ω (M t) t) (hM0 : ∀ t, (M t).trace = 0)
    (hbound : ∀ t r, 0 < r → ‖dFr (ω t) (M t) r‖ ≤ C * (1 / (Real.sqrt r * (1 + r)))) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (ω t))
      (-∫ r in Set.Ioi 0, dFr (ω 0) (M 0) r) 0 := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun t r => Fr (ω t) r) (F' := fun t r => dFr (ω t) (M t) r)
    (x₀ := 0) (bound := fun r => C * (1 / (Real.sqrt r * (1 + r)))) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall (fun t => meas_Fr (ω t) (hω t)))
    (integrable_Fr (ω 0) (hω 0))
    ((contOn_dFr (ω 0) _ (hω 0)).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact hbound t r hr)
    (integrable_dom.const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      exact hasDerivAt_Fr ω _ t r hr (hd t) (hω t) (hM0 t))
  have hfun : (fun t => FuchsThesis.Holevo.vnEntropy (ω t)) =
      fun t => -∫ r in Set.Ioi 0, Fr (ω t) r := funext (fun t => vnEntropy_eq _ (hω t))
  rw [hfun]
  exact key.2.neg

lemma dFr_sum {k : ℕ} (X : Matrix n n ℂ) (M : Fin k → Matrix n n ℂ) (r : ℝ) :
    dFr X (∑ i, M i) r = ∑ i, dFr X (M i) r := by
  unfold dFr
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum]

/-- integrability of the derivative integrand -/
lemma integrable_dFr (ω A H : Matrix n n ℂ) (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (hA : A.PosSemidef) (hωA : (ω - A).PosSemidef) :
    Integrable (fun r => dFr ω (Complex.I • (H * A - A * H)) r) (volume.restrict (Set.Ioi 0)) := by
  refine (integrable_dom.const_mul (4 * (Fintype.card n : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖))).mono'
    ((contOn_dFr ω _ hω).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact dFr_bound ω A H hω hω1 hA hωA r hr

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- `tr((Y ⊗ 1) N) = tr(Y Tr_B N)` -/
lemma trace_kron_one_mul (Y : Matrix X X ℂ) (N : Matrix (X × B) (X × B) ℂ) :
    ((Y ⊗ₖ (1 : Matrix B B ℂ)) * N).trace = (Y * WildeQIT.partialTraceRight N).trace := by
  have lhs : ((Y ⊗ₖ (1 : Matrix B B ℂ)) * N).trace =
      ∑ x, ∑ β, ∑ x', Y x x' * N (x', β) (x, β) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun β _ =>
      Finset.sum_congr rfl (fun x' _ => ?_)))
    simp [Finset.sum_ite_eq]
  have rhs : (Y * WildeQIT.partialTraceRight N).trace =
      ∑ x, ∑ β, ∑ x', Y x x' * N (x', β) (x, β) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, WildeQIT.partialTraceRight,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Finset.sum_comm
  rw [lhs, rhs]

lemma ptr_sub (N₁ N₂ : Matrix (X × B) (X × B) ℂ) :
    WildeQIT.partialTraceRight (N₁ - N₂) =
      WildeQIT.partialTraceRight N₁ - WildeQIT.partialTraceRight N₂ := by
  ext i j
  simp [WildeQIT.partialTraceRight, Finset.sum_sub_distrib]

lemma ptr_smul (c : ℂ) (N : Matrix (X × B) (X × B) ℂ) :
    WildeQIT.partialTraceRight (c • N) = c • WildeQIT.partialTraceRight N := by
  ext i j
  simp [WildeQIT.partialTraceRight, Finset.mul_sum]

lemma ptr_trace (N : Matrix (X × B) (X × B) ℂ) :
    (WildeQIT.partialTraceRight N).trace = N.trace := by
  simp [Matrix.trace, WildeQIT.partialTraceRight, Fintype.sum_prod_type]

lemma ptr_eq_sum (Q : Matrix (X × B) (X × B) ℂ) :
    WildeQIT.partialTraceRight Q = ∑ γ, Q.submatrix (fun i => (i, γ)) (fun j => (j, γ)) := by
  ext i j
  simp [WildeQIT.partialTraceRight, Matrix.sum_apply]

lemma ptr_psd (Q : Matrix (X × B) (X × B) ℂ) (hQ : Q.PosSemidef) :
    (WildeQIT.partialTraceRight Q).PosSemidef := by
  rw [ptr_eq_sum]
  exact Matrix.posSemidef_sum _ (fun γ _ => hQ.submatrix _)

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

lemma qf_sqrt {Z : Type} [Fintype Z] [DecidableEq Z] (Q : Matrix Z Z ℂ) (hQ : Q.PosSemidef)
    (x : Z → ℂ) :
    star x ⬝ᵥ (Q *ᵥ x) = ∑ z, ((Complex.normSq ((CFC.sqrt Q *ᵥ x) z) : ℝ) : ℂ) := by
  set S := CFC.sqrt Q with hS
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hSh : Sᴴ = S := by
    have h : IsSelfAdjoint S := (CFC.sqrt_nonneg Q).isSelfAdjoint
    rw [← Matrix.star_eq_conjTranspose]; exact h.star_eq
  rw [← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hSh, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Complex.star_def, mul_comm, hSh, Complex.mul_conj]

end LC

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- the block embedding `y ↦ y ⊗ e_γ` -/
def iota (γ : B) (y : X → ℂ) : X × B → ℂ := fun p => if p.2 = γ then y p.1 else 0

lemma qf_kron_one (ω : Matrix X X ℂ) (x : X × B → ℂ) :
    star x ⬝ᵥ ((ω ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ x) =
      ∑ β, star (fun i => x (i, β)) ⬝ᵥ (ω *ᵥ (fun i => x (i, β))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Pi.star_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun i _ => ?_))
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Finset.sum_ite_eq]

lemma qf_ptr_iota (Q : Matrix (X × B) (X × B) ℂ) (y : X → ℂ) :
    star y ⬝ᵥ (WildeQIT.partialTraceRight Q *ᵥ y) =
      ∑ γ, star (iota γ y) ⬝ᵥ (Q *ᵥ iota γ y) := by
  rw [ptr_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, iota, Fintype.sum_prod_type,
    Pi.star_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma vec_eq_sum_iota (x : X × B → ℂ) : x = ∑ γ, iota γ (fun i => x (i, γ)) := by
  funext p
  simp [iota, Finset.sum_apply]

end LC

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

lemma normSq_sum_le {ι : Type} [Fintype ι] (a : ι → ℂ) :
    Complex.normSq (∑ i, a i) ≤ (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (a i) := by
  have h1 : ‖∑ i, a i‖ ≤ ∑ i, ‖a i‖ := norm_sum_le _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at h2
  rw [Complex.normSq_eq_norm_sq]
  simp_rw [Complex.normSq_eq_norm_sq]
  calc ‖∑ i, a i‖ ^ 2 ≤ (∑ i, ‖a i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- **Pimsner–Popa inequality** `Q ≤ d (Tr_B Q ⊗ 1)`. -/
lemma pimsner_popa (Q : Matrix (X × B) (X × B) ℂ) (hQ : Q.PosSemidef) :
    ((((Fintype.card B : ℝ)) : ℂ) • (WildeQIT.partialTraceRight Q ⊗ₖ (1 : Matrix B B ℂ)) - Q).PosSemidef := by
  have hωp := ptr_psd Q hQ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, hωp.1.eq, Matrix.conjTranspose_one, hQ.1.eq]
    simp [Complex.conj_ofReal]
  · intro x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, qf_kron_one]
    simp_rw [qf_ptr_iota, qf_sqrt Q hQ]
    -- everything is real; reduce to a real inequality
    set d : ℝ := (Fintype.card B : ℝ) with hd
    set F : B → B → (X × B) → ℝ := fun β γ z =>
      Complex.normSq ((CFC.sqrt Q *ᵥ iota γ (fun i => x (i, β))) z) with hF
    have hx : ∀ z, (CFC.sqrt Q *ᵥ x) z = ∑ γ, (CFC.sqrt Q *ᵥ iota γ (fun i => x (i, γ))) z := by
      intro z
      conv_lhs => rw [vec_eq_sum_iota x]
      rw [Matrix.mulVec_sum, Finset.sum_apply]
    have hineq : ∑ z, Complex.normSq ((CFC.sqrt Q *ᵥ x) z) ≤ d * ∑ β, ∑ γ, ∑ z, F β γ z := by
      calc ∑ z, Complex.normSq ((CFC.sqrt Q *ᵥ x) z)
          ≤ ∑ z, d * ∑ γ, F γ γ z := by
            refine Finset.sum_le_sum (fun z _ => ?_)
            rw [hx z]
            exact normSq_sum_le _
        _ = d * ∑ γ, ∑ z, F γ γ z := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ d * ∑ β, ∑ γ, ∑ z, F β γ z := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum (fun β _ => ?_)
            exact Finset.single_le_sum (f := fun γ => ∑ z, F β γ z)
              (fun γ _ => Finset.sum_nonneg (fun z _ => Complex.normSq_nonneg _)) (Finset.mem_univ β)
    have e : ((d : ℝ) : ℂ) • ∑ β, ∑ γ, ∑ z, ((F β γ z : ℝ) : ℂ) -
        ∑ z, ((Complex.normSq ((CFC.sqrt Q *ᵥ x) z) : ℝ) : ℂ) =
        (((d * ∑ β, ∑ γ, ∑ z, F β γ z - ∑ z, Complex.normSq ((CFC.sqrt Q *ᵥ x) z)) : ℝ) : ℂ) := by
      push_cast
      simp [smul_eq_mul]
    simp only [hF] at e
    rw [e]
    exact_mod_cast (sub_nonneg.mpr hineq)

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- `ω ⊗ 1/d` -/
noncomputable def lift (ω : Matrix X X ℂ) : Matrix (X × B) (X × B) ℂ :=
  ω ⊗ₖ ((((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix B B ℂ))

lemma lift_eq (ω : Matrix X X ℂ) :
    lift (B := B) ω = (((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) • (ω ⊗ₖ (1 : Matrix B B ℂ)) := by
  unfold lift
  rw [Matrix.kronecker_smul]

lemma kron_one_psd (ω : Matrix X X ℂ) (hω : ω.PosSemidef) :
    (ω ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hω.1.eq, Matrix.conjTranspose_one]
  · intro x
    rw [qf_kron_one]
    exact Finset.sum_nonneg (fun β _ => hω.dotProduct_mulVec_nonneg _)

lemma lift_psd (ω : Matrix X X ℂ) (hω : ω.PosSemidef) : (lift (B := B) ω).PosSemidef := by
  rw [lift_eq]
  exact (kron_one_psd ω hω).smul (by positivity)

lemma lift_trace (hB : 0 < Fintype.card B) (ω : Matrix X X ℂ) :
    (lift (B := B) ω).trace = ω.trace := by
  unfold lift
  rw [Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one]
  have : ((Fintype.card B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [smul_eq_mul]
  push_cast
  field_simp

/-- the resolvent of the lift -/
lemma lift_resolvent (hB : 0 < Fintype.card B) (ω : Matrix X X ℂ) (hω : ω.PosSemidef) (r : ℝ)
    (hr : 0 < r) :
    (lift (B := B) ω + ((r / Fintype.card B : ℝ) : ℂ) • (1 : Matrix (X × B) (X × B) ℂ))⁻¹ =
      ((Fintype.card B : ℝ) : ℂ) • ((ω + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ ⊗ₖ (1 : Matrix B B ℂ)) := by
  set d : ℝ := ((Fintype.card B : ℕ) : ℝ) with hd
  have hd0 : (d : ℂ) ≠ 0 := by
    have : (0 : ℝ) < d := by rw [hd]; exact_mod_cast hB
    exact_mod_cast this.ne'
  have hU := shift_isUnit ω hω r hr
  apply Matrix.inv_eq_right_inv
  have e1 : lift (B := B) ω + ((r / d : ℝ) : ℂ) • (1 : Matrix (X × B) (X × B) ℂ) =
      ((d⁻¹ : ℝ) : ℂ) • ((ω + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [lift_eq, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one, smul_add,
      smul_smul]
    congr 2
    push_cast
    ring
  rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mul,
    Matrix.one_kronecker_one]
  push_cast
  field_simp
  simp

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

lemma dFr_ptr (hB : 0 < Fintype.card B) (ω : Matrix X X ℂ) (hω : ω.PosSemidef)
    (N : Matrix (X × B) (X × B) ℂ) (r : ℝ) (hr : 0 < r) :
    dFr ω (WildeQIT.partialTraceRight N) r =
      ((Fintype.card B : ℝ))⁻¹ * dFr (lift (B := B) ω) N (r / Fintype.card B) := by
  set d : ℝ := ((Fintype.card B : ℕ) : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast hB
  unfold dFr
  rw [lift_resolvent hB ω hω r hr]
  set R := (ω + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ with hR
  have h1 : (R * WildeQIT.partialTraceRight N * R).trace = ((R * R) ⊗ₖ (1 : Matrix B B ℂ) * N).trace := by
    rw [Matrix.trace_mul_comm (R * WildeQIT.partialTraceRight N) R, ← Matrix.mul_assoc,
      trace_kron_one_mul]
  have h2 : (((d : ℝ) : ℂ) • (R ⊗ₖ (1 : Matrix B B ℂ)) * N * (((d : ℝ) : ℂ) • (R ⊗ₖ (1 : Matrix B B ℂ)))).trace =
      ((d : ℂ) ^ 2) * ((R * R) ⊗ₖ (1 : Matrix B B ℂ) * N).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [Matrix.trace_neg, Matrix.trace_neg, h1, h2, Complex.neg_re, Complex.neg_re]
  have : ((d : ℂ) ^ 2 * ((R * R) ⊗ₖ (1 : Matrix B B ℂ) * N).trace).re =
      d ^ 2 * (((R * R) ⊗ₖ (1 : Matrix B B ℂ) * N).trace).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [this]
  field_simp

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

lemma lift_sub_psd (hB : 0 < Fintype.card B) (Q : Matrix (X × B) (X × B) ℂ) (hQ : Q.PosSemidef) :
    (lift (B := B) (WildeQIT.partialTraceRight Q) -
      ((((Fintype.card B : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Q).PosSemidef := by
  have hd0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast hB
  have hPP := pimsner_popa Q hQ
  have e : lift (B := B) (WildeQIT.partialTraceRight Q) -
      ((((Fintype.card B : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Q =
      ((((Fintype.card B : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
        ((((Fintype.card B : ℝ)) : ℂ) • (WildeQIT.partialTraceRight Q ⊗ₖ (1 : Matrix B B ℂ)) - Q) := by
    rw [lift_eq, smul_sub, smul_smul]
    congr 2
    push_cast
    field_simp
  rw [e]
  exact hPP.smul (by positivity)

lemma comm_scale (K Q : Matrix (X × B) (X × B) ℂ) (d : ℝ) (hd : d ≠ 0) :
    Complex.I • ((-K) * Q - Q * (-K)) =
      Complex.I • ((((d ^ 2 : ℝ) : ℂ) • (-K)) * ((((d ^ 2)⁻¹ : ℝ) : ℂ) • Q) -
        ((((d ^ 2)⁻¹ : ℝ) : ℂ) • Q) * (((d ^ 2 : ℝ) : ℂ) • (-K))) := by
  have hc : ((d ^ 2 : ℝ) : ℂ) * (((d ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hd), Complex.ofReal_one]
  have hc' : (((d ^ 2)⁻¹ : ℝ) : ℂ) * ((d ^ 2 : ℝ) : ℂ) = 1 := by rw [mul_comm]; exact hc
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hc', one_smul]

open scoped Matrix.Norms.L2Operator in
/-- **Core of Bravyi's reduction**: entropy rate of `Tr_B Q_t` for `Q_t' = −i[K, Q_t]`. -/
lemma core_rate (hB : 0 < Fintype.card B) (Q : ℝ → Matrix (X × B) (X × B) ℂ)
    (K : Matrix (X × B) (X × B) ℂ) (hQ : ∀ t, (Q t).PosSemidef) (hQ1 : ∀ t, (Q t).trace = 1)
    (hd : ∀ t, HasDerivAt (fun t => WildeQIT.partialTraceRight (Q t))
      (WildeQIT.partialTraceRight (Complex.I • ((-K) * Q t - Q t * (-K)))) t) :
    HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (WildeQIT.partialTraceRight (Q t)))
      ((-(Complex.I * (((((Fintype.card B : ℝ) ^ 2 : ℝ) : ℂ) • (-K)) *
        ((((((Fintype.card B : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Q 0) *
          cfc Real.log (lift (B := B) (WildeQIT.partialTraceRight (Q 0))) -
        cfc Real.log (lift (B := B) (WildeQIT.partialTraceRight (Q 0))) *
          ((((((Fintype.card B : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Q 0)))).trace)).re) 0 := by
  set d : ℝ := ((Fintype.card B : ℕ) : ℝ) with hdd
  have hd0 : 0 < d := by rw [hdd]; exact_mod_cast hB
  have hd1 : 1 ≤ d := by rw [hdd]; exact_mod_cast hB
  set H : Matrix (X × B) (X × B) ℂ := ((d ^ 2 : ℝ) : ℂ) • (-K) with hH
  set A : ℝ → Matrix (X × B) (X × B) ℂ := fun t => (((d ^ 2)⁻¹ : ℝ) : ℂ) • Q t with hA
  have hω : ∀ t, (WildeQIT.partialTraceRight (Q t)).PosSemidef := fun t => ptr_psd _ (hQ t)
  have hω1 : ∀ t, (WildeQIT.partialTraceRight (Q t)).trace = 1 := fun t => by
    rw [ptr_trace, hQ1 t]
  have hlift : ∀ t, (lift (B := B) (WildeQIT.partialTraceRight (Q t))).PosSemidef :=
    fun t => lift_psd _ (hω t)
  have hlift1 : ∀ t, (lift (B := B) (WildeQIT.partialTraceRight (Q t))).trace = 1 := fun t => by
    rw [lift_trace hB, hω1 t]
  have hApsd : ∀ t, (A t).PosSemidef := fun t => (hQ t).smul (by positivity)
  have hlA : ∀ t, (lift (B := B) (WildeQIT.partialTraceRight (Q t)) - A t).PosSemidef :=
    fun t => lift_sub_psd hB (Q t) (hQ t)
  have hN : ∀ t, Complex.I • ((-K) * Q t - Q t * (-K)) = Complex.I • (H * A t - A t * H) :=
    fun t => comm_scale K (Q t) d hd0.ne'
  have hM0 : ∀ t, (WildeQIT.partialTraceRight (Complex.I • ((-K) * Q t - Q t * (-K)))).trace = 0 := by
    intro t
    rw [ptr_trace, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (-K), sub_self,
      smul_zero]
  set C0 : ℝ := 4 * (Fintype.card (X × B) : ℝ) ^ 2 * (∑ a, ∑ b, ‖H a b‖) with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  have hbound : ∀ t r, 0 < r →
      ‖dFr (WildeQIT.partialTraceRight (Q t))
        (WildeQIT.partialTraceRight (Complex.I • ((-K) * Q t - Q t * (-K)))) r‖ ≤
        (C0 * Real.sqrt d) * (1 / (Real.sqrt r * (1 + r))) := by
    intro t r hr
    rw [dFr_ptr hB _ (hω t) _ r hr, hN t, norm_mul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hd0]
    have hrd : 0 < r / d := div_pos hr hd0
    have hb := dFr_bound _ (A t) H (hlift t) (hlift1 t) (hApsd t) (hlA t) (r / d) hrd
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
    have key : 1 / (Real.sqrt (r / d) * (1 + r / d)) ≤ d * Real.sqrt d * (1 / (Real.sqrt r * (1 + r))) := by
      rw [Real.sqrt_div' r hd0.le]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      have hsd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
      nlinarith [mul_pos hsr hsd]
    calc d⁻¹ * ‖dFr (lift (B := B) (WildeQIT.partialTraceRight (Q t)))
          (Complex.I • (H * A t - A t * H)) (r / d)‖
        ≤ d⁻¹ * (C0 * (1 / (Real.sqrt (r / d) * (1 + r / d)))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ d⁻¹ * (C0 * (d * Real.sqrt d * (1 / (Real.sqrt r * (1 + r))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left key hC0nn
      _ = (C0 * Real.sqrt d) * (1 / (Real.sqrt r * (1 + r))) := by
          field_simp
  have key := entropy_hasDerivAt_gen (fun t => WildeQIT.partialTraceRight (Q t))
    (fun t => WildeQIT.partialTraceRight (Complex.I • ((-K) * Q t - Q t * (-K))))
    (C0 * Real.sqrt d) hω hd hM0 hbound
  -- identify the derivative
  have hval : (∫ r in Set.Ioi 0, dFr (WildeQIT.partialTraceRight (Q 0))
      (WildeQIT.partialTraceRight (Complex.I • ((-K) * Q 0 - Q 0 * (-K)))) r) =
      ∫ s in Set.Ioi 0, dFr (lift (B := B) (WildeQIT.partialTraceRight (Q 0)))
        (Complex.I • (H * A 0 - A 0 * H)) s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
      rw [dFr_ptr hB _ (hω 0) _ r hr, hN 0])]
    simp only [← hdd]
    rw [integral_const_mul]
    have hc := integral_comp_mul_left_Ioi (fun s => dFr (lift (B := B)
      (WildeQIT.partialTraceRight (Q 0))) (Complex.I • (H * A 0 - A 0 * H)) s) 0
      (inv_pos.mpr hd0)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hc
    have e : ∀ r : ℝ, r / d = d⁻¹ * r := fun r => by rw [div_eq_inv_mul]
    simp_rw [e]
    rw [hc]
    field_simp
  rw [hval, Lambda_eq _ _ H (hlift 0) (hApsd 0) (hlA 0)] at key
  exact key

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- `|tr(K X)| ≤ c ‖X‖₁` when `K² ≤ c²` -/
lemma trace_mul_le' (X K : Matrix Z Z ℂ) (hK : K.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hsq : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) - K * K).PosSemidef) :
    ‖(K * X).trace‖ ≤ c * WildeQIT.traceNorm X := by
  rw [Matrix.trace_mul_comm]
  set A' : Matrix Z Z ℂ := ((c⁻¹ : ℝ) : ℂ) • K with hA'
  have hA'le : A'ᴴ * A' ≤ 1 := by
    rw [Matrix.le_iff]
    have hAh : A'ᴴ = A' := by
      rw [hA', Matrix.conjTranspose_smul, hK.eq]
      simp [Complex.conj_ofReal]
    rw [hAh, hA', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : (1 : Matrix Z Z ℂ) - (((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ)) • (K * K) =
        (((c⁻¹ ^ 2 : ℝ)) : ℂ) • (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) - K * K) := by
      rw [smul_sub, smul_smul]
      congr 1
      · rw [← Complex.ofReal_mul]
        have : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp
        rw [this, Complex.ofReal_one, one_smul]
      · congr 1
        push_cast
        ring
    rw [e]
    exact hsq.smul (by positivity)
  have hd := (BenyOreshkov.AQEC.traceNorm_dual X).2 A' hA'le
  rw [hA', Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos hc] at hd
  rw [inv_mul_le_iff₀ hc] at hd
  exact hd

/-- the bound on the reduced rate -/
lemma rate_bound (Q ω : Matrix Z Z ℂ) (K : Matrix Z Z ℂ) (hK : K.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hsq : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) - K * K).PosSemidef) (D : ℝ) (hD : 0 < D)
    (hQ : (((D ^ 2)⁻¹ : ℝ) : ℂ) • Q |>.PosSemidef)
    (hωQ : (ω - (((D ^ 2)⁻¹ : ℝ) : ℂ) • Q).PosSemidef) (hω1 : ω.trace = 1)
    (hQtr : ((((D ^ 2)⁻¹ : ℝ) : ℂ) • Q).trace.re = (D ^ 2)⁻¹) :
    |(-(Complex.I * ((((D ^ 2 : ℝ) : ℂ) • (-K)) * (((((D ^ 2)⁻¹ : ℝ) : ℂ) • Q) * cfc Real.log ω -
      cfc Real.log ω * ((((D ^ 2)⁻¹ : ℝ) : ℂ) • Q))).trace)).re| ≤
      D ^ 2 * c * Real.binEntropy ((D ^ 2)⁻¹) := by
  set A := (((D ^ 2)⁻¹ : ℝ) : ℂ) • Q with hA
  have h16 := (SharpQMix.eq_16 A ω hQ hωQ hω1 _ hQtr).1
  have hX : A * cfc Real.log ω - cfc Real.log ω * A = SharpQMix.comm A (SharpQMix.matLog ω) := rfl
  rw [hX]
  have hb0 : 0 ≤ WildeQIT.traceNorm (SharpQMix.comm A (SharpQMix.matLog ω)) := by
    have := trace_mul_le' (SharpQMix.comm A (SharpQMix.matLog ω)) K hK c hc hsq
    have h0 := norm_nonneg ((K * SharpQMix.comm A (SharpQMix.matLog ω)).trace)
    nlinarith
  calc |(-(Complex.I * ((((D ^ 2 : ℝ) : ℂ) • (-K)) * SharpQMix.comm A (SharpQMix.matLog ω)).trace)).re|
      ≤ ‖(((((D ^ 2 : ℝ) : ℂ) • (-K)) * SharpQMix.comm A (SharpQMix.matLog ω)).trace)‖ := by
        refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    _ = D ^ 2 * ‖(K * SharpQMix.comm A (SharpQMix.matLog ω)).trace‖ := by
        rw [Matrix.smul_mul, Matrix.trace_smul, norm_smul, Matrix.neg_mul, Matrix.trace_neg,
          norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ D ^ 2 * (c * WildeQIT.traceNorm (SharpQMix.comm A (SharpQMix.matLog ω))) :=
        mul_le_mul_of_nonneg_left (trace_mul_le' _ K hK c hc hsq) (by positivity)
    _ ≤ D ^ 2 * (c * Real.binEntropy ((D ^ 2)⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h16 hc.le
    _ = D ^ 2 * c * Real.binEntropy ((D ^ 2)⁻¹) := by ring

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
  [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]

lemma embedAB_herm (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian) :
    (SharpQMix.embedAB (a := a) (b := b) HAB).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, SharpQMix.embedAB, Matrix.of_apply]
  by_cases h : y.1.1 = x.1.1 ∧ y.2.2 = x.2.2
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
    have := congrFun (congrFun hH (x.1.2, x.2.1)) (y.1.2, y.2.1)
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

/-- the evolved pure state as an `evolve` -/
lemma reducedState_eq (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian)
    (ψ : (a × A) × (B × b) → ℂ) (t : ℝ) :
    SharpQMix.reducedState HAB ψ t = WildeQIT.partialTraceRight
      (SharpQMix.evolve (-(SharpQMix.embedAB (a := a) (b := b) HAB)) t (Matrix.vecMulVec ψ (star ψ))) := by
  unfold SharpQMix.reducedState
  simp only
  congr 1
  set E := SharpQMix.embedAB (a := a) (b := b) HAB with hE
  have hEh := embedAB_herm (a := a) (b := b) HAB hH
  set U := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • E) with hU
  have hUs : Uᴴ = NormedSpace.exp ((Complex.I * (t : ℂ)) • E) := by
    rw [hU, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hEh.eq]
    congr 2
    simp [Complex.conj_ofReal]
  unfold SharpQMix.evolve
  have e1 : (Complex.I * (t : ℂ)) • -E = (-(Complex.I * (t : ℂ))) • E := by
    rw [smul_neg, neg_smul]
  have e2 : (-(Complex.I * (t : ℂ))) • -E = (Complex.I * (t : ℂ)) • E := by
    rw [smul_neg, neg_smul, neg_neg]
  rw [e1, e2, ← hU, ← hUs, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
  [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]

/-- partial trace over `b`, landing in `((a × A) × B)` -/
def trb (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    Matrix ((a × A) × B) ((a × A) × B) ℂ :=
  Matrix.of fun z z' => ∑ j, P (z.1, (z.2, j)) (z'.1, (z'.2, j))

/-- `1_a ⊗ M` on `((a × A) × B)` -/
def Kmap (M : Matrix (A × B) (A × B) ℂ) : Matrix ((a × A) × B) ((a × A) × B) ℂ :=
  Matrix.of fun z z' => if z.1.1 = z'.1.1 then M (z.1.2, z.2) (z'.1.2, z'.2) else 0

lemma ptr_trb (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    WildeQIT.partialTraceRight (trb P) = WildeQIT.partialTraceRight P := by
  ext x x'
  simp [WildeQIT.partialTraceRight, trb, Fintype.sum_prod_type]

lemma trb_psd (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) (hP : P.PosSemidef) :
    (trb P).PosSemidef := by
  have e : trb P = ∑ j, P.submatrix (fun z : (a × A) × B => (z.1, (z.2, j)))
      (fun z : (a × A) × B => (z.1, (z.2, j))) := by
    ext z z'
    simp [trb, Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun j _ => hP.submatrix _)

lemma trb_trace (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    (trb P).trace = P.trace := by
  simp [Matrix.trace, trb, Fintype.sum_prod_type]

lemma trb_sub (P P' : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    trb (P - P') = trb P - trb P' := by
  ext z z'; simp [trb, Finset.sum_sub_distrib]

lemma trb_smul (c : ℂ) (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    trb (c • P) = c • trb P := by
  ext z z'; simp [trb, Finset.mul_sum]

lemma trb_neg (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    trb (-P) = -trb P := by
  ext z z'; simp [trb]

lemma sum_comm4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ j, ∑ x, ∑ y, ∑ w, F j x y w = ∑ x, ∑ y, ∑ w, ∑ j, F j x y w := by
  calc ∑ j, ∑ x, ∑ y, ∑ w, F j x y w = ∑ x, ∑ j, ∑ y, ∑ w, F j x y w := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ j, ∑ w, F j x y w := Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x, ∑ y, ∑ w, ∑ j, F j x y w :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => Finset.sum_comm))

/-- `M ⊗ 1_b` on `((a × A) × (B × b))` -/
def liftb (M : Matrix ((a × A) × B) ((a × A) × B) ℂ) :
    Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ :=
  Matrix.of fun z z' => if z.2.2 = z'.2.2 then M (z.1, z.2.1) (z'.1, z'.2.1) else 0

lemma embedAB_eq_liftb (HAB : Matrix (A × B) (A × B) ℂ) :
    SharpQMix.embedAB (a := a) (b := b) HAB = liftb (Kmap (a := a) HAB) := by
  ext z z'
  simp only [SharpQMix.embedAB, liftb, Kmap, Matrix.of_apply]
  by_cases h1 : z.1.1 = z'.1.1 <;> by_cases h2 : z.2.2 = z'.2.2 <;> simp [h1, h2]

lemma trb_liftb_mul (M : Matrix ((a × A) × B) ((a × A) × B) ℂ)
    (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    trb (liftb M * P) = M * trb P := by
  ext z z'
  simp only [trb, liftb, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact sum_comm4 (fun j x y w => M z ((x, y), w) * P ((x, y), w, j) (z'.1, z'.2, j))

lemma trb_mul_liftb (M : Matrix ((a × A) × B) ((a × A) × B) ℂ)
    (P : Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ) :
    trb (P * liftb M) = trb P * M := by
  ext z z'
  simp only [trb, liftb, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  exact sum_comm4 (fun j x y w => P (z.1, z.2, j) ((x, y), w, j) * M ((x, y), w) z')

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
  [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]

lemma Kmap_eq (M : Matrix (A × B) (A × B) ℂ) :
    Kmap (a := a) M = (M ⊗ₖ (1 : Matrix a a ℂ)).submatrix (fun z => ((z.1.2, z.2), z.1.1))
      (fun z => ((z.1.2, z.2), z.1.1)) := by
  ext z z'
  simp [Kmap, Matrix.one_apply, mul_ite, eq_comm]

lemma Kmap_psd (M : Matrix (A × B) (A × B) ℂ) (hM : M.PosSemidef) : (Kmap (a := a) M).PosSemidef := by
  rw [Kmap_eq]
  exact (kron_one_psd M hM).submatrix _

lemma Kmap_herm (M : Matrix (A × B) (A × B) ℂ) (hM : M.IsHermitian) : (Kmap (a := a) M).IsHermitian := by
  rw [Kmap_eq]
  refine Matrix.IsHermitian.submatrix ?_ _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.eq, Matrix.conjTranspose_one]

lemma Kmap_mul (M N : Matrix (A × B) (A × B) ℂ) :
    Kmap (a := a) M * Kmap (a := a) N = Kmap (a := a) (M * N) := by
  ext z z'
  simp only [Kmap, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  by_cases h : z.1.1 = z'.1.1
  · simp only [h, if_true]
    rw [Finset.sum_eq_single z'.1.1]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · simp only [h, if_false]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases h1 : z.1.1 = i
    · subst h1; simp [h]
    · simp [h1]

lemma Kmap_sub (M N : Matrix (A × B) (A × B) ℂ) :
    Kmap (a := a) (M - N) = Kmap (a := a) M - Kmap (a := a) N := by
  ext z z'; simp only [Kmap, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma Kmap_smul (c : ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    Kmap (a := a) (c • M) = c • Kmap (a := a) M := by
  ext z z'; simp only [Kmap, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

lemma Kmap_one : Kmap (a := a) (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
  ext z z'
  simp only [Kmap, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : z.1.1 = z'.1.1 <;> by_cases h2 : (z.1.2, z.2) = (z'.1.2, z'.2) <;>
    by_cases h3 : z = z' <;> simp_all [Prod.ext_iff]

lemma liftb_neg (M : Matrix ((a × A) × B) ((a × A) × B) ℂ) :
    liftb (b := b) (-M) = -liftb (b := b) M := by
  ext z z'; simp only [liftb, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp

/-- partial trace as an `ℝ`-linear map -/
noncomputable def ptrL {X Y : Type} [Fintype Y] : Matrix (X × Y) (X × Y) ℂ →ₗ[ℝ] Matrix X X ℂ where
  toFun := WildeQIT.partialTraceRight
  map_add' P P' := by ext i j; simp [WildeQIT.partialTraceRight, Finset.sum_add_distrib]
  map_smul' c P := by ext i j; simp [WildeQIT.partialTraceRight, Finset.mul_sum]

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_ptr {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : ℝ → Matrix (X × Y) (X × Y) ℂ) (f' : Matrix (X × Y) (X × Y) ℂ) (t : ℝ)
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => WildeQIT.partialTraceRight (f u)) (WildeQIT.partialTraceRight f') t := by
  have := (LinearMap.toContinuousLinearMap (ptrL (X := X) (Y := Y))).hasFDerivAt.comp_hasDerivAt t h
  exact this

end LC


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open MeasureTheory Filter Topology

namespace LC

variable {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
  [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]

open scoped Matrix.Norms.L2Operator in
/-- **Entangling rate, `B`-side bound** (Bravyi's reduction with `d = |B|`). -/
lemma rate_Bside (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian)
    (ψ : (a × A) × (B × b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hB : 0 < Fintype.card B) :
    ∃ Γ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState HAB ψ t)) Γ 0 ∧
      |Γ| ≤ (Fintype.card B : ℝ) ^ 2 * SharpQMix.opNorm HAB *
        Real.binEntropy (((Fintype.card B : ℝ) ^ 2)⁻¹) := by
  set E := SharpQMix.embedAB (a := a) (b := b) HAB with hE
  have hEh : E.IsHermitian := embedAB_herm HAB hH
  set P0 := Matrix.vecMulVec ψ (star ψ) with hP0
  have hP0psd : P0.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  set Pt : ℝ → Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ :=
    fun t => SharpQMix.evolve (-E) t P0 with hPt
  set Q : ℝ → Matrix ((a × A) × B) ((a × A) × B) ℂ := fun t => trb (Pt t) with hQdef
  set K := Kmap (a := a) HAB with hK
  have hQ : ∀ t, (Q t).PosSemidef := fun t => trb_psd _ (evolve_psd (-E) hEh.neg t P0 hP0psd)
  have hQ1 : ∀ t, (Q t).trace = 1 := by
    intro t
    simp only [hQdef, hPt]
    rw [trb_trace, evolve_trace, hP0, Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  have hd : ∀ t, HasDerivAt (fun t => WildeQIT.partialTraceRight (Q t))
      (WildeQIT.partialTraceRight (Complex.I • ((-K) * Q t - Q t * (-K)))) t := by
    intro t
    have h1 := hasDerivAt_ptr Pt _ t (hasDerivAt_evolve (-E) t P0)
    have hfun : (fun t => WildeQIT.partialTraceRight (Q t)) =
        fun t => WildeQIT.partialTraceRight (Pt t) := by
      funext u; simp only [hQdef]; exact ptr_trb _
    rw [hfun]
    refine h1.congr_deriv ?_
    rw [← ptr_trb (Complex.I • (-E * Pt t - Pt t * -E))]
    congr 1
    rw [trb_smul, trb_sub, hE, embedAB_eq_liftb, ← liftb_neg, trb_liftb_mul, trb_mul_liftb]
  have key := core_rate hB Q K hQ hQ1 hd
  have hred : ∀ t, WildeQIT.partialTraceRight (Q t) = SharpQMix.reducedState HAB ψ t := by
    intro t
    simp only [hQdef]
    rw [ptr_trb, reducedState_eq HAB hH]
  simp only [hred] at key
  refine ⟨_, key, ?_⟩
  -- the bound
  set d : ℝ := ((Fintype.card B : ℕ) : ℝ) with hdd
  have hd0 : 0 < d := by rw [hdd]; exact_mod_cast hB
  have hon : SharpQMix.opNorm HAB = ‖HAB‖ := rfl
  rw [hon]
  by_cases h0 : ‖HAB‖ = 0
  · have hz : HAB = 0 := norm_eq_zero.mp h0
    have hK0 : K = 0 := by
      rw [hK, hz]; ext z z'; simp [Kmap]
    rw [hK0, h0]
    simp
  have hc : 0 < ‖HAB‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hsq : (((‖HAB‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ((a × A) × B) ((a × A) × B) ℂ) - K * K).PosSemidef := by
    rw [hK, Kmap_mul, ← Kmap_one (a := a) (A := A) (B := B), ← Kmap_smul, ← Kmap_sub]
    exact Kmap_psd _ (sq_le_norm_sq HAB hH)
  have hApsd : ((((d ^ 2)⁻¹ : ℝ) : ℂ) • Q 0).PosSemidef := (hQ 0).smul (by positivity)
  have hlA := lift_sub_psd hB (Q 0) (hQ 0)
  have hl1 : (lift (B := B) (WildeQIT.partialTraceRight (Q 0))).trace = 1 := by
    rw [lift_trace hB, ptr_trace, hQ1 0]
  have hAtr : ((((d ^ 2)⁻¹ : ℝ) : ℂ) • Q 0).trace.re = (d ^ 2)⁻¹ := by
    rw [Matrix.trace_smul, hQ1 0, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hb := rate_bound (Q 0) (lift (B := B) (WildeQIT.partialTraceRight (Q 0))) K
    (Kmap_herm HAB hH) ‖HAB‖ hc hsq d hd0 hApsd hlA hl1 hAtr
  rw [hred] at hb
  exact hb

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

lemma trace_reindex' {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix m m ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma Fr_reindex {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (M : Matrix m m ℂ) (r : ℝ) : Fr (Matrix.reindex e e M) r = Fr M r := by
  unfold Fr
  have h1 : Matrix.reindex e e M + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      Matrix.reindex e e (M + ((r : ℝ) : ℂ) • (1 : Matrix m m ℂ)) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  rw [h1, Matrix.inv_reindex, trace_reindex', trace_reindex', Fintype.card_congr e]

lemma vnEntropy_reindex {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℂ) (hM : M.PosSemidef) :
    FuchsThesis.Holevo.vnEntropy (Matrix.reindex e e M) = FuchsThesis.Holevo.vnEntropy M := by
  have hR : (Matrix.reindex e e M).PosSemidef := by
    rw [Matrix.reindex_apply]; exact hM.submatrix _
  rw [vnEntropy_eq _ hR, vnEntropy_eq _ hM]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => Fr_reindex e M r)

lemma Fr_alt {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosSemidef) (r : ℝ)
    (hr : 0 < r) :
    Fr M r = M.trace.re / (1 + r) - (M * (M + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace.re := by
  unfold Fr
  have hU := shift_isUnit M hM r hr
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  have h2 := congrArg (fun X => (Matrix.trace X).re) h
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h2
  simp only [Complex.natCast_re] at h2
  linarith

lemma trace_push {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Ψ : Matrix X Y ℂ) (r : ℝ) (hr : 0 < r) :
    ((Ψ * Ψᴴ) * (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹).trace =
      ((Ψᴴ * Ψ) * (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))⁻¹).trace := by
  have hU1 := shift_isUnit (Ψ * Ψᴴ) (Matrix.posSemidef_self_mul_conjTranspose Ψ) r hr
  have hU2 := shift_isUnit (Ψᴴ * Ψ) (Matrix.posSemidef_conjTranspose_mul_self Ψ) r hr
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).mp hU1
  have hd2 := (Matrix.isUnit_iff_isUnit_det _).mp hU2
  have hcomm : Ψ * (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ)) =
      (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ)) * Ψ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have hpush : (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ * Ψ =
      Ψ * (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))⁻¹ := by
    calc (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ * Ψ
        = (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ * Ψ *
            ((Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ)) *
              (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hd2, Matrix.mul_one]
      _ = (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ *
            (Ψ * (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))) *
              (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ))⁻¹ *
            ((Ψ * Ψᴴ + ((r : ℝ) : ℂ) • (1 : Matrix X X ℂ)) * Ψ) *
              (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))⁻¹ := by rw [hcomm]
      _ = Ψ * (Ψᴴ * Ψ + ((r : ℝ) : ℂ) • (1 : Matrix Y Y ℂ))⁻¹ := by
          rw [← Matrix.mul_assoc _ _ Ψ, Matrix.nonsing_inv_mul _ hd1, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Ψ, Matrix.mul_assoc, hpush, ← Matrix.mul_assoc]

lemma trace_transpose_res {n : Type} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ) (r : ℝ) :
    (Nᵀ * (Nᵀ + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace =
      (N * (N + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹).trace := by
  have h : Nᵀ + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) = (N + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  rw [h, ← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- **Purity**: complementary reduced states of a pure state have equal entropy. -/
lemma vnEntropy_pure {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (v : X × Y → ℂ) :
    FuchsThesis.Holevo.vnEntropy (WildeQIT.partialTraceRight (Matrix.vecMulVec v (star v))) =
      FuchsThesis.Holevo.vnEntropy (WildeQIT.partialTraceLeft (Matrix.vecMulVec v (star v))) := by
  set Ψ : Matrix X Y ℂ := Matrix.of fun x y => v (x, y) with hΨ
  have h1 : WildeQIT.partialTraceRight (Matrix.vecMulVec v (star v)) = Ψ * Ψᴴ := by
    ext x x'
    simp [WildeQIT.partialTraceRight, Matrix.mul_apply, Matrix.vecMulVec_apply, hΨ]
  have h2 : WildeQIT.partialTraceLeft (Matrix.vecMulVec v (star v)) = (Ψᴴ * Ψ)ᵀ := by
    ext y y'
    simp [WildeQIT.partialTraceLeft, Matrix.mul_apply, Matrix.vecMulVec_apply, hΨ, mul_comm]
  rw [h1, h2]
  have hp1 : (Ψ * Ψᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Ψ
  have hp2 : (Ψᴴ * Ψ)ᵀ.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self Ψ).transpose
  rw [vnEntropy_eq _ hp1, vnEntropy_eq _ hp2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : (0 : ℝ) < r := hr
  rw [Fr_alt _ hp1 r hr0, Fr_alt _ hp2 r hr0, trace_transpose_res, Matrix.trace_transpose,
    trace_push Ψ r hr0, Matrix.trace_mul_comm Ψ]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

open scoped Matrix.Norms.L2Operator in
lemma exp_reindex' {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (M : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e M) = Matrix.reindex e e (NormedSpace.exp M) := by
  let _ : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix m m ℂ)
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hc : Continuous (Matrix.reindexAlgEquiv ℂ ℂ e) := by
    show Continuous (fun X : Matrix m m ℂ => Matrix.reindex e e X)
    exact continuous_id.matrix_reindex e e
  have h := NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e) hc M
  exact h.symm

variable {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
  [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]

/-- the swap of the two cuts -/
def swapE : (a × A) × (B × b) ≃ (b × B) × (A × a) where
  toFun z := ((z.2.2, z.2.1), (z.1.2, z.1.1))
  invFun z := ((z.2.2, z.2.1), (z.1.2, z.1.1))
  left_inv z := rfl
  right_inv z := rfl

lemma embedAB_swap (HAB : Matrix (A × B) (A × B) ℂ) :
    SharpQMix.embedAB (a := b) (b := a) (HAB.submatrix Prod.swap Prod.swap) =
      Matrix.reindex swapE swapE (SharpQMix.embedAB (a := a) (b := b) HAB) := by
  ext z z'
  simp only [SharpQMix.embedAB, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, swapE,
    Equiv.coe_fn_symm_mk, Prod.swap]
  by_cases h1 : z.1.1 = z'.1.1 <;> by_cases h2 : z.2.2 = z'.2.2 <;> simp [h1, h2, and_comm]

lemma reducedState_swap (HAB : Matrix (A × B) (A × B) ℂ) (ψ : (a × A) × (B × b) → ℂ) (t : ℝ) :
    FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState (a := b) (b := a)
        (HAB.submatrix Prod.swap Prod.swap) (fun z => ψ ((z.2.2, z.2.1), (z.1.2, z.1.1))) t) =
      FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState HAB ψ t) := by
  set E := SharpQMix.embedAB (a := a) (b := b) HAB with hE
  set ψt := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • E) *ᵥ ψ with hψt
  have hψs : NormedSpace.exp ((-(Complex.I * (t : ℂ))) •
      SharpQMix.embedAB (a := b) (b := a) (HAB.submatrix Prod.swap Prod.swap)) *ᵥ
        (fun z => ψ ((z.2.2, z.2.1), (z.1.2, z.1.1))) = ψt ∘ (swapE (a := a) (A := A) (B := B) (b := b)).symm := by
    have hs : (-(Complex.I * (t : ℂ))) • Matrix.reindex (swapE (a := a) (A := A) (B := B) (b := b))
        swapE E = Matrix.reindex swapE swapE ((-(Complex.I * (t : ℂ))) • E) := by
      ext z z'; simp [Matrix.reindex_apply]
    rw [embedAB_swap, ← hE, hs, exp_reindex', Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    rfl
  unfold SharpQMix.reducedState
  simp only
  rw [hψs]
  set P := Matrix.vecMulVec ψt (star ψt) with hP
  have hP' : Matrix.vecMulVec (ψt ∘ (swapE (a := a) (A := A) (B := B) (b := b)).symm)
      (star (ψt ∘ (swapE (a := a) (A := A) (B := B) (b := b)).symm)) =
      Matrix.reindex swapE swapE P := by
    ext z z'
    simp [hP, Matrix.vecMulVec_apply, Matrix.reindex_apply]
  rw [hP']
  have hR : WildeQIT.partialTraceRight (Matrix.reindex (swapE (a := a) (A := A) (B := B) (b := b))
      swapE P) = Matrix.reindex (Equiv.prodComm B b) (Equiv.prodComm B b)
        (WildeQIT.partialTraceLeft P) := by
    ext z z'
    simp only [WildeQIT.partialTraceRight, WildeQIT.partialTraceLeft, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, swapE, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hR]
  have hPpsd : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψt
  have hLpsd : (WildeQIT.partialTraceLeft P).PosSemidef := by
    have : WildeQIT.partialTraceLeft P = ∑ x, P.submatrix (fun y => (x, y)) (fun y => (x, y)) := by
      ext y y'; simp [WildeQIT.partialTraceLeft, Matrix.sum_apply]
    rw [this]
    exact Matrix.posSemidef_sum _ (fun x _ => hPpsd.submatrix _)
  rw [vnEntropy_reindex _ _ hLpsd, hP, ← vnEntropy_pure]

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

open scoped Matrix.Norms.L2Operator in
lemma opNorm_swap_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian) :
    SharpQMix.opNorm (HAB.submatrix Prod.swap Prod.swap) ≤ SharpQMix.opNorm HAB := by
  show ‖HAB.submatrix Prod.swap Prod.swap‖ ≤ ‖HAB‖
  set S := HAB.submatrix Prod.swap Prod.swap with hS
  have hSh : S.IsHermitian := hH.submatrix _
  have hSS : S * S = (HAB * HAB).submatrix Prod.swap Prod.swap := by
    rw [hS, ← Matrix.submatrix_mul_equiv HAB HAB _ (Equiv.prodComm A B).symm _]
    rfl
  have hnn : 0 ≤ S * S := by
    have := Matrix.posSemidef_conjTranspose_mul_self S
    rw [hSh.eq] at this
    exact this.nonneg
  have hle : S * S ≤ algebraMap ℝ (Matrix (B × A) (B × A) ℂ) (‖HAB‖ ^ 2) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, hSS]
    have h := (sq_le_norm_sq HAB hH).submatrix (Prod.swap : B × A → A × B)
    have e : (((‖HAB‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - HAB * HAB).submatrix
        Prod.swap Prod.swap = (‖HAB‖ ^ 2) • (1 : Matrix (B × A) (B × A) ℂ) -
          (HAB * HAB).submatrix Prod.swap Prod.swap := by
      ext z z'
      simp [Matrix.one_apply, Prod.swap, Prod.ext_iff, and_comm]
    rw [e] at h
    exact h
  have h1 := (CStarAlgebra.norm_le_iff_le_algebraMap (S * S) (by positivity) hnn).mpr hle
  have h2 : ‖S * S‖ = ‖S‖ ^ 2 := by
    have := CStarRing.norm_star_mul_self (x := S)
    rw [Matrix.star_eq_conjTranspose, hSh.eq] at this
    rw [this, pow_two]
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1

lemma negMulLog_one_sub_le' (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.negMulLog (1 - x) ≤ x := by
  rcases h1.lt_or_eq with h | h
  · have hpos : 0 < 1 - x := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    unfold Real.negMulLog
    have : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hl hpos.le]
  · subst h; simp

/-- `d² h₂(1/d²) ≤ 2 log d + 1` -/
lemma scalar_entangle (d : ℝ) (hd : 1 ≤ d) :
    d ^ 2 * Real.binEntropy (1 / d ^ 2) ≤ 2 * Real.log d + 1 := by
  have hd0 : 0 < d := by linarith
  have hx0 : 0 ≤ 1 / d ^ 2 := by positivity
  have hx1 : 1 / d ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, mul_add]
  have h1 : d ^ 2 * Real.negMulLog (1 / d ^ 2) = 2 * Real.log d := by
    unfold Real.negMulLog
    rw [one_div, Real.log_inv, Real.log_pow]
    field_simp
    push_cast
    ring
  have h2 : d ^ 2 * Real.negMulLog (1 - 1 / d ^ 2) ≤ d ^ 2 * (1 / d ^ 2) :=
    mul_le_mul_of_nonneg_left (negMulLog_one_sub_le' _ hx0 hx1) (by positivity)
  have h3 : d ^ 2 * (1 / d ^ 2) = 1 := by field_simp
  linarith

end LC


open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter Topology

namespace LC

/-- **Theorem 2 (iii)**, core statement. -/
lemma theorem_2_iii_core {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
    [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]
    (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian)
    (ψ : (a × A) × (B × b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ Γ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState HAB ψ t)) Γ 0 ∧
      |Γ| ≤ ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2 *
          Real.binEntropy (1 / ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2) *
            SharpQMix.opNorm HAB ∧
      ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2 *
          Real.binEntropy (1 / ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2) *
            SharpQMix.opNorm HAB ≤
        (2 * Real.log ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) + 1) *
          SharpQMix.opNorm HAB := by
  -- nonemptiness from the normalization
  have hne : Nonempty ((a × A) × (B × b)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct]
    rw [this] at hψ
    exact zero_ne_one hψ
  obtain ⟨⟨⟨i, α⟩, ⟨β, j⟩⟩⟩ := hne
  have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨α⟩
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨β⟩
  have hon : 0 ≤ SharpQMix.opNorm HAB := norm_nonneg _
  set m := min (Fintype.card A) (Fintype.card B) with hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := le_min hA hB
    exact_mod_cast this
  have hscal : (m : ℝ) ^ 2 * Real.binEntropy (1 / (m : ℝ) ^ 2) * SharpQMix.opNorm HAB ≤
      (2 * Real.log (m : ℝ) + 1) * SharpQMix.opNorm HAB :=
    mul_le_mul_of_nonneg_right (scalar_entangle (m : ℝ) hm1) hon
  have hbin : 0 ≤ Real.binEntropy (1 / (m : ℝ) ^ 2) := by
    apply Real.binEntropy_nonneg (by positivity)
    rw [div_le_one (by positivity)]; nlinarith
  rcases le_total (Fintype.card B) (Fintype.card A) with hBA | hAB
  · -- `d = |B|`
    have hmB : m = Fintype.card B := min_eq_right hBA
    obtain ⟨Γ, hΓ, hb⟩ := rate_Bside HAB hH ψ hψ hB
    refine ⟨Γ, hΓ, ?_, hscal⟩
    rw [hmB, one_div]
    exact hb.trans (le_of_eq (by ring))
  · -- `d = |A|`: swap the cut
    have hmA : m = Fintype.card A := min_eq_left hAB
    set HABs := HAB.submatrix (Prod.swap : B × A → A × B) Prod.swap with hHs
    set ψs : (b × B) × (A × a) → ℂ := fun z => ψ ((z.2.2, z.2.1), (z.1.2, z.1.1)) with hψsdef
    have hHsh : HABs.IsHermitian := hH.submatrix _
    have hψs : star ψs ⬝ᵥ ψs = 1 := by
      rw [← hψ]
      simp only [dotProduct, Pi.star_apply, hψsdef]
      exact Equiv.sum_comp (swapE (a := a) (A := A) (B := B) (b := b)).symm
        (fun w => star (ψ w) * ψ w)
    obtain ⟨Γ, hΓ, hb⟩ := rate_Bside (a := b) (b := a) HABs hHsh ψs hψs hA
    have hfun : (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState (a := b) (b := a)
        HABs ψs t)) = fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState HAB ψ t) := by
      funext t
      exact reducedState_swap HAB ψ t
    rw [hfun] at hΓ
    refine ⟨Γ, hΓ, ?_, hscal⟩
    have hns := opNorm_swap_le HAB hH
    rw [hmA, one_div]
    rw [one_div] at hbin
    rw [hmA] at hbin
    have : (Fintype.card A : ℝ) ^ 2 * SharpQMix.opNorm HABs *
        Real.binEntropy (((Fintype.card A : ℝ) ^ 2)⁻¹) ≤
        (Fintype.card A : ℝ) ^ 2 * SharpQMix.opNorm HAB *
          Real.binEntropy (((Fintype.card A : ℝ) ^ 2)⁻¹) := by
      apply mul_le_mul_of_nonneg_right _ hbin
      exact mul_le_mul_of_nonneg_left hns (by positivity)
    exact (hb.trans this).trans (le_of_eq (by ring))

end LC


open Matrix
open scoped ComplexOrder

/-- **Theorem 2 (iii)** of arXiv:2609.39814: the entangling rate exists and
`|Γ| ≤ d² h₂(1/d²) ‖H‖ ≤ (2 log d + 1)‖H‖` (Bravyi's reduction, `LC.theorem_2_iii_core`). -/
theorem solution {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
    [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]
    (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian)
    (ψ : (a × A) × (B × b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ Γ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (SharpQMix.reducedState HAB ψ t)) Γ 0 ∧
      |Γ| ≤ ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2 *
          Real.binEntropy (1 / ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2) *
            SharpQMix.opNorm HAB ∧
      ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2 *
          Real.binEntropy (1 / ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2) *
            SharpQMix.opNorm HAB ≤
        (2 * Real.log ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) + 1) *
          SharpQMix.opNorm HAB :=
  LC.theorem_2_iii_core HAB hH ψ hψ
