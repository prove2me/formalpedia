-- Prove2me | solution 1 for HuoTam2026.scalar_example
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T17:29:48.874612+00:00
-- url     : https://prove2.me/submissions/4e5b56d7-6771-4fcc-b82e-1b56556afb2f

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

section algebra

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

lemma sum_w_complex (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    ∑ i, (w i : ℂ) = 1 := by
  exact_mod_cast h.sum_one

omit [Fintype n] [DecidableEq n] in
lemma wMean_conjTranspose (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) :
    (wMean w Z)ᴴ = ∑ i, (w i : ℂ) • (Z i)ᴴ := by
  simp [wMean, conjTranspose_sum, conjTranspose_smul]

/-- `I - S = Σ_i w_i (I - Z_iᴴ Z_i)`. -/
theorem one_sub_wSecond (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    1 - wSecond w Z = ∑ i, (w i : ℂ) • (1 - (Z i)ᴴ * Z i) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_w_complex w Z h, one_smul,
    wSecond]

/-- Weighted second-moment expansion about an arbitrary centre `A`. -/
lemma sum_sq_about (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z)
    (A : Matrix n n ℂ) :
    ∑ i, (w i : ℂ) • ((Z i - A)ᴴ * (Z i - A)) =
      variance w Z + (wMean w Z - A)ᴴ * (wMean w Z - A) := by
  have hs := sum_w_complex w Z h
  have expand : ∀ i, (w i : ℂ) • ((Z i - A)ᴴ * (Z i - A)) =
      (w i : ℂ) • ((Z i)ᴴ * Z i) - ((w i : ℂ) • (Z i)ᴴ) * A - Aᴴ * ((w i : ℂ) • Z i)
        + (w i : ℂ) • (Aᴴ * A) := by
    intro i
    simp only [conjTranspose_sub, sub_mul, mul_sub, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    abel
  rw [Finset.sum_congr rfl (fun i _ => expand i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_smul, hs, one_smul, ← wMean_conjTranspose]
  simp only [variance, wSecond, wMean, conjTranspose_sub, sub_mul, mul_sub]
  abel

/-- Matrix variance identity `V = Σ_i w_i (Z_i - W)ᴴ (Z_i - W)` (equation (2.2)). -/
theorem variance_identity (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    variance w Z = ∑ i, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
  rw [sum_sq_about w Z h]
  simp

/-- `Σ_i w_i ‖Z_i - A‖_F² = tr V + ‖W - A‖_F²` (proof of Theorem 4.1). -/
theorem frobenius_decomposition (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ)
    (h : WeightedFamily w Z) (A : Matrix n n ℂ) :
    ∑ i, w i * frobSq (Z i - A) = (trace (variance w Z)).re + frobSq (wMean w Z - A) := by
  have key := congrArg (fun M => (trace M).re) (sum_sq_about w Z h A)
  simp only [trace_sum, trace_smul, trace_add, Complex.re_sum, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul] at key
  simpa [frobSq] using key

/-- `V ⪰ 0`, `I - S ≻ 0` and `W` is a strict contraction (proof of Theorem 2.1). -/
theorem mean_contraction (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (variance w Z).PosSemidef ∧ (1 - wSecond w Z).PosDef ∧
      IsStrictContraction (wMean w Z) := by
  have hV : (variance w Z).PosSemidef := by
    rw [variance_identity w Z h]
    refine posSemidef_sum _ (fun i _ => ?_)
    exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (h.pos i).le)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have := h.sum_one
    rw [hc, Finset.sum_empty] at this
    exact zero_ne_one this
  have hS : (1 - wSecond w Z).PosDef := by
    rw [one_sub_wSecond w Z h]
    refine posDef_sum hne (fun i _ => ?_)
    exact (h.contr i).smul (Complex.zero_lt_real.mpr (h.pos i))
  refine ⟨hV, hS, ?_⟩
  have : 1 - (wMean w Z)ᴴ * wMean w Z = (1 - wSecond w Z) + variance w Z := by
    simp [variance]
  unfold IsStrictContraction
  rw [this]
  exact hS.add_posSemidef hV

end algebra

section lemma34

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_mul_self_eq_sum_sq {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    trace (H * H) = ∑ k, ((hH.eigenvalues k : ℂ)) ^ 2 := by
  conv_lhs => rw [hH.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

lemma traceAbsPow_two (X : Matrix n n ℂ) : traceAbsPow X 2 = (trace (Xᴴ * X)).re := by
  rw [(isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues]
  simp only [traceAbsPow, singVal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg X k)

lemma traceAbsPow_four (X : Matrix n n ℂ) :
    traceAbsPow X 4 = (trace ((Xᴴ * X) * (Xᴴ * X))).re := by
  rw [trace_mul_self_eq_sum_sq (isHermitian_conjTranspose_mul_self X)]
  simp only [traceAbsPow, singVal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h0 := eigenvalues_conjTranspose_mul_self_nonneg X k
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h0]
  norm_cast

omit [DecidableEq n] in
/-- Algebraic form of `d₂`: `Re tr (YᴴY) - Re tr Y² = 2 ‖Im Y‖_F²`. -/
lemma d2_alg (Y : Matrix n n ℂ) :
    (trace (Yᴴ * Y)).re - (trace (Y * Y)).re = 2 * frobSq (imPart Y) := by
  have h1 : trace (Y * Yᴴ) = trace (Yᴴ * Y) := trace_mul_comm _ _
  have h2 : trace (Yᴴ * Yᴴ) = star (trace (Y * Y)) := by
    rw [← trace_conjTranspose, conjTranspose_mul]
  simp only [frobSq, imPart, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, sub_mul, mul_sub, trace_sub, h1, h2,
    smul_eq_mul]
  simp only [Complex.mul_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  norm_num
  ring

/-- Lemma 3.4, first identity: `d₂(X) = 2 ‖Im X‖_F²`. -/
theorem d2_identity (X : Matrix n n ℂ) : dEll 2 X = 2 * frobSq (imPart X) := by
  rw [dEll, traceAbsPow_two, sq]
  exact d2_alg X

/-- Lemma 3.4, second identity: `d₄(X) = ½‖XᴴX - XXᴴ‖_F² + 2‖Im(X²)‖_F²`. -/
theorem d4_identity (X : Matrix n n ℂ) :
    dEll 4 X = 1 / 2 * frobSq (Xᴴ * X - X * Xᴴ) + 2 * frobSq (imPart (X ^ 2)) := by
  rw [← d2_alg (X ^ 2), dEll, traceAbsPow_four]
  have hp : X ^ 4 = X ^ 2 * X ^ 2 := by rw [← pow_add]
  have hx2 : (X ^ 2)ᴴ * X ^ 2 = Xᴴ * Xᴴ * X * X := by
    rw [sq, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  -- cyclic trace identities
  have c1 : trace (X * Xᴴ * (X * Xᴴ)) = trace (Xᴴ * X * (Xᴴ * X)) := by
    rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c2 : trace (Xᴴ * X * (X * Xᴴ)) = trace (Xᴴ * Xᴴ * X * X) := by
    rw [← Matrix.mul_assoc, trace_mul_cycle]; simp only [Matrix.mul_assoc]
  have c3 : trace (X * Xᴴ * (Xᴴ * X)) = trace (Xᴴ * Xᴴ * X * X) := by
    rw [← c2, trace_mul_comm]
  have hC : (Xᴴ * X - X * Xᴴ)ᴴ = Xᴴ * X - X * Xᴴ := by
    simp [conjTranspose_sub, conjTranspose_mul]
  simp only [frobSq, hC, sub_mul, mul_sub, trace_sub, c1, c2, c3, hp, hx2, Complex.sub_re]
  ring

end lemma34

section scalar

lemma fin1_ext {A B : Matrix (Fin 1) (Fin 1) ℂ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h

lemma eig_fin_one {A : Matrix (Fin 1) (Fin 1) ℂ} (hA : A.IsHermitian) (k : Fin 1) :
    hA.eigenvalues k = (A 0 0).re := by
  have h := hA.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_one, trace_fin_one] at h
  rw [Subsingleton.elim k 0, h]; simp

lemma singVal_fin_one (X : Matrix (Fin 1) (Fin 1) ℂ) (k : Fin 1) :
    singVal X k = ‖X 0 0‖ := by
  rw [singVal, eig_fin_one]
  simp only [mul_apply, Fin.sum_univ_one, conjTranspose_apply]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.norm_def]

lemma strictContraction_fin_one (X : Matrix (Fin 1) (Fin 1) ℂ) (hX : ‖X 0 0‖ < 1) :
    IsStrictContraction X := by
  have heq : 1 - Xᴴ * X = diagonal (fun _ => ((1 - Complex.normSq (X 0 0) : ℝ) : ℂ)) := by
    apply fin1_ext
    simp only [Matrix.sub_apply, one_apply_eq, mul_apply, Fin.sum_univ_one, conjTranspose_apply,
      diagonal_apply_eq, Complex.star_def]
    rw [← Complex.normSq_eq_conj_mul_self]
    push_cast; ring
  unfold IsStrictContraction
  rw [heq, posDef_diagonal_iff]
  intro _
  rw [Complex.zero_lt_real, sub_pos, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (X 0 0)]

lemma Phi_fin_one (X : Matrix (Fin 1) (Fin 1) ℂ) : Phi X = harnackF ‖X 0 0‖ := by
  simp [Phi, singVal_fin_one]

lemma traceAbsPow_fin_one (X : Matrix (Fin 1) (Fin 1) ℂ) (l : ℕ) :
    traceAbsPow X l = ‖X 0 0‖ ^ l := by
  simp [traceAbsPow, singVal_fin_one]

lemma inv_fin_one (a : ℂ) (ha : a ≠ 0) : (!![a] : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = !![a⁻¹] := by
  apply Matrix.inv_eq_right_inv
  apply fin1_ext
  simp [ha]

end scalar

section examples

lemma harnackF_half : harnackF (1 / 2) = Real.log 3 := by
  rw [harnackF]; norm_num

lemma harnackF_zero : harnackF 0 = 0 := by simp [harnackF]

lemma exp_neg_half_log3 : Real.exp (-(1 / 2 * Real.log 3)) = 1 / Real.sqrt 3 := by
  rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    mul_comm]
  exact (one_div _).symm

/-- Section 1 scalar example: `z₁ = -1/2`, `z₂ = 0`, `w₁ = w₂ = 1/2` gives `R = 14/25 < 1/√3 = e^{-L}`
(so the conjectured lower bound fails); also `Q = 1/15` and `e^{-L} det (I - Q) = 14/(15√3)`. -/
theorem scalar_example_arch :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Z : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![!![-1 / 2], !![0]]
    WeightedFamily w Z ∧ ratioR w Z = 14 / 25 ∧ Real.exp (-avgPhi w Z) = 1 / Real.sqrt 3 ∧
      ratioR w Z < Real.exp (-avgPhi w Z) ∧ termE w Z = 1 / 15 ∧
      Real.exp (-avgPhi w Z) * detIQ w Z = 14 / (15 * Real.sqrt 3) := by
  intro w Z
  have hW : wMean w Z = !![-1 / 4] := by
    apply fin1_ext; simp [wMean, w, Z, Fin.sum_univ_two]; norm_num
  have hS : wSecond w Z = !![1 / 8] := by
    apply fin1_ext; simp [wSecond, w, Z, Fin.sum_univ_two, mul_apply]; norm_num
  have hB : 1 - (wMean w Z)ᴴ * wMean w Z = !![15 / 16] := by
    rw [hW]; apply fin1_ext; simp [mul_apply]; norm_num
  have hV : variance w Z = !![1 / 16] := by
    rw [variance, hS, hW]; apply fin1_ext; simp [mul_apply]; norm_num
  have hQ : qSim w Z = !![1 / 15] := by
    rw [qSim, hB, hV, inv_fin_one _ (by norm_num)]; apply fin1_ext; simp; norm_num
  have hL : avgPhi w Z = 1 / 2 * Real.log 3 := by
    simp only [avgPhi, Fin.sum_univ_two, Phi_fin_one]
    simp [w, Z, harnackF_zero]
    rw [harnackF]; norm_num
  have hR : ratioR w Z = 14 / 25 := by
    rw [ratioR, hS, hW]
    simp [Complex.normSq_apply]
    norm_num
  have hexp : Real.exp (-avgPhi w Z) = 1 / Real.sqrt 3 := by rw [hL, exp_neg_half_log3]
  have hs3 : Real.sqrt 3 < 25 / 14 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, hR, hexp, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [w]
  · simp [w, Fin.sum_univ_two]; norm_num
  · apply strictContraction_fin_one
    fin_cases i <;> norm_num [Z]
  · rw [hR, hexp, lt_div_iff₀ hs3p]; linarith
  · rw [termE, hQ]; simp
  · rw [hexp, detIQ, hQ]; simp; field_simp; norm_num

/-- Section 3 example: `z₁ = t`, `z₂ = -t`, `w₁ = w₂ = 1/2` gives `W = 0`, `E = t²`, `F = t`,
`G = 0` and `Δ = -2 log (1 - t)`. -/
theorem two_point_example (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Z : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![!![(t : ℂ)], !![-(t : ℂ)]]
    WeightedFamily w Z ∧ wMean w Z = 0 ∧ termE w Z = t ^ 2 ∧ termF w Z = t ∧ termG w Z = 0 ∧
      logGap w Z = -2 * Real.log (1 - t) := by
  intro w Z
  have hW : wMean w Z = 0 := by
    apply fin1_ext; simp [wMean, w, Z, Fin.sum_univ_two]
  have hS : wSecond w Z = !![((t ^ 2 : ℝ) : ℂ)] := by
    apply fin1_ext; simp [wSecond, w, Z, Fin.sum_univ_two, mul_apply]; ring
  have hQ : qSim w Z = !![((t ^ 2 : ℝ) : ℂ)] := by
    rw [qSim, variance, hW, hS]; simp
  have hnt : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have hnt' : ‖-(t : ℂ)‖ = t := by rw [norm_neg, hnt]
  refine ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, hW, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [w]
  · simp [w, Fin.sum_univ_two]; norm_num
  · apply strictContraction_fin_one
    fin_cases i
    · simp [Z, abs_of_pos ht0, ht1]
    · simp [Z, hnt', ht1]
  · rw [termE, hQ]; simp only [trace_fin_one, of_apply, cons_val', cons_val_fin_one, Complex.ofReal_re]
  · simp only [termF, Fin.sum_univ_two, traceAbsPow_fin_one, trace_fin_one]
    simp [w, Z, hnt', abs_of_pos ht0]
    ring
  · rw [termG, hW]; simp [frobSq, imPart]
  · have hL : avgPhi w Z = harnackF t := by
      simp only [avgPhi, Fin.sum_univ_two, Phi_fin_one]
      simp [w, Z, hnt', abs_of_pos ht0]
      ring
    have hR : ratioR w Z = 1 - t ^ 2 := by
      rw [ratioR, hS, hW]; simp only [det_fin_one, Matrix.sub_apply, one_apply_eq, of_apply, cons_val',
        cons_val_fin_one, sub_zero, map_one, div_one, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re]
    rw [logGap, hL, hR, harnackF]
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 1 + t := by linarith
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.log_div h2.ne' h1.ne',
      Real.log_mul h1.ne' h2.ne']
    ring

end examples

end HuoTam2026

open Matrix
open scoped ComplexOrder

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open HuoTam2026 in
theorem solution :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Z : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![!![-1 / 2], !![0]]
    WeightedFamily w Z ∧ ratioR w Z = 14 / 25 ∧ Real.exp (-avgPhi w Z) = 1 / Real.sqrt 3 ∧
      ratioR w Z < Real.exp (-avgPhi w Z) ∧ termE w Z = 1 / 15 ∧
      Real.exp (-avgPhi w Z) * detIQ w Z = 14 / (15 * Real.sqrt 3) := by
  apply HuoTam2026.scalar_example_arch <;> assumption
