-- Prove2me | solution 1 for TwoFoldOPI.lemma_5_24
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:56:52.83454+00:00
-- url     : https://prove2.me/submissions/54bc8e32-65c8-4b5d-ba84-c3f9c43ea9ec

import Mathlib
import Definitions.hex_af.hex_4e.Def_QAlgorithms_Defs_QuantumOutputMetrics
import Definitions.hex_4a.hex_bc.Def_QAlgorithms_Defs_MatrixMapPositivity

open scoped Matrix ComplexOrder


namespace P2M_30f95f9d

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Trace of a unitary conjugate of a diagonal matrix. -/
lemma trace_conj_diagonal (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal d)).trace = ∑ i, d i := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
lemma traceNorm_eq_sum_abs {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    QAlgorithms.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold QAlgorithms.traceNorm
  have h1 : Xᴴ * X = cfc (fun x : ℝ => x * x) X := by
    rw [hX.eq, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) X, cfc_id' ℝ X]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) X]
  have h2 : (Real.sqrt ∘ fun x : ℝ => x * x) = fun x => |x| := by
    funext x
    simp [Real.sqrt_mul_self_eq_abs]
  rw [h2, hX.cfc_eq, Matrix.IsHermitian.cfc, trace_conj_diagonal]
  simp

end P2M_30f95f9d

namespace P2M_30f95f9d

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma conj_diagonal_posSemidef (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (hd i)
  have := hD.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

/-- Jordan decomposition of a Hermitian matrix, with the trace norm. -/
lemma exists_jordan {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ A B : Matrix n n ℂ, A.PosSemidef ∧ B.PosSemidef ∧ X = A - B ∧
      A.trace.re + B.trace.re = QAlgorithms.traceNorm X := by
  refine ⟨Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ))),
    Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ))),
    conj_diagonal_posSemidef _ _ (fun i => le_max_right _ _),
    conj_diagonal_posSemidef _ _ (fun i => le_max_right _ _), ?_, ?_⟩
  · conv_lhs => rw [hX.spectral_theorem]
    rw [← map_sub, Matrix.diagonal_sub]
    congr 2
    funext i
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
    rfl
  · rw [trace_conj_diagonal, trace_conj_diagonal, traceNorm_eq_sum_abs hX]
    simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_add_distrib,
      max_zero_add_max_neg_zero_eq_abs_self]

/-- Trace norm of a difference of positive semidefinite matrices. -/
lemma traceNorm_sub_le {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    QAlgorithms.traceNorm (A - B) ≤ A.trace.re + B.trace.re := by
  have hM : (A - B).IsHermitian := hA.1.sub hB.1
  rw [traceNorm_eq_sum_abs hM]
  have hD := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_sub] at hD
  set A' := Unitary.conjStarAlgAut ℂ _ (star hM.eigenvectorUnitary) A with hA'
  set B' := Unitary.conjStarAlgAut ℂ _ (star hM.eigenvectorUnitary) B with hB'
  have hA'psd : A'.PosSemidef := by
    rw [hA', Unitary.conjStarAlgAut_star_apply]
    have := hA.conjTranspose_mul_mul_same (hM.eigenvectorUnitary : Matrix n n ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  have hB'psd : B'.PosSemidef := by
    rw [hB', Unitary.conjStarAlgAut_star_apply]
    have := hB.conjTranspose_mul_mul_same (hM.eigenvectorUnitary : Matrix n n ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  have hAtr : A'.trace = A.trace := by
    rw [hA', Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle,
      Unitary.mul_star_self_of_mem (SetLike.coe_mem _), one_mul]
  have hBtr : B'.trace = B.trace := by
    rw [hB', Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle,
      Unitary.mul_star_self_of_mem (SetLike.coe_mem _), one_mul]
  have hev : ∀ i, hM.eigenvalues i = (A' i i).re - (B' i i).re := by
    intro i
    have := congrArg (fun M => (M i i).re) hD
    simp only [Matrix.sub_apply, Complex.sub_re, Matrix.diagonal_apply_eq,
      Function.comp_apply] at this
    exact this.symm
  have hAd : ∀ i, 0 ≤ (A' i i).re := fun i => (Complex.nonneg_iff.mp hA'psd.diag_nonneg).1
  have hBd : ∀ i, 0 ≤ (B' i i).re := fun i => (Complex.nonneg_iff.mp hB'psd.diag_nonneg).1
  rw [← hAtr, ← hBtr, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hev i]
  simp only [Matrix.diag_apply]
  rw [abs_le]
  constructor <;> linarith [hAd i, hBd i]

lemma cp_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : QAlgorithms.Entanglement.IsCompletelyPositive Φ) {Y : Matrix ι ι ℂ}
    (hY : Y.PosSemidef) : (Φ Y).PosSemidef := by
  have hX : (Y.submatrix (Prod.snd : Fin 1 × ι → ι) Prod.snd).PosSemidef := hY.submatrix _
  have h1 := hΦ 1 _ hX
  have h2 := h1.submatrix (fun k : κ => ((0 : Fin 1), k))
  convert h2 using 1
  ext i j
  rfl

lemma tr_le {ι κ : Type*} [Fintype ι] [Fintype κ] {Φs Φf : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hf : QAlgorithms.Entanglement.IsCompletelyPositive Φf)
    (htp : ∀ X : Matrix ι ι ℂ, (Φs X + Φf X).trace = X.trace) {Y : Matrix ι ι ℂ}
    (hY : Y.PosSemidef) : (Φs Y).trace.re ≤ Y.trace.re := by
  have h1 := htp Y
  rw [Matrix.trace_add] at h1
  have h2 := (cp_posSemidef hf hY).trace_nonneg
  have h3 := congrArg Complex.re h1
  rw [Complex.add_re] at h3
  have h4 := (Complex.nonneg_iff.mp h2).1
  linarith

omit [DecidableEq n] in
lemma re_trace_smul (r : ℝ) (M : Matrix n n ℂ) : ((r : ℂ) • M).trace.re = r * M.trace.re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

omit [DecidableEq n] in
lemma re_trace_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp hM.trace_nonneg).1

omit [Fintype n] [DecidableEq n] in
lemma smul_psd {M : Matrix n n ℂ} (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • M).PosSemidef :=
  hM.smul (Complex.zero_le_real.mpr hr)

end P2M_30f95f9d

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ₀ ρ₁ : Matrix ι ι ℂ) (hρ₀ : ρ₀.PosSemidef ∧ ρ₀.trace = 1)
    (hρ₁ : ρ₁.PosSemidef ∧ ρ₁.trace = 1) (δ : ℝ)
    (hδ : QAlgorithms.traceDistance ρ₀ ρ₁ ≤ δ)
    (Φs Φf : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hs : QAlgorithms.Entanglement.IsCompletelyPositive Φs)
    (hf : QAlgorithms.Entanglement.IsCompletelyPositive Φf)
    (htp : ∀ X : Matrix ι ι ℂ, (Φs X + Φf X).trace = X.trace)
    (hp : δ < (Φs ρ₀).trace.re) :
    (Φs ρ₀).trace.re - δ ≤ (Φs ρ₁).trace.re ∧
      QAlgorithms.traceDistance (((Φs ρ₀).trace.re : ℂ)⁻¹ • Φs ρ₀)
          (((Φs ρ₁).trace.re : ℂ)⁻¹ • Φs ρ₁) ≤
        δ / ((Φs ρ₀).trace.re - δ) := by
  have hX : (ρ₀ - ρ₁).IsHermitian := hρ₀.1.1.sub hρ₁.1.1
  obtain ⟨Xp, Xm, hXp, hXm, hXeq, hXtr⟩ := P2M_30f95f9d.exists_jordan hX
  have htr0 : Xp.trace.re - Xm.trace.re = 0 := by
    have h0 : (ρ₀ - ρ₁).trace = 0 := by rw [Matrix.trace_sub, hρ₀.2, hρ₁.2, sub_self]
    rw [hXeq, Matrix.trace_sub] at h0
    have := congrArg Complex.re h0
    simpa using this
  have hδ' : QAlgorithms.traceNorm (ρ₀ - ρ₁) / 2 ≤ δ := by
    unfold QAlgorithms.traceDistance at hδ; linarith
  have hXp0 := P2M_30f95f9d.re_trace_nonneg hXp
  have hXm0 := P2M_30f95f9d.re_trace_nonneg hXm
  have hA := P2M_30f95f9d.cp_posSemidef hs hXp
  have hB := P2M_30f95f9d.cp_posSemidef hs hXm
  have ha_le := P2M_30f95f9d.tr_le hf htp hXp
  have hb_le := P2M_30f95f9d.tr_le hf htp hXm
  have ha0 := P2M_30f95f9d.re_trace_nonneg hA
  have hb0 := P2M_30f95f9d.re_trace_nonneg hB
  have hστ : Φs ρ₀ = Φs ρ₁ + Φs Xp - Φs Xm := by
    have : ρ₀ = ρ₁ + (Xp - Xm) := by rw [← hXeq]; abel
    rw [this, map_add, map_sub]; abel
  have hτ := P2M_30f95f9d.cp_posSemidef hs hρ₁.1
  have hpq : (Φs ρ₀).trace.re = (Φs ρ₁).trace.re + (Φs Xp).trace.re - (Φs Xm).trace.re := by
    rw [hστ, Matrix.trace_sub, Matrix.trace_add]; simp
  set p := (Φs ρ₀).trace.re with hp_def
  set q := (Φs ρ₁).trace.re with hq_def
  set a := (Φs Xp).trace.re with ha_def
  set b := (Φs Xm).trace.re with hb_def
  have haδ : a ≤ δ := by linarith
  have hbδ : b ≤ δ := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  refine ⟨by linarith, ?_⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpd : 0 < p - δ := by linarith
  unfold QAlgorithms.traceDistance
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, hστ]
  rcases le_total b a with hab | hab
  · -- `a ≥ b`: write the difference as `p⁻¹ A - (p⁻¹ B + c τ)` with `c = q⁻¹ - p⁻¹ ≥ 0`
    have hqp : q ≤ p := by linarith
    have hc0 : 0 ≤ q⁻¹ - p⁻¹ := sub_nonneg.mpr (inv_anti₀ hq0 hqp)
    have heq : ((p⁻¹ : ℝ) : ℂ) • (Φs ρ₁ + Φs Xp - Φs Xm) - ((q⁻¹ : ℝ) : ℂ) • Φs ρ₁ =
        ((p⁻¹ : ℝ) : ℂ) • Φs Xp -
          (((p⁻¹ : ℝ) : ℂ) • Φs Xm + ((q⁻¹ - p⁻¹ : ℝ) : ℂ) • Φs ρ₁) := by
      rw [Complex.ofReal_sub, sub_smul]
      simp only [smul_add, smul_sub]
      abel
    rw [heq]
    have hN := P2M_30f95f9d.traceNorm_sub_le
      (P2M_30f95f9d.smul_psd hA (inv_nonneg.mpr hp0.le))
      ((P2M_30f95f9d.smul_psd hB (inv_nonneg.mpr hp0.le)).add (P2M_30f95f9d.smul_psd hτ hc0))
    rw [Matrix.trace_add, Complex.add_re, P2M_30f95f9d.re_trace_smul,
      P2M_30f95f9d.re_trace_smul, P2M_30f95f9d.re_trace_smul] at hN
    have hsum : p⁻¹ * a + (p⁻¹ * b + (q⁻¹ - p⁻¹) * q) = 2 * (a / p) := by
      field_simp
      linarith
    rw [hsum] at hN
    have hfin : a / p ≤ δ / (p - δ) := by
      rw [div_le_div_iff₀ hp0 hpd]
      nlinarith
    linarith
  · -- `a ≤ b`: write the difference as `(p⁻¹ A + c τ) - p⁻¹ B` with `c = p⁻¹ - q⁻¹ ≥ 0`
    have hqp : p ≤ q := by linarith
    have hc0 : 0 ≤ p⁻¹ - q⁻¹ := sub_nonneg.mpr (inv_anti₀ hp0 hqp)
    have heq : ((p⁻¹ : ℝ) : ℂ) • (Φs ρ₁ + Φs Xp - Φs Xm) - ((q⁻¹ : ℝ) : ℂ) • Φs ρ₁ =
        (((p⁻¹ : ℝ) : ℂ) • Φs Xp + ((p⁻¹ - q⁻¹ : ℝ) : ℂ) • Φs ρ₁) -
          ((p⁻¹ : ℝ) : ℂ) • Φs Xm := by
      rw [Complex.ofReal_sub, sub_smul]
      simp only [smul_add, smul_sub]
      abel
    rw [heq]
    have hN := P2M_30f95f9d.traceNorm_sub_le
      ((P2M_30f95f9d.smul_psd hA (inv_nonneg.mpr hp0.le)).add (P2M_30f95f9d.smul_psd hτ hc0))
      (P2M_30f95f9d.smul_psd hB (inv_nonneg.mpr hp0.le))
    rw [Matrix.trace_add, Complex.add_re, P2M_30f95f9d.re_trace_smul,
      P2M_30f95f9d.re_trace_smul, P2M_30f95f9d.re_trace_smul] at hN
    have hsum : p⁻¹ * a + (p⁻¹ - q⁻¹) * q + p⁻¹ * b = 2 * (b / p) := by
      field_simp
      linarith
    rw [hsum] at hN
    have hfin : b / p ≤ δ / (p - δ) := by
      rw [div_le_div_iff₀ hp0 hpd]
      nlinarith
    linarith
