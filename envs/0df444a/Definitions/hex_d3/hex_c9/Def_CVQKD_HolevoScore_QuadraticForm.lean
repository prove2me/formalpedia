-- Prove2me | Definitions.hex_d3.hex_c9.Def_CVQKD_HolevoScore_QuadraticForm
-- name    : CVQKD_HolevoScore_QuadraticForm
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:22.21082+00:00
-- url     : https://prove2.me/theorems/d3c92a10-28f5-592c-9d17-6b2f23699808
-- title:
--   CVQKD Gaussian definitions for HolevoScore / QuadraticForm
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.QuadraticForm` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact triangular factorization of every nonzero positive score. The imaginary coefficient has the sign dictated by E[conj X * Y]. Specifically, it provides `empirical_factorization`, `factor`, `factor_coefficients`, `factor_nonzero`, `mean_factorization`, `mean_pos`, `residue`, `residue_nonneg`, `empiricalGram_eq_reconciliation`, `norm_add_smul_sq` (10 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.QuadraticForm` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/QuadraticForm.lean#L13-L98

import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_8c.hex_b9.Def_CVQKD_Parallel_Probability_GaussianCopies
import Definitions.hex_4a.hex_2f.Def_CVQKD_Parallel_Reconciliation_Acceptance
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Exact triangular factorization of every nonzero positive score. The
imaginary coefficient has the sign dictated by E[conj X * Y]. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock

def Score.factor (M : Score) : ℂ :=
  ⟨M.qR / (2*M.mA), -M.qI / (2*M.mA)⟩

def Score.residue (M : Score) : ℝ := M.mB - M.mA * ‖M.factor‖^2

theorem Score.factor_coefficients (M : Score) (hM : M.psd) :
    2*M.mA*M.factor.re=M.qR ∧ -2*M.mA*M.factor.im=M.qI := by
  by_cases ha : M.mA=0
  · have hq := hM.2.2
    rw [ha] at hq
    have hr : M.qR=0 := by nlinarith [sq_nonneg M.qI]
    have hi : M.qI=0 := by nlinarith [sq_nonneg M.qR]
    simp [ha, hr, hi]
  · simp only [Score.factor]
    constructor <;> field_simp

theorem Score.residue_nonneg (M : Score) (hM : M.psd) : 0 ≤ M.residue := by
  by_cases ha : M.mA=0
  · simpa [Score.residue, ha] using hM.2.1
  · have hap : 0 < M.mA := lt_of_le_of_ne hM.1 (Ne.symm ha)
    have hid : M.residue = (4*M.mA*M.mB-M.qR^2-M.qI^2)/(4*M.mA) := by
      simp only [Score.residue, Score.factor, Complex.sq_norm, Complex.normSq_mk]
      field_simp
      ring
    rw [hid]
    exact div_nonneg (by linarith [hM.2.2]) (by positivity)

theorem Score.factor_nonzero (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB) :
    0 < M.mA + M.residue := by
  by_cases ha : M.mA=0
  · simpa [Score.residue, ha] using hne
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hM.1 (Ne.symm ha)) (M.residue_nonneg hM)

theorem Score.mean_factorization (M : Score) (hM : M.psd) (Λ : ParameterMatrix) :
    M.value (componentParameters Λ) =
      M.mA * gaussianLinearVariance Λ M.factor + M.residue * bobVariance Λ := by
  obtain ⟨hr,hi⟩ := M.factor_coefficients hM
  dsimp only [Score.value, componentParameters, gaussianLinearVariance, Score.residue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.mul_re]
  rw [← hr, ← hi]
  ring

theorem Score.mean_pos (M : Score) (hM : M.psd) (hne : 0 < M.mA+M.mB)
    (Λ : ParameterMatrix) (hΛ : (1-Λ*Λ.conjTranspose).PosDef) :
    0 < M.value (componentParameters Λ) := by
  rw [M.mean_factorization hM]
  have hv := gaussianLinearVariance_pos Λ hΛ M.factor
  have hb : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hr := M.residue_nonneg hM
  have hn := M.factor_nonzero hM hne
  rcases lt_or_eq_of_le hM.1 with ha|ha
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hv) (mul_nonneg hr hb.le)
  · rw [← ha, zero_mul, zero_add]
    exact mul_pos (by linarith) hb

theorem norm_add_smul_sq (n : ℕ) (z : Records n) (b : ℂ) :
    ‖z.1+b • z.2‖^2 = ‖z.1‖^2+‖b‖^2*‖z.2‖^2+
      2*(b*∑ i : Fin n, conj (z.1 i)*z.2 i).re := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply', RCLike.re_eq_complex_re]
  ring

theorem Score.empirical_factorization (M : Score) (hM : M.psd) (n : ℕ) (z : Records n) :
    M.value (empiricalGram n z) =
      (M.mA*‖z.1+M.factor • z.2‖^2+M.residue*‖z.2‖^2)/(n : ℝ) := by
  obtain ⟨hr,hi⟩ := M.factor_coefficients hM
  rw [norm_add_smul_sq]
  simp only [Score.value, empiricalGram, Score.residue, Complex.mul_re,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hr' := congrArg (fun v : ℝ => v * (∑ i : Fin n, conj (z.1 i)*z.2 i).re) hr
  have hi' := congrArg (fun v : ℝ => v * (∑ i : Fin n, conj (z.1 i)*z.2 i).im) hi
  have he : M.mA*‖z.1‖^2+M.mB*‖z.2‖^2+
      M.qR*(∑ i : Fin n, conj (z.1 i)*z.2 i).re+
      M.qI*(∑ i : Fin n, conj (z.1 i)*z.2 i).im =
      M.mA*(‖z.1‖^2+‖M.factor‖^2*‖z.2‖^2+
        2*(M.factor.re*(∑ i : Fin n, conj (z.1 i)*z.2 i).re-
          M.factor.im*(∑ i : Fin n, conj (z.1 i)*z.2 i).im))+
      (M.mB-M.mA*‖M.factor‖^2)*‖z.2‖^2 := by nlinarith only [hr',hi']
  rw [← he]
  ring

theorem empiricalGram_eq_reconciliation (n : ℕ) (z : Records n) :
    empiricalGram n z = CVQKD.Parallel.Reconciliation.empiricalGram n z.1 z.2 := by
  simp only [empiricalGram, CVQKD.Parallel.Reconciliation.empiricalGram,
    PiLp.inner_apply, RCLike.inner_apply']

end CVQKD.HolevoScore


