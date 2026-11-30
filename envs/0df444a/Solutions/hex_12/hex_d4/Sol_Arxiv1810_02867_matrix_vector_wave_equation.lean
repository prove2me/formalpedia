-- Prove2me | solution 1 for Arxiv1810_02867.matrix_vector_wave_equation
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-11-30T17:46:05.746154+00:00
-- url     : https://prove2.me/submissions/f1b26b00-eba8-4e05-a77f-a5b02e604546

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Arxiv1810_02867_Basic
open MeasureTheory Matrix
noncomputable section
namespace Arxiv1810_02867.MatrixWaveProof

theorem coefficients (b : Fin 2 → Fin 2 → ℝ)
    (hsym : ∀ r s, b r s = b s r) (hb : b 0 0 ≠ 0)
    (hd : (Matrix.of b).det ≠ 0) :
    bCoef b 0 = 1 / b 0 0 ∧ bCoef b 1 = 0 ∧ dCoef b = -b 1 0 / b 0 0 ∧
      (thetaOf b 1 1)⁻¹ = b 1 1 - b 1 0 / b 0 0 * b 0 1 := by
  have hdet : b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two, Matrix.of_apply] using hd
  have heq := hsym 0 1
  simp only [bCoef, dCoef, thetaOf, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · field_simp [hb, hdet]
  constructor
  · field_simp [hb, hdet]
    ring
  constructor
  · field_simp [hb, hdet]
    simp [heq]
  · field_simp [hb, hdet]


/-- A horizontal coordinate-line derivative is the derivative of the depth restriction. -/
theorem pd_horizontal (f : Plane → ℂ) (x1 x3 : ℝ) :
    pd 0 f (pt x1 x3) = deriv (fun y => f (pt y x3)) x1 := by
  change deriv (fun y => f (Function.update (pt x1 x3) 0 y)) x1 = _
  congr 1
  funext y
  congr 1
  ext i
  fin_cases i <;> simp [pt]

theorem depth_contDiff (x3 : ℝ) : ContDiff ℝ 1 (fun y => pt y x3) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const

/-- Complex-linearity of the horizontal wave operator. -/
theorem D1op_linear (ω : ℝ) (gamma : ℝ → Fin 2 → ℝ) (f g k : ℝ → ℂ) (a : ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hk : DifferentiableAt ℝ k x) :
    D1op ω gamma (fun y => f y + a * g y - a * k y) x =
      D1op ω gamma f x + a * D1op ω gamma g x - a * D1op ω gamma k x := by
  have hd := ((hf.hasDerivAt.fun_add (hg.hasDerivAt.const_mul a)).fun_sub
    (hk.hasDerivAt.const_mul a)).deriv
  unfold D1op
  rw [hd]
  ring

end Arxiv1810_02867.MatrixWaveProof
open Arxiv1810_02867 Arxiv1810_02867.MatrixWaveProof

theorem solution (ω : ℝ) (hω : ω ≠ 0) (S : FreqState)
    (h : FreqEqs ω S Set.univ) (hsym : ∀ x r s, S.beta x r s = S.beta x s r)
    (hb11 : ∀ x, S.beta x 0 0 ≠ 0) (hdet : ∀ x, (Matrix.of (S.beta x)).det ≠ 0)
    (hP : ContDiff ℝ 2 S.P) (hQ : ContDiff ℝ 1 S.Q) (hbeta : ContDiff ℝ 1 S.beta)
    (hgamma : ContDiff ℝ 1 S.gamma) (hC : ContDiff ℝ 1 S.C) :
    (∀ x, bCoef (S.beta x) 0 = 1 / S.beta x 0 0 ∧ bCoef (S.beta x) 1 = 0 ∧
      dCoef (S.beta x) = -S.beta x 1 0 / S.beta x 0 0) ∧
    ∀ x1 x3 : ℝ,
      ![pd 1 S.P (pt x1 x3), pd 1 (fun y => S.Q y 1) (pt x1 x3)] =
        opA ω (fun y => S.alpha (pt y x3)) (fun y => S.beta (pt y x3))
            (fun y => S.gamma (pt y x3)) (fun y => S.P (pt y x3)) (fun y => S.Q (pt y x3) 1) x1 +
          srcVec ω (fun y => S.beta (pt y x3)) (fun y => S.gamma (pt y x3))
            (fun y => S.B (pt y x3)) (fun y => S.C (pt y x3)) x1  := by
  clear hP hgamma
  have hc (x : Plane) := coefficients (S.beta x) (hsym x) (hb11 x) (hdet x)
  constructor
  · intro x
    exact ⟨(hc x).1, (hc x).2.1, (hc x).2.2.1⟩
  intro x1 x3
  let beta : ℝ → Fin 2 → Fin 2 → ℝ := fun y => S.beta (pt y x3)
  let gamma : ℝ → Fin 2 → ℝ := fun y => S.gamma (pt y x3)
  let P : ℝ → ℂ := fun y => S.P (pt y x3)
  let Q0 : ℝ → ℂ := fun y => S.Q (pt y x3) 0
  let Q3 : ℝ → ℂ := fun y => S.Q (pt y x3) 1
  let C0 : ℝ → ℂ := fun y => S.C (pt y x3) 0
  let z : ℂ := Complex.I * ω
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have he0 (y : ℝ) : D1op ω gamma P y -
      z * ((beta y 0 0 : ℂ) * Q0 y + (beta y 0 1 : ℂ) * Q3 y) = C0 y := by
    have he := (h (pt y x3) (Set.mem_univ _)).2 0
    rw [pd_horizontal] at he
    simpa only [D1op, gamma, P, beta, Q0, Q3, C0, z, Fin.sum_univ_two] using he
  have helim (y : ℝ) : (bCoef (beta y) 0 : ℂ) * D1op ω gamma P y =
      (bCoef (beta y) 0 : ℂ) * C0 y + z * Q0 y - z * ((dCoef (beta y) : ℂ) * Q3 y) := by
    rw [(hc (pt y x3)).1, (hc (pt y x3)).2.2.1]
    have hb : (S.beta (pt y x3) 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb11 _)
    have hs := hsym (pt y x3) 0 1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg]
    linear_combination (norm := skip) (1 / (S.beta (pt y x3) 0 0 : ℂ)) * he0 y
    dsimp [beta]
    rw [hs]
    field_simp [hb]
    ring
  have hbcont : ContDiff ℝ 1 (fun y => 1 / S.beta (pt y x3) 0 0) :=
    contDiff_const.div ((contDiff_apply_apply ℝ ℝ 0 0).comp (hbeta.comp (depth_contDiff x3)))
      (fun y => hb11 _)
  have hdcont : ContDiff ℝ 1 (fun y => -S.beta (pt y x3) 1 0 / S.beta (pt y x3) 0 0) :=
    (((contDiff_apply_apply ℝ ℝ 1 0).comp (hbeta.comp (depth_contDiff x3))).neg).div
      ((contDiff_apply_apply ℝ ℝ 0 0).comp (hbeta.comp (depth_contDiff x3))) (fun y => hb11 _)
  have hbc : DifferentiableAt ℝ (fun y => (bCoef (beta y) 0 : ℂ) * C0 y) x1 := by
    simp_rw [show ∀ y, bCoef (beta y) 0 = 1 / S.beta (pt y x3) 0 0 from fun y => (hc _).1]
    exact (((Complex.ofRealCLM.contDiff.comp hbcont).mul
      ((contDiff_apply ℝ ℂ 0).comp (hC.comp (depth_contDiff x3)))).differentiable (by norm_num)) x1
  have hq0 : DifferentiableAt ℝ Q0 x1 :=
    (((contDiff_apply ℝ ℂ 0).comp (hQ.comp (depth_contDiff x3))).differentiable (by norm_num)) x1
  have hdq : DifferentiableAt ℝ (fun y => (dCoef (beta y) : ℂ) * Q3 y) x1 := by
    simp_rw [show ∀ y, dCoef (beta y) = -S.beta (pt y x3) 1 0 / S.beta (pt y x3) 0 0 from fun y => (hc _).2.2.1]
    exact (((Complex.ofRealCLM.contDiff.comp hdcont).mul
      ((contDiff_apply ℝ ℂ 1).comp (hQ.comp (depth_contDiff x3)))).differentiable (by norm_num)) x1
  have hop := congrArg (fun f : ℝ → ℂ => D1op ω gamma f x1) (funext helim)
  rw [D1op_linear ω gamma _ Q0 _ z x1 hbc hq0 hdq] at hop
  ext i
  fin_cases i
  · change pd 1 S.P (pt x1 x3) =
      (z * gamma x1 1 * P x1 - dCoef (beta x1) * D1op ω gamma P x1 +
        z * ((thetaOf (beta x1) 1 1)⁻¹ : ℝ) * Q3 x1) +
          (dCoef (beta x1) * C0 x1 + S.C (pt x1 x3) 1)
    rw [(hc (pt x1 x3)).2.2.1, (hc (pt x1 x3)).2.2.2]
    have he1 := (h (pt x1 x3) (Set.mem_univ _)).2 1
    have he := he0 x1
    simp only [Fin.sum_univ_two] at he1
    have hb : (S.beta (pt x1 x3) 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb11 _)
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination (norm := skip) he1 +
      (- (S.beta (pt x1 x3) 1 0 : ℂ) / (S.beta (pt x1 x3) 0 0 : ℂ)) * he
    dsimp [beta, gamma, P, Q0, Q3, C0, z, D1op]
    rw [hsym (pt x1 x3) 0 1]
    field_simp [hb]
    ring
  · change pd 1 (fun y => S.Q y 1) (pt x1 x3) =
      (z * S.alpha (pt x1 x3) * P x1 -
        (1 / z) * D1op ω gamma (fun y => bCoef (beta y) 0 * D1op ω gamma P y) x1 +
        z * gamma x1 1 * Q3 x1 - D1op ω gamma (fun y => dCoef (beta y) * Q3 y) x1) +
          (S.B (pt x1 x3) + (1 / z) * D1op ω gamma (fun y => bCoef (beta y) 0 * C0 y) x1)
    rw [hop]
    have he := (h (pt x1 x3) (Set.mem_univ _)).1
    simp only [Fin.sum_univ_two, pd_horizontal] at he
    linear_combination (norm := skip) he
    dsimp [D1op, Q0, P, Q3, gamma, z] at *
    field_simp [hz, Complex.ofReal_ne_zero.mpr hω]
    ring

