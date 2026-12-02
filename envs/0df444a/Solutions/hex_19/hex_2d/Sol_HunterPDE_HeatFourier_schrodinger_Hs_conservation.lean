-- Prove2me | solution 1 for HunterPDE.HeatFourier.schrodinger_Hs_conservation
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-02T04:05:15.9186+00:00
-- url     : https://prove2.me/submissions/148b2293-7175-4c75-8489-a2228df5f938

import Mathlib
import Definitions.hex_ad.hex_f2.Def_HunterPDE_HeatFourier_FourierTransform
import Definitions.hex_30.hex_0a.Def_HunterPDE_HeatFourier_SchwartzCurve

noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap Laplacian ENNReal
namespace HunterPDE.HeatFourier.SchrodingerConservationProof
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := 𝓢(E n, ℂ)

def frequencyEval (n : ℕ) (k : E n) : S n →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ k).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ).comp
      (fourierCLM ℂ (S n)))

@[simp] theorem frequencyEval_apply (n : ℕ) (k : E n) (f : S n) :
    frequencyEval n k f = (𝓕 f) k := rfl

/-- A continuous linear observation transports the stipulated Schwartz strong derivative. -/
theorem observe_derivative (n : ℕ) (L : S n →L[ℝ] ℂ) (u : ℝ → S n) (v : S n) (t : ℝ)
    (h : HasStrongDerivWithinAt u v Set.univ t) :
    HasDerivAt (fun r => L (u r)) (L v) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hh : Tendsto (fun h : ℝ => h⁻¹ • (u (t + h) - u t)) (𝓝[≠] 0) (𝓝 v) := by
    unfold HasStrongDerivWithinAt at h
    have hs : {h : ℝ | h ≠ 0 ∧ t + h ∈ Set.univ} = ({0} : Set ℝ)ᶜ := by
      ext r
      simp
    rw [hs] at h
    exact h
  have hm := (L.continuous.tendsto v).comp hh
  simpa only [Function.comp_def, map_smul, map_sub] using hm

/-- The genuine Schwartz Laplacian transforms to its real quadratic frequency multiplier. -/
theorem fourier_laplacian (n : ℕ) (f : S n) (k : E n) :
    (𝓕 (Δ f)) k = -(((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) * (𝓕 f) k := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  simp only [fourier_smul, smul_apply,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

/-- Translate the book's normalization and frequency scale to Mathlib's Fourier transform. -/
theorem book_fourier_eq (n : ℕ) (f : S n) (k : E n) :
    fourierTransform n f k = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      (𝓕 f) ((1 / (2 * Real.pi) : ℝ) • k) := by
  unfold fourierTransform
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [real_inner_smul_right, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one]
  rw [real_inner_comm x k, mul_comm (f x)]
  congr 1
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- An imaginary scalar generator preserves the modulus for every real time. -/
theorem scalar_norm_conserved (a : ℝ) (v : ℝ → ℂ)
    (hv : ∀ t, HasDerivAt v (-(Complex.I * (a : ℂ)) * v t) t) (t : ℝ) :
    ‖v t‖ = ‖v 0‖ := by
  have hp (t : ℝ) : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (a : ℂ) * r))
      (Complex.exp (Complex.I * (a : ℂ) * t) * (Complex.I * (a : ℂ))) t := by
    simpa only [mul_one, id_eq] using!
      (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (a : ℂ))).cexp).comp_ofReal
  have hd (t : ℝ) : HasDerivAt
      (fun r : ℝ => Complex.exp (Complex.I * (a : ℂ) * r) * v r) 0 t := by
    convert! (hp t).fun_mul (hv t) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  have hn := congrArg norm hc
  simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using hn

/-- Fourier observations of the actual PDE satisfy a scalar skew-Hermitian evolution. -/
theorem fourier_norm_conserved (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) (k : E n) :
    ‖(𝓕 (u t)) k‖ = ‖(𝓕 f) k‖ := by
  rcases hu with ⟨hucont, hinit, ut, hut, hutcont, hpde⟩
  let a : ℝ := (2 * Real.pi) ^ 2 * ‖k‖ ^ 2
  have hode (r : ℝ) : HasDerivAt (fun r => frequencyEval n k (u r))
      (-(Complex.I * (a : ℂ)) * frequencyEval n k (u r)) r := by
    have hobs := observe_derivative n ((frequencyEval n k).restrictScalars ℝ) u (ut r) r (hut r)
    have he := congrArg (frequencyEval n k) (hpde r)
    simp only [map_smul, map_neg, smul_eq_mul, frequencyEval_apply,
      fourier_laplacian, neg_mul, neg_neg] at he
    change Complex.I * frequencyEval n k (ut r) = (a : ℂ) * frequencyEval n k (u r) at he
    have hval : frequencyEval n k (ut r) =
        -(Complex.I * (a : ℂ)) * frequencyEval n k (u r) := by
      calc
        _ = -Complex.I * (Complex.I * frequencyEval n k (ut r)) := by
          simp [← mul_assoc]
        _ = -Complex.I * ((a : ℂ) * frequencyEval n k (u r)) := by rw [he]
        _ = _ := by ring
    change HasDerivAt (fun r => frequencyEval n k (u r)) (frequencyEval n k (ut r)) r at hobs
    rw [hval] at hobs
    exact hobs
  have hn := scalar_norm_conserved a _ hode t
  simpa only [frequencyEval_apply, hinit] using hn

end HunterPDE.HeatFourier.SchrodingerConservationProof
open HunterPDE.HeatFourier HunterPDE.HeatFourier.SchrodingerConservationProof

theorem solution (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hu : IsSchwartzSchrodingerSolution f u)
    (hsmooth : IsStrongSmoothOn u Set.univ) (s t : ℝ) :
    hsNorm n s (u t) = hsNorm n s f := by
  have hn (k : E n) : ‖fourierTransform n (u t) k‖ = ‖fourierTransform n f k‖ := by
    rw [book_fourier_eq, book_fourier_eq, norm_mul, norm_mul, fourier_norm_conserved n f u hu]
  have he (k : E n) : ‖fourierTransform n (u t) k‖ₑ = ‖fourierTransform n f k‖ₑ := by
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (hn k)
  unfold hsNorm
  simp_rw [he]
