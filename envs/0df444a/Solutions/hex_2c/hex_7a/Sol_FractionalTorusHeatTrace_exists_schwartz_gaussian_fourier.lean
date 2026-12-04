-- Prove2me | solution 1 for FractionalTorusHeatTrace.exists_schwartz_gaussian_fourier
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T10:00:30.438854+00:00
-- url     : https://prove2.me/submissions/fd2e5e43-bd2b-466e-adba-3d607b81c160

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false

open Real Function
open scoped ContDiff Nat FourierTransform SchwartzMap

theorem solution
    (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ x : EuclideanSpace ℝ (Fin d),
        G x = ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 G ξ =
          (((Real.pi / a) ^ ((d : ℝ) / 2) *
            Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let gFun : E → ℂ := fun x => ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ)
  have hbound_1d : ∀ (r : ℝ) (N : ℕ), 0 ≤ r →
      (1 + r) ^ N * Real.exp (-a * r ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 / (4 * a)) := by
    intro r N hr
    have h1 : (1 + r) ^ N ≤ Real.exp (N * r) := by
      calc (1 + r) ^ N ≤ Real.exp r ^ N :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) N
        _ = Real.exp (N * r) := by rw [← Real.exp_nat_mul]
    calc (1 + r) ^ N * Real.exp (-a * r ^ 2) ≤ Real.exp (N * r) * Real.exp (-a * r ^ 2) := by
          gcongr
      _ = Real.exp (N * r - a * r ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((N : ℝ) ^ 2 / (4 * a)) := by
        apply Real.exp_le_exp.2
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((N : ℝ) - 2 * a * r)]
  have hsmooth : ContDiff ℝ ∞ gFun :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hderiv : ∀ n : ℕ, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ n gFun x‖ ≤ C * (1 + ‖x‖) ^ k * Real.exp (-a * ‖x‖ ^ 2) := by
    intro n
    set q : E → ℝ := fun x => -a * ‖x‖ ^ 2 with hq_def
    have hq : q.HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const (-a)).mul (Function.hasTemperateGrowth_norm_sq E)
    have hqs : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_norm_sq ℝ)
    obtain ⟨k, C, hC, hb⟩ := hq.norm_iteratedFDeriv_le_uniform n
    refine ⟨n.factorial * max C 1 ^ n, k * n, by positivity, fun x => ?_⟩
    have hx1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
    set D := max C 1 * (1 + ‖x‖) ^ k
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hx1
    have hexp_norm : ∀ (i : ℕ) (y : ℝ), ‖iteratedFDeriv ℝ i Real.exp y‖ = Real.exp y := by
      intro i y
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
    have hcomp : ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤ n.factorial * Real.exp (q x) * D ^ n := by
      refine norm_iteratedFDeriv_comp_le Real.contDiff_exp hqs (by exact_mod_cast le_top) x
        (fun i _ => (hexp_norm i (q x)).le) fun i _ hin => ?_
      calc ‖iteratedFDeriv ℝ i q x‖ ≤ C * (1 + ‖x‖) ^ k := hb i hin x
        _ ≤ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
    have hg : gFun = (Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ) ∘ (Real.exp ∘ q) := rfl
    rw [hg, LinearIsometry.norm_iteratedFDeriv_comp_left _
      (Real.contDiff_exp.comp hqs).contDiffAt (by exact_mod_cast le_top)]
    refine hcomp.trans (le_of_eq ?_)
    simp only [D, mul_pow, ← pow_mul, hq_def]
    ring
  let G : 𝓢(E, ℂ) :=
    { toFun := gFun
      smooth' := hsmooth
      decay' := fun k n => by
        obtain ⟨C, j, hC, hb⟩ := hderiv n
        refine ⟨C * Real.exp (((k + j : ℕ) : ℝ) ^ 2 / (4 * a)), fun x => ?_⟩
        have hk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gFun x‖
            ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ j * Real.exp (-a * ‖x‖ ^ 2)) :=
              mul_le_mul hk (hb x) (norm_nonneg _) (by positivity)
          _ = C * ((1 + ‖x‖) ^ (k + j) * Real.exp (-a * ‖x‖ ^ 2)) := by rw [pow_add]; ring
          _ ≤ C * Real.exp (((k + j : ℕ) : ℝ) ^ 2 / (4 * a)) :=
              mul_le_mul_of_nonneg_left (hbound_1d ‖x‖ (k + j) (norm_nonneg x)) hC }
  refine ⟨G, fun x => rfl, fun ξ => ?_⟩
  have hfun : (G : E → ℂ) = fun v : E => Complex.exp (-(a : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    ext v
    change ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ) = _
    rw [Complex.ofReal_exp]
    push_cast
    ring
  rw [show 𝓕 G ξ = 𝓕 (G : E → ℂ) ξ from rfl, hfun]
  have hb_re : 0 < (a : ℂ).re := by simpa using ha
  rw [fourier_gaussian_innerProductSpace hb_re ξ, finrank_euclideanSpace_fin]
  have h1 : ((Real.pi : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h2 : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (a : ℂ)) =
      ((Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, h2, ← Complex.ofReal_mul]
