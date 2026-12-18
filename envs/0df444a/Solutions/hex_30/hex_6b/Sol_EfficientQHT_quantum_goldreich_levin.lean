-- Prove2me | solution 1 for EfficientQHT.quantum_goldreich_levin
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:00:37.192591+00:00
-- url     : https://prove2.me/submissions/97a7e39c-8497-43f5-83b1-b6a097ebed1b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3d.hex_7c.Def_EfficientQHT_Gaussian
import Theorems.hex_9a.hex_be.Thm_EfficientQHT_theorem_34

section HermitePart
open ProbabilityTheory MeasureTheory Complex Real EfficientQHT QuantumLTF.Example Polynomial

section HermiteHelpers

lemma integrable_pow_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * gaussianPDFReal 0 1 x) := by
  have hpos : Integrable (fun x : ℝ => ‖x ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * x ^ 2)‖) :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
  have hneg : Integrable (fun x : ℝ => ‖(-x) ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * (-x) ^ 2)‖) :=
    hpos.comp_neg
  have hsum : Integrable (fun x : ℝ => (√(2 * π))⁻¹ *
      (‖x ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * x ^ 2)‖ + ‖(-x) ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * (-x) ^ 2)‖)) :=
    (hpos.add hneg).const_mul _
  refine hsum.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, norm_mul, norm_pow, Real.norm_eq_abs,
    norm_inv, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
  have h1 : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
  rw [h1]
  have h_comm : |x| ^ k * ((√(2 * π))⁻¹ * rexp (-(1 / 2 : ℝ) * x ^ 2)) =
      (√(2 * π))⁻¹ * (|x| ^ k * rexp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
  rw [h_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, ← Real.rpow_natCast x k]
    have h1' : x ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * x ^ 2) ≤
        ‖x ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * x ^ 2)‖ := le_abs_self _
    have h2' : 0 ≤ ‖(-x) ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * (-x) ^ 2)‖ := norm_nonneg _
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using le_add_of_le_of_nonneg h1' h2'
  · rw [abs_of_neg hx, ← Real.rpow_natCast (-x) k, ← neg_sq x]
    have h1' : 0 ≤ ‖x ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * x ^ 2)‖ := norm_nonneg _
    have h2' : (-x) ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * (-x) ^ 2) ≤
        ‖(-x) ^ (k : ℝ) * rexp (-(1 / 2 : ℝ) * (-x) ^ 2)‖ := le_abs_self _
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using le_add_of_nonneg_of_le h1' h2'

lemma integrable_poly_mul_gaussianPDFReal (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : Integrable (fun x => p.eval x * gaussianPDFReal 0 1 x + q.eval x * gaussianPDFReal 0 1 x) :=
      hp.add hq
    simpa [Polynomial.eval_add, add_mul] using hadd
  | monomial n a =>
    simpa [Polynomial.eval_monomial, mul_assoc] using (integrable_pow_gaussianPDFReal n).const_mul a

lemma integrable_poly_gaussianReal (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine (integrable_poly_mul_gaussianPDFReal P).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ x), mul_comm]

lemma tendsto_pow_mul_gaussianPDFReal_atTop (k : ℕ) :
    Filter.Tendsto (fun x : ℝ => x ^ k * rexp (-(1 / 2 : ℝ) * x ^ 2)) Filter.atTop (nhds 0) := by
  have h_isLittleO := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num) (k : ℝ)
  have h_exp : Filter.Tendsto (fun x : ℝ => rexp (-(1 / 2 : ℝ) * x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have htop := h_isLittleO.tendsto_zero_of_tendsto h_exp
  refine htop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with x _
  simp only [Real.rpow_natCast]

lemma tendsto_pow_mul_gaussianPDFReal_atBot (k : ℕ) :
    Filter.Tendsto (fun x : ℝ => x ^ k * rexp (-(1 / 2 : ℝ) * x ^ 2)) Filter.atBot (nhds 0) := by
  have htop := (tendsto_pow_mul_gaussianPDFReal_atTop k).comp Filter.tendsto_neg_atBot_atTop
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine htop.congr' ?_
  filter_upwards [Filter.eventually_le_atBot 0] with x hx
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _), neg_sq]
  rw [abs_of_nonpos hx]

lemma tendsto_poly_mul_gaussianPDFReal_atTop (P : ℝ[X]) :
    Filter.Tendsto (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 x) Filter.atTop (nhds 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd := hp.add hq
    simpa [eval_add, add_mul] using hadd
  | monomial n a =>
    have : (fun x : ℝ => (monomial n a).eval x * gaussianPDFReal 0 1 x) =
        fun x => (a * (√(2 * π))⁻¹) * (x ^ n * rexp (-(1 / 2 : ℝ) * x ^ 2)) := by
      ext x; rw [eval_monomial, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
    rw [this]
    simpa using (tendsto_pow_mul_gaussianPDFReal_atTop n).const_mul (a * (√(2 * π))⁻¹)

lemma tendsto_poly_mul_gaussianPDFReal_atBot (P : ℝ[X]) :
    Filter.Tendsto (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 x) Filter.atBot (nhds 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd := hp.add hq
    simpa [eval_add, add_mul] using hadd
  | monomial n a =>
    have : (fun x : ℝ => (monomial n a).eval x * gaussianPDFReal 0 1 x) =
        fun x => (a * (√(2 * π))⁻¹) * (x ^ n * rexp (-(1 / 2 : ℝ) * x ^ 2)) := by
      ext x; rw [eval_monomial, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
    rw [this]
    simpa using (tendsto_pow_mul_gaussianPDFReal_atBot n).const_mul (a * (√(2 * π))⁻¹)

lemma integral_poly_sub_deriv_gaussianReal (P : ℝ[X]) :
    ∫ x, (x * P.eval x - (derivative P).eval x) ∂gaussianReal 0 1 = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let F : ℝ → ℝ := fun x => -(P.eval x * gaussianPDFReal 0 1 x)
  have hderiv : ∀ x : ℝ, HasDerivAt F ((x * P.eval x - (derivative P).eval x) * gaussianPDFReal 0 1 x) x := by
    intro x
    have hp : HasDerivAt (fun y => P.eval y) ((derivative P).eval x) x := P.hasDerivAt x
    have hg : HasDerivAt (fun y => gaussianPDFReal 0 1 y) (-x * gaussianPDFReal 0 1 x) x := by
      simp_rw [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      have hsub : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
        refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_
        ring
      refine (hsub.exp.const_mul (√(2 * π))⁻¹).congr_deriv ?_
      ring
    exact ((hp.mul hg).neg).congr_deriv (by ring)
  have hint : Integrable (fun x => (x * P.eval x - (derivative P).eval x) * gaussianPDFReal 0 1 x) := by
    have h1 := integrable_poly_mul_gaussianPDFReal (X * P - derivative P)
    simpa [eval_sub, eval_mul, eval_X] using h1
  have htend_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using (tendsto_poly_mul_gaussianPDFReal_atTop P).neg
  have htend_bot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    simpa [F] using (tendsto_poly_mul_gaussianPDFReal_atBot P).neg
  have hmain := integral_of_hasDerivAt_of_tendsto hderiv hint htend_bot htend_top
  simpa [smul_eq_mul, mul_comm] using hmain

lemma integral_hermite_mul_poly (m : ℕ) (Q : ℝ[X]) :
    ∫ x, ((Polynomial.hermite m).map (Int.castRingHom ℝ)).eval x * Q.eval x ∂gaussianReal 0 1 =
      ∫ x, (derivative^[m] Q).eval x ∂gaussianReal 0 1 := by
  induction m generalizing Q with
  | zero => simp
  | succ m ih =>
    let Hm : ℝ[X] := (Polynomial.hermite m).map (Int.castRingHom ℝ)
    have hstep : ∫ x, (x * Hm.eval x - (derivative Hm).eval x) * Q.eval x -
        Hm.eval x * (derivative Q).eval x ∂gaussianReal 0 1 = 0 := by
      have := integral_poly_sub_deriv_gaussianReal (Hm * Q)
      convert this using 2
      ext x
      simp only [eval_mul, derivative_mul, eval_add]
      ring
    have hint1 : Integrable (fun x => (x * Hm.eval x - (derivative Hm).eval x) * Q.eval x) (gaussianReal 0 1) := by
      have := integrable_poly_gaussianReal ((X * Hm - derivative Hm) * Q)
      simpa [eval_mul, eval_sub, eval_X] using this
    have hint2 : Integrable (fun x => Hm.eval x * (derivative Q).eval x) (gaussianReal 0 1) := by
      have := integrable_poly_gaussianReal (Hm * derivative Q)
      simpa [eval_mul] using this
    rw [integral_sub hint1 hint2, sub_eq_zero] at hstep
    have hsucc : (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ) = X * Hm - derivative Hm := by
      rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.derivative_map]
    simp_rw [hsucc, eval_sub, eval_mul, eval_X]
    rw [hstep, ih (derivative Q), Function.iterate_succ_apply]

lemma hermiteFn_l2_norm (m : ℕ) :
    ∫ x, (hermiteFn m x) ^ 2 ∂gaussianReal 0 1 = 1 := by
  let Hm : ℝ[X] := (Polynomial.hermite m).map (Int.castRingHom ℝ)
  have hmonic : Hm.Monic := (Polynomial.hermite_monic m).map (Int.castRingHom ℝ)
  have hnatDeg : Hm.natDegree = m := by
    rw [Polynomial.Monic.natDegree_map (Polynomial.hermite_monic m), Polynomial.natDegree_hermite]
  have hderiv_deg : (derivative^[m] Hm).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative Hm m).trans (by omega))
  have hderiv : derivative^[m] Hm = C ((m.factorial : ℕ) : ℝ) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hderiv_deg, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    have hc : Hm.coeff m = 1 := by
      rw [← hnatDeg]; exact hmonic.leadingCoeff
    simp [hc]
  have hint : ∫ x, Hm.eval x * Hm.eval x ∂gaussianReal 0 1 = (m.factorial : ℝ) := by
    rw [integral_hermite_mul_poly, hderiv]
    simp
  have h_eq : (fun x => (hermiteFn m x) ^ 2) = fun x => (m.factorial : ℝ)⁻¹ * (Hm.eval x * Hm.eval x) := by
    ext x
    simp only [hermiteFn, Hm]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [h_eq, integral_const_mul, hint, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

end HermiteHelpers

section HermiteTail

lemma abs_pow_two_mul (k : ℕ) (x : ℝ) : |x| ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, sq_abs, ← pow_mul]

lemma gaussianReal_pow_even (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) ∂gaussianReal 0 1 = ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := integral_poly_sub_deriv_gaussianReal (X ^ (2 * j + 1))
    have h_eq : (fun x : ℝ => x * (X ^ (2 * j + 1)).eval x - (derivative (X ^ (2 * j + 1))).eval x) =
        fun x => x ^ (2 * (j + 1)) - ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j) := by
      ext x
      simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C]
      have hsub : 2 * j + 1 - 1 = 2 * j := by omega
      rw [hsub]
      ring
    rw [h_eq] at hstep
    have hi1 : Integrable (fun x : ℝ => x ^ (2 * (j + 1))) (gaussianReal 0 1) := by
      simpa using integrable_poly_gaussianReal (X ^ (2 * (j + 1)))
    have hi2 : Integrable (fun x : ℝ => ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) (gaussianReal 0 1) := by
      refine (integrable_poly_gaussianReal (C ((2 * j + 1 : ℕ) : ℝ) * X ^ (2 * j))).congr (ae_of_all _ fun x => ?_)
      simp
    rw [integral_sub hi1 hi2, integral_const_mul, sub_eq_zero] at hstep
    rw [hstep, ih]
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub]
    cases j with
    | zero => norm_num
    | succ j =>
      have hsub' : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have hsub'' : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [hsub', hsub'', Nat.doubleFactorial_add_two]
      push_cast
      ring

lemma gaussianReal_abs_pow_even (j : ℕ) :
    ∫ x : ℝ, |x| ^ (2 * j) ∂gaussianReal 0 1 = ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) := by
  have hpow : (fun x : ℝ => |x| ^ (2 * j)) = fun x => x ^ (2 * j) := by
    ext x; exact abs_pow_two_mul j x
  rw [hpow]
  exact gaussianReal_pow_even j

lemma doubleFactorial_sq_le_factorial_nat (j : ℕ) :
    (Nat.doubleFactorial (2 * j - 1)) ^ 2 ≤ (2 * j).factorial := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [h1]
    cases j with
    | zero => norm_num
    | succ j =>
      have h2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [h2] at ih
      have h3 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [h3, Nat.doubleFactorial_add_two]
      have h4 : 2 * (j + 1 + 1) = (2 * j + 2) + 2 := by omega
      have hfac : (2 * (j + 1 + 1)).factorial =
          (2 * j + 4) * (2 * j + 3) * (2 * (j + 1)).factorial := by
        rw [h4, Nat.factorial_succ, Nat.factorial_succ]
        have : 2 * j + 2 = 2 * (j + 1) := by ring
        rw [this]; ring
      rw [hfac]
      have hsq : ((2 * j + 1 + 2) * Nat.doubleFactorial (2 * j + 1)) ^ 2 =
          (2 * j + 3) * (2 * j + 3) * (Nat.doubleFactorial (2 * j + 1)) ^ 2 := by ring
      rw [hsq]
      nlinarith

lemma doubleFactorial_sq_le_factorial (j : ℕ) :
    ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) ^ 2 ≤ ((2 * j).factorial : ℝ) := by
  exact_mod_cast doubleFactorial_sq_le_factorial_nat j

lemma gaussianReal_abs_pow_le_sqrt_factorial (m : ℕ) :
    ∫ x : ℝ, |x| ^ m ∂gaussianReal 0 1 ≤ √(m.factorial : ℝ) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [gaussianReal_abs_pow_even j]
    exact Real.le_sqrt_of_sq_le (doubleFactorial_sq_le_factorial j)
  · have hint : Integrable (fun x : ℝ => |x| ^ (2 * j + 1)) (gaussianReal 0 1) := by
      have hi : Integrable (fun x : ℝ => (1 : ℝ) + x ^ (2 * j + 2)) (gaussianReal 0 1) :=
        (integrable_poly_gaussianReal (1 + X ^ (2 * j + 2))).congr (ae_of_all _ fun x => by simp)
      refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      have h_ev : x ^ (2 * j + 2) = |x| ^ (2 * (j + 1)) := by
        rw [show 2 * j + 2 = 2 * (j + 1) from by ring, abs_pow_two_mul]
      rw [h_ev]
      rcases le_or_gt |x| 1 with hx | hx
      · linarith [pow_le_one₀ (abs_nonneg x) hx (n := 2 * j + 1), pow_nonneg (abs_nonneg x) (2 * (j + 1))]
      · have hle : |x| ^ (2 * j + 1) ≤ |x| ^ (2 * (j + 1)) := pow_le_pow_right₀ hx.le (by omega)
        linarith
    have h_ineq : ∀ x : ℝ, 2 * √(2 * j + 1 : ℝ) * |x| ^ (2 * j + 1) ≤
        (2 * j + 1 : ℝ) * |x| ^ (2 * j) + |x| ^ (2 * (j + 1)) := by
      intro x
      have hsq := sq_nonneg (√(2 * j + 1 : ℝ) * |x| ^ j - |x| ^ (j + 1))
      have hr : (√(2 * j + 1 : ℝ)) ^ 2 = (2 * j + 1 : ℝ) := Real.sq_sqrt (by positivity)
      have h2j : |x| ^ (2 * j + 1) = |x| ^ j * |x| ^ (j + 1) := by ring
      have h2j0 : |x| ^ (2 * j) = (|x| ^ j) ^ 2 := by ring
      have h2j2 : |x| ^ (2 * (j + 1)) = (|x| ^ (j + 1)) ^ 2 := by ring
      have hsq2 : (2 * j + 1 : ℝ) * (|x| ^ j) ^ 2 + (|x| ^ (j + 1)) ^ 2 -
          2 * √(2 * j + 1 : ℝ) * (|x| ^ j * |x| ^ (j + 1)) =
          (√(2 * j + 1 : ℝ) * |x| ^ j - |x| ^ (j + 1)) ^ 2 := by
        linear_combination -(hr * (|x| ^ j) ^ 2)
      rw [h2j, h2j0, h2j2]
      linarith [hsq, hsq2]
    have hi_even : Integrable (fun x : ℝ => (2 * j + 1 : ℝ) * |x| ^ (2 * j) + |x| ^ (2 * (j + 1)))
        (gaussianReal 0 1) := by
      have h1 := (integrable_poly_gaussianReal (C (2 * j + 1 : ℝ) * X ^ (2 * j))).add
        (integrable_poly_gaussianReal (X ^ (2 * (j + 1))))
      refine h1.congr (ae_of_all _ fun x => ?_)
      simp [← abs_pow_two_mul]
    have h_int_le := integral_mono (hint.const_mul _) hi_even h_ineq
    rw [integral_const_mul, integral_add] at h_int_le
    · rw [integral_const_mul, gaussianReal_abs_pow_even j, gaussianReal_abs_pow_even (j + 1)] at h_int_le
      have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [hsub] at h_int_le
      have h_rhs : (2 * j + 1 : ℝ) * ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) +
          ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) =
          2 * ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) := by
        cases j with
        | zero => norm_num
        | succ j =>
          have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
          rw [h1, h2, Nat.doubleFactorial_add_two]
          push_cast; ring
      rw [h_rhs] at h_int_le
      have hpos : 0 < √(2 * j + 1 : ℝ) := by positivity
      have hle : ∫ x : ℝ, |x| ^ (2 * j + 1) ∂gaussianReal 0 1 ≤
          ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) / √(2 * j + 1 : ℝ) := by
        nlinarith [div_mul_cancel₀ ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) hpos.ne']
      refine hle.trans ?_
      rw [div_le_iff₀ hpos, ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      have hdf : ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) ≤
          (2 * j + 1 : ℝ) * ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) := by
        cases j with
        | zero => norm_num
        | succ j =>
          have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
          rw [h1, h2, Nat.doubleFactorial_add_two]
          push_cast; linarith
      have h2j_sq := doubleFactorial_sq_le_factorial j
      have hfac : ((2 * j + 1).factorial : ℝ) = (2 * j + 1 : ℝ) * ((2 * j).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have h_df_sq : ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℝ) ^ 2 ≤
          ((2 * j + 1 : ℝ) * ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdf 2
      nlinarith [sq_nonneg (2 * j + 1 : ℝ)]
    · refine (integrable_poly_gaussianReal (C (2 * j + 1 : ℝ) * X ^ (2 * j))).congr (ae_of_all _ fun x => ?_)
      simp [← abs_pow_two_mul]
    · refine (integrable_poly_gaussianReal (X ^ (2 * (j + 1)))).congr (ae_of_all _ fun x => ?_)
      simp [← abs_pow_two_mul]

lemma complex_deriv_gaussian_eq_integral (m : ℕ) (x : ℝ) :
    Complex.ofReal (deriv^[m] (fun y : ℝ => rexp (-(y ^ 2 / 2))) x) =
      ∫ t : ℝ, (I * (t : ℂ)) ^ m * cexp (I * (x : ℂ) * (t : ℂ)) ∂gaussianReal 0 1 := by
  induction m generalizing x with
  | zero =>
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) x
    rw [charFun_apply_real] at hcf
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, ofReal_zero, mul_zero,
      NNReal.coe_one, ofReal_one, zero_mul, zero_sub] at hcf ⊢
    have hexp : Complex.ofReal (rexp (-(x ^ 2 / 2))) = cexp (-(↑x ^ 2 / 2)) := by
      rw [Complex.ofReal_exp]; push_cast; ring_nf
    rw [hexp, ← hcf]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ring_nf
  | succ m ih =>
    let F : ℝ → ℝ → ℂ := fun y t => (I * (t : ℂ)) ^ m * cexp (I * (y : ℂ) * (t : ℂ))
    let F' : ℝ → ℝ → ℂ := fun y t => (I * (t : ℂ)) ^ (m + 1) * cexp (I * (y : ℂ) * (t : ℂ))
    let bound : ℝ → ℝ := fun t => |t| ^ (m + 1)
    have hbound_int : Integrable bound (gaussianReal 0 1) := by
      have hi : Integrable (fun t : ℝ => (1 : ℝ) + t ^ (2 * (m + 1))) (gaussianReal 0 1) :=
        (integrable_poly_gaussianReal (1 + X ^ (2 * (m + 1)))).congr (ae_of_all _ fun t => by simp)
      refine hi.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      have h_ev : t ^ (2 * (m + 1)) = |t| ^ (2 * (m + 1)) := (abs_pow_two_mul (m + 1) t).symm
      rw [h_ev]
      rcases le_or_gt |t| 1 with ht | ht
      · linarith [pow_le_one₀ (abs_nonneg t) ht (n := m + 1), pow_nonneg (abs_nonneg t) (2 * (m + 1))]
      · have hle : |t| ^ (m + 1) ≤ |t| ^ (2 * (m + 1)) := pow_le_pow_right₀ ht.le (by omega)
        linarith
    have hF_meas : ∀ y : ℝ, AEStronglyMeasurable (F y) (gaussianReal 0 1) := by
      intro y; exact Continuous.aestronglyMeasurable (by fun_prop)
    have hF_int : Integrable (F x) (gaussianReal 0 1) := by
      have hi : Integrable (fun t : ℝ => (1 : ℝ) + t ^ (2 * m)) (gaussianReal 0 1) :=
        (integrable_poly_gaussianReal (1 + X ^ (2 * m))).congr (ae_of_all _ fun t => by simp)
      refine hi.mono' (hF_meas x) (ae_of_all _ fun t => ?_)
      simp only [F, norm_mul, norm_pow, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcexp : ‖cexp (I * ↑x * ↑t)‖ = 1 := by
        have h_eq : I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * I := by push_cast; ring
        rw [h_eq, Complex.norm_exp_ofReal_mul_I]
      rw [hcexp, mul_one]
      have h_ev : t ^ (2 * m) = |t| ^ (2 * m) := (abs_pow_two_mul m t).symm
      rw [h_ev]
      rcases le_or_gt |t| 1 with ht | ht
      · linarith [pow_le_one₀ (abs_nonneg t) ht (n := m), pow_nonneg (abs_nonneg t) (2 * m)]
      · have hle : |t| ^ m ≤ |t| ^ (2 * m) := pow_le_pow_right₀ ht.le (by omega)
        linarith
    have h_diff : ∀ t : ℝ, ∀ y : ℝ, HasDerivAt (fun z => F z t) (F' y t) y := by
      intro t y
      have harg : HasDerivAt (fun z : ℝ => I * (z : ℂ) * (t : ℂ)) (I * (t : ℂ)) y := by
        have h1 : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) y := Complex.ofRealCLM.hasDerivAt
        refine ((h1.const_mul I).mul_const (t : ℂ)).congr_deriv ?_
        ring
      refine (harg.cexp.const_mul ((I * (t : ℂ)) ^ m)).congr_deriv ?_
      simp only [F', pow_succ]; ring
    have h_bound : ∀ t : ℝ, ∀ y : ℝ, ‖F' y t‖ ≤ bound t := by
      intro t y
      have h_eq : I * (y : ℂ) * (t : ℂ) = ((y * t : ℝ) : ℂ) * I := by push_cast; ring
      simp only [F', bound, norm_mul, norm_pow, norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, h_eq, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      Filter.univ_mem (Filter.Eventually.of_forall hF_meas) hF_int (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t y _ => h_bound t y) hbound_int (ae_of_all _ fun t y _ => h_diff t y)
    have hfun : (fun y : ℝ => Complex.ofReal (deriv^[m] (fun z : ℝ => rexp (-(z ^ 2 / 2))) y)) =
        fun y : ℝ => ∫ t : ℝ, F y t ∂gaussianReal 0 1 := funext ih
    have h_real_diff : DifferentiableAt ℝ (deriv^[m] (fun z : ℝ => rexp (-(z ^ 2 / 2)))) x := by
      have hg : ∀ z, deriv^[m] (fun w : ℝ => rexp (-(w ^ 2 / 2))) z =
          (-1 : ℝ) ^ m * aeval z (Polynomial.hermite m) * rexp (-(z ^ 2 / 2)) :=
        Polynomial.deriv_gaussian_eq_hermite_mul_gaussian m
      rw [funext hg]
      exact ((Polynomial.differentiable_aeval _).const_mul _).mul (Differentiable.exp (by fun_prop)) |>.differentiableAt
    have h_complex_deriv : HasDerivAt (fun y : ℝ => Complex.ofReal (deriv^[m] (fun z : ℝ => rexp (-(z ^ 2 / 2))) y))
        (Complex.ofReal (deriv^[m + 1] (fun z : ℝ => rexp (-(z ^ 2 / 2))) x)) x := by
      rw [Function.iterate_succ_apply']
      exact (h_real_diff.hasDerivAt).ofReal_comp
    have h_eq_deriv : HasDerivAt (fun y : ℝ => ∫ t : ℝ, F y t ∂gaussianReal 0 1)
        (∫ t : ℝ, F' x t ∂gaussianReal 0 1) x := hderiv_int.2
    rw [← hfun] at h_eq_deriv
    exact h_complex_deriv.unique h_eq_deriv

lemma hermiteFn_mul_exp_abs_le_one (m : ℕ) (x : ℝ) :
    |hermiteFn m x * rexp (-(x ^ 2 / 2))| ≤ 1 := by
  have h1 : aeval x (Polynomial.hermite m) * rexp (-(x ^ 2 / 2)) =
      (-1 : ℝ) ^ m * deriv^[m] (fun y : ℝ => rexp (-(y ^ 2 / 2))) x := by
    rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have h_aeval : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).eval x = aeval x (Polynomial.hermite m) := by
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hermiteFn, div_mul_eq_mul_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    h_aeval, h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hnorm : |deriv^[m] (fun y : ℝ => rexp (-(y ^ 2 / 2))) x| =
      ‖Complex.ofReal (deriv^[m] (fun y : ℝ => rexp (-(y ^ 2 / 2))) x)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, complex_deriv_gaussian_eq_integral]
  have hle : ‖∫ t : ℝ, (I * (t : ℂ)) ^ m * cexp (I * (x : ℂ) * (t : ℂ)) ∂gaussianReal 0 1‖ ≤
      ∫ t : ℝ, ‖(I * (t : ℂ)) ^ m * cexp (I * (x : ℂ) * (t : ℂ))‖ ∂gaussianReal 0 1 :=
    norm_integral_le_integral_norm _
  have hnorm_integrand : ∀ t : ℝ, ‖(I * (t : ℂ)) ^ m * cexp (I * (x : ℂ) * (t : ℂ))‖ = |t| ^ m := by
    intro t
    have h_eq : I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, h_eq,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm_integrand] at hle
  rw [div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m)))]
  exact hle.trans (gaussianReal_abs_pow_le_sqrt_factorial m)

lemma hermiteFn_integrable (m : ℕ) :
    Integrable (fun x : ℝ => hermiteFn m x) (gaussianReal 0 1) := by
  have h_eq : (fun x : ℝ => hermiteFn m x) =
      fun x => (C (√(m.factorial : ℝ))⁻¹ * ((Polynomial.hermite m).map (Int.castRingHom ℝ))).eval x := by
    ext x
    simp only [hermiteFn, eval_mul, eval_C]
    ring
  rw [h_eq]
  exact integrable_poly_gaussianReal _

lemma hermiteFn_sq_integrable (m : ℕ) :
    Integrable (fun x : ℝ => (hermiteFn m x) ^ 2) (gaussianReal 0 1) := by
  have h_eq : (fun x : ℝ => (hermiteFn m x) ^ 2) =
      fun x => ((C (√(m.factorial : ℝ))⁻¹ * ((Polynomial.hermite m).map (Int.castRingHom ℝ))) ^ 2).eval x := by
    ext x
    simp only [hermiteFn, eval_pow, eval_mul, eval_C]
    ring
  rw [h_eq]
  exact integrable_poly_gaussianReal _

lemma integral_abs_hermiteFn_le_one (m : ℕ) :
    ∫ x : ℝ, |hermiteFn m x| ∂gaussianReal 0 1 ≤ 1 := by
  have hi : Integrable (fun x : ℝ => (1 / 2 : ℝ) * (hermiteFn m x) ^ 2 + 1 / 2) (gaussianReal 0 1) :=
    ((hermiteFn_sq_integrable m).const_mul (1 / 2)).add (integrable_const (1 / 2))
  have hle : ∀ x : ℝ, |hermiteFn m x| ≤ (1 / 2 : ℝ) * (hermiteFn m x) ^ 2 + 1 / 2 := by
    intro x
    have hsq := sq_nonneg (|hermiteFn m x| - 1)
    have hsq2 : |hermiteFn m x| ^ 2 = (hermiteFn m x) ^ 2 := sq_abs _
    nlinarith
  have h_int := integral_mono (hermiteFn_integrable m).abs hi hle
  rw [integral_add ((hermiteFn_sq_integrable m).const_mul _) (integrable_const _),
    integral_const_mul, hermiteFn_l2_norm m, integral_const, probReal_univ, smul_eq_mul] at h_int
  linarith

lemma hermiteFn_interval_integral_bound (m : ℕ) (a b : ℝ) (hab : a ≤ b) :
    |∫ y in Set.Ico a b, hermiteFn (m + 1) y ∂gaussianReal 0 1| ≤ 2 / √(m + 1 : ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Ico,
    integral_Ico_eq_integral_Ioc]
  have h_integrand : (fun y : ℝ => (gaussianPDF 0 1 y).toReal • hermiteFn (m + 1) y) =
      fun y => (√(2 * π))⁻¹ * (hermiteFn (m + 1) y * rexp (-(y ^ 2 / 2))) := by
    ext y
    rw [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ y),
      gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  rw [h_integrand, integral_const_mul, ← intervalIntegral.integral_of_le hab]
  let g : ℝ → ℝ := fun z => rexp (-(z ^ 2 / 2))
  let F : ℝ → ℝ := fun z => -(√(m + 1 : ℝ))⁻¹ * (hermiteFn m z * g z)
  have hg_diff : ∀ y : ℝ, HasDerivAt (deriv^[m] g) (deriv^[m + 1] g y) y := by
    intro y
    have hg : deriv^[m] g = fun w : ℝ => (-1 : ℝ) ^ m * aeval w (Polynomial.hermite m) * g w :=
      funext (Polynomial.deriv_gaussian_eq_hermite_mul_gaussian m)
    have hdiff : DifferentiableAt ℝ (deriv^[m] g) y := by
      rw [hg]
      exact (((Polynomial.differentiable_aeval _).const_mul _).mul
        (Differentiable.exp (by fun_prop))).differentiableAt
    rw [Function.iterate_succ_apply']
    exact hdiff.hasDerivAt
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (hermiteFn (m + 1) y * g y) y := by
    intro y
    have hhm : (fun z : ℝ => hermiteFn m z * g z) =
        fun z => ((-1 : ℝ) ^ m / √(m.factorial : ℝ)) * (deriv^[m] g z) := by
      ext z
      have h_aeval : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).eval z =
          aeval z (Polynomial.hermite m) := by
        simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have h1 : aeval z (Polynomial.hermite m) * g z = (-1 : ℝ) ^ m * deriv^[m] g z := by
        dsimp only [g]
        rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hermiteFn, div_mul_eq_mul_div, h_aeval, h1]
      ring
    have hF_eq : F = fun z => (-(√(m + 1 : ℝ))⁻¹ * ((-1 : ℝ) ^ m / √(m.factorial : ℝ))) * deriv^[m] g z := by
      ext z; simp only [F]; rw [congrFun hhm z]; ring
    rw [hF_eq]
    refine ((hg_diff y).const_mul _).congr_deriv ?_
    rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian (m + 1)]
    have h_aeval1 : ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)).eval y =
        aeval y (Polynomial.hermite (m + 1)) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hermiteFn, h_aeval1]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 from by ring, pow_add, pow_mul]
      simp
    have hsqrt : √((m + 1).factorial : ℝ) = √(m + 1 : ℝ) * √(m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast
      rw [Real.sqrt_mul (by positivity)]
    rw [hsqrt]
    calc (-(√(m + 1 : ℝ))⁻¹ * ((-1 : ℝ) ^ m / √(m.factorial : ℝ))) *
          ((-1 : ℝ) ^ (m + 1) * aeval y (Polynomial.hermite (m + 1)) * g y)
        = (-( (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1))) *
            (aeval y (Polynomial.hermite (m + 1)) / (√(m + 1 : ℝ) * √(m.factorial : ℝ)) * g y) := by ring
      _ = aeval y (Polynomial.hermite (m + 1)) / (√(m + 1 : ℝ) * √(m.factorial : ℝ)) * g y := by
          rw [hsign]; ring
  have hcont : Continuous (fun y : ℝ => hermiteFn (m + 1) y * g y) := by
    simp only [hermiteFn, g]
    exact ((Polynomial.continuous _).div_const _).mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF_deriv y)
    (hcont.intervalIntegrable a b)]
  have h_inv_le : (√(2 * π))⁻¹ ≤ 1 := by
    have h3 : (1 : ℝ) ≤ √(2 * π) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    exact inv_le_one_of_one_le₀ h3
  have hFa : |hermiteFn m a * g a| ≤ 1 := hermiteFn_mul_exp_abs_le_one m a
  have hFb : |hermiteFn m b * g b| ≤ 1 := hermiteFn_mul_exp_abs_le_one m b
  have hsub_le : |F b - F a| ≤ 2 / √(m + 1 : ℝ) := by
    have hFeq : F b - F a = (√(m + 1 : ℝ))⁻¹ * (hermiteFn m a * g a - hermiteFn m b * g b) := by
      simp only [F]; ring
    rw [hFeq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    calc |hermiteFn m a * g a - hermiteFn m b * g b|
        ≤ |hermiteFn m a * g a| + |hermiteFn m b * g b| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hFa hFb
      _ = 2 := by norm_num
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (√(2 * π))⁻¹ * |F b - F a|
      ≤ 1 * |F b - F a| := mul_le_mul_of_nonneg_right h_inv_le (abs_nonneg _)
    _ = |F b - F a| := one_mul _
    _ ≤ 2 / √(m + 1 : ℝ) := hsub_le

lemma normalLaw_compl_box_le (n M : ℕ) (hM : 0 < M) :
    (normalLaw n).real (Set.pi Set.univ (fun _ : Fin n => Set.Ico (-(M : ℝ)) (M : ℝ)))ᶜ ≤
      (n : ℝ) / (M : ℝ) ^ 2 := by
  letI : IsProbabilityMeasure (normalLaw n) := by rw [normalLaw]; infer_instance
  let box : Set (Point n) := Set.pi Set.univ (fun _ : Fin n => Set.Ico (-(M : ℝ)) (M : ℝ))
  have hsub : boxᶜ ⊆ ⋃ i : Fin n, {x : Point n | (M : ℝ) ≤ |x i|} := by
    intro x hx
    simp only [box, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ico,
      forall_true_left, not_forall, not_and, not_lt] at hx
    rcases hx with ⟨i, hi⟩
    rw [Set.mem_iUnion]
    refine ⟨i, ?_⟩
    by_cases h1 : -(M : ℝ) ≤ x i
    · exact le_trans (hi h1) (le_abs_self _)
    · have h2 : (M : ℝ) ≤ -x i := by linarith
      exact le_trans h2 (neg_le_abs _)
  have h_real_1d : (gaussianReal 0 1).real {t : ℝ | (M : ℝ) ≤ |t|} ≤ 1 / (M : ℝ) ^ 2 := by
    have hset : {t : ℝ | (M : ℝ) ≤ |t|} = {t : ℝ | (M : ℝ) ^ 2 ≤ t ^ 2} := by
      ext t
      simp only [Set.mem_setOf_eq]
      rw [← sq_abs t]
      constructor
      · intro h; exact pow_le_pow_left₀ (Nat.cast_nonneg M) h 2
      · intro h
        by_contra hlt
        push_neg at hlt
        have hlt2 : |t| ^ 2 < (M : ℝ) ^ 2 := by nlinarith [abs_nonneg t]
        linarith
    rw [hset]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
      (ae_of_all _ fun t => sq_nonneg t)
      ((integrable_poly_gaussianReal (X ^ 2)).congr (ae_of_all _ fun t => by simp)) ((M : ℝ) ^ 2)
    have hint : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using gaussianReal_pow_even 1
    rw [hint] at hmarkov
    have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hMpos, mul_comm]
    exact hmarkov
  have h_real_coord : ∀ i : Fin n,
      (normalLaw n).real {x : Point n | (M : ℝ) ≤ |x i|} ≤ 1 / (M : ℝ) ^ 2 := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => (gaussianReal 0 1)) i
    have hmeas_set : MeasurableSet {t : ℝ | (M : ℝ) ≤ |t|} :=
      measurableSet_le measurable_const (continuous_abs.measurable)
    have heq : {x : Point n | (M : ℝ) ≤ |x i|} = (fun x : Point n => x i) ⁻¹' {t : ℝ | (M : ℝ) ≤ |t|} := rfl
    rw [heq, normalLaw, MeasureTheory.measureReal_def, hmp.measure_preimage hmeas_set.nullMeasurableSet,
      ← MeasureTheory.measureReal_def]
    exact h_real_1d
  have h_union : (normalLaw n).real boxᶜ ≤ ∑ i : Fin n, (normalLaw n).real {x : Point n | (M : ℝ) ≤ |x i|} := by
    have h_enn : (normalLaw n) boxᶜ ≤ ∑ i : Fin n, (normalLaw n) {x : Point n | (M : ℝ) ≤ |x i|} :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le (normalLaw n) _)
    rw [MeasureTheory.measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) h_enn).trans ?_
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp_rw [← MeasureTheory.measureReal_def]
    rfl
  calc (normalLaw n).real boxᶜ
      ≤ ∑ _i : Fin n, (1 / (M : ℝ) ^ 2) := h_union.trans (Finset.sum_le_sum fun i _ => h_real_coord i)
    _ = (n : ℝ) / (M : ℝ) ^ 2 := by simp [div_eq_mul_inv]

lemma hermite_tail_bound (n P : ℕ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ) :
    ∃ D : ℕ, ∀ f : Point n → Bool, Measurable f → cells P f →
      ∀ v : Index n, (∃ i, D < v i) → |EfficientQHT.coeff (signed f) v| < τ := by
  letI : IsProbabilityMeasure (normalLaw n) := by rw [normalLaw]; infer_instance
  let M : ℕ := Nat.ceil (√(4 * (n : ℝ) / τ ^ 2)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_sq : 4 * (n : ℝ) / τ ^ 2 ≤ (M : ℝ) ^ 2 := by
    have h1 : √(4 * (n : ℝ) / τ ^ 2) ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (√(4 * (n : ℝ) / τ ^ 2))
      have hcast : (Nat.ceil (√(4 * (n : ℝ) / τ ^ 2)) : ℝ) ≤ (M : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]; linarith
      exact hc.trans hcast
    calc 4 * (n : ℝ) / τ ^ 2 = (√(4 * (n : ℝ) / τ ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h_compl_meas_le : (normalLaw n).real
      (Set.pi Set.univ (fun _ : Fin n => Set.Ico (-(M : ℝ)) (M : ℝ)))ᶜ ≤ τ ^ 2 / 4 := by
    refine (normalLaw_compl_box_le n M hM_pos).trans ?_
    have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hM2_pos (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hM_sq
    linarith
  let N : ℕ := M * 2 ^ P
  let D : ℕ := Nat.ceil ((8 * (N : ℝ) / τ) ^ 2) + 1
  refine ⟨D, fun f hf hcells v ⟨i₀, hi₀⟩ => ?_⟩
  let box : Set (Point n) := Set.pi Set.univ (fun _ : Fin n => Set.Ico (-(M : ℝ)) (M : ℝ))
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h_prod_int : Integrable (fun x : Point n => ∏ i, hermiteFn (v i) (x i)) (normalLaw n) :=
    Integrable.fintype_prod (fun i => hermiteFn_integrable (v i))
  have h_prod_sq_int : Integrable (fun x : Point n => (∏ i, hermiteFn (v i) (x i)) ^ 2) (normalLaw n) := by
    have h_eq : (fun x : Point n => (∏ i, hermiteFn (v i) (x i)) ^ 2) =
        fun x => ∏ i, (hermiteFn (v i) (x i)) ^ 2 := by
      ext x; rw [Finset.prod_pow]
    rw [h_eq]
    exact Integrable.fintype_prod (fun i => hermiteFn_sq_integrable (v i))
  have h_prod_sq_norm : ∫ x : Point n, (∏ i, hermiteFn (v i) (x i)) ^ 2 ∂normalLaw n = 1 := by
    have h_eq : (fun x : Point n => (∏ i, hermiteFn (v i) (x i)) ^ 2) =
        fun x => ∏ i, (hermiteFn (v i) (x i)) ^ 2 := by
      ext x; rw [Finset.prod_pow]
    have hpi := integral_fintype_prod_eq_prod (fun i (t : ℝ) => hermiteFn (v i) t ^ 2)
      (μ := fun _ : Fin n => gaussianReal 0 1)
    rw [h_eq, normalLaw, hpi]
    simp [hermiteFn_l2_norm]
  have h_signed_meas : Measurable (signed f) := by
    refine Measurable.ite (hf (measurableSet_singleton true)) measurable_const measurable_const
  have h_signed_abs : ∀ x, |signed f x| = 1 := fun x => by
    simp only [signed]; split_ifs <;> norm_num
  have h_g_int : Integrable (fun x : Point n => signed f x * ∏ i, hermiteFn (v i) (x i)) (normalLaw n) := by
    refine h_prod_int.norm.mono'
      (h_signed_meas.aestronglyMeasurable.mul h_prod_int.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, h_signed_abs, one_mul, Real.norm_eq_abs]
  have h_split : EfficientQHT.coeff (signed f) v =
      (∫ x in box, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n) +
      (∫ x in boxᶜ, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n) := by
    rw [EfficientQHT.coeff, integral_add_compl hbox_meas h_g_int]
  have h_tail_compl : |∫ x in boxᶜ, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n| ≤ τ / 2 := by
    have h1 : |∫ x in boxᶜ, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n| ≤
        ∫ x in boxᶜ, |signed f x * ∏ i, hermiteFn (v i) (x i)| ∂normalLaw n :=
      abs_integral_le_integral_abs
    have h2 : (fun x : Point n => |signed f x * ∏ i, hermiteFn (v i) (x i)|) =
        fun x => |∏ i, hermiteFn (v i) (x i)| := by
      ext x; rw [abs_mul, h_signed_abs, one_mul]
    rw [h2] at h1
    have h_amgm : ∀ x : Point n, |∏ i, hermiteFn (v i) (x i)| ≤
        (τ / 4) * (∏ i, hermiteFn (v i) (x i)) ^ 2 + (1 / τ) := by
      intro x
      have hsq := sq_nonneg (√(τ / 4) * |∏ i, hermiteFn (v i) (x i)| - √(1 / τ))
      have hrt1 : (√(τ / 4)) ^ 2 = τ / 4 := Real.sq_sqrt (by positivity)
      have hrt2 : (√(1 / τ)) ^ 2 = 1 / τ := Real.sq_sqrt (by positivity)
      have hrt12 : √(τ / 4) * √(1 / τ) = 1 / 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (τ / 4) * (1 / τ) = (1 / 2 : ℝ) ^ 2 := by field_simp; ring
        rw [this, Real.sqrt_sq (by norm_num)]
      have hsq_abs : |∏ i, hermiteFn (v i) (x i)| ^ 2 = (∏ i, hermiteFn (v i) (x i)) ^ 2 := sq_abs _
      have h_expand : (√(τ / 4) * |∏ i, hermiteFn (v i) (x i)| - √(1 / τ)) ^ 2 =
          (τ / 4) * (∏ i, hermiteFn (v i) (x i)) ^ 2 + (1 / τ) - |∏ i, hermiteFn (v i) (x i)| := by
        calc (√(τ / 4) * |∏ i, hermiteFn (v i) (x i)| - √(1 / τ)) ^ 2
            = (√(τ / 4)) ^ 2 * |∏ i, hermiteFn (v i) (x i)| ^ 2 -
              2 * (√(τ / 4) * √(1 / τ)) * |∏ i, hermiteFn (v i) (x i)| + (√(1 / τ)) ^ 2 := by ring
          _ = (τ / 4) * (∏ i, hermiteFn (v i) (x i)) ^ 2 + (1 / τ) - |∏ i, hermiteFn (v i) (x i)| := by
              rw [hrt1, hrt2, hrt12, hsq_abs]; ring
      linarith
    have hi_rhs : IntegrableOn (fun x : Point n => (τ / 4) * (∏ i, hermiteFn (v i) (x i)) ^ 2 + (1 / τ))
        boxᶜ (normalLaw n) :=
      ((h_prod_sq_int.const_mul (τ / 4)).add (integrable_const (1 / τ))).integrableOn
    have h_int_mono := integral_mono (h_prod_int.abs.integrableOn) hi_rhs h_amgm
    rw [integral_add ((h_prod_sq_int.const_mul (τ / 4)).integrableOn) ((integrable_const _).integrableOn),
      integral_const_mul, setIntegral_const, smul_eq_mul] at h_int_mono
    have h_sq_le : ∫ x in boxᶜ, (∏ i, hermiteFn (v i) (x i)) ^ 2 ∂normalLaw n ≤ 1 := by
      calc ∫ x in boxᶜ, (∏ i, hermiteFn (v i) (x i)) ^ 2 ∂normalLaw n
          ≤ ∫ x, (∏ i, hermiteFn (v i) (x i)) ^ 2 ∂normalLaw n :=
            setIntegral_le_integral h_prod_sq_int (ae_of_all _ fun x => sq_nonneg _)
        _ = 1 := h_prod_sq_norm
    have h_meas_term : (normalLaw n).real boxᶜ * (1 / τ) ≤ (τ ^ 2 / 4) * (1 / τ) :=
      mul_le_mul_of_nonneg_right h_compl_meas_le (by positivity)
    have h_meas_simp : (τ ^ 2 / 4) * (1 / τ) = τ / 4 := by field_simp
    have h_sq_term : (τ / 4) * ∫ x in boxᶜ, (∏ i, hermiteFn (v i) (x i)) ^ 2 ∂normalLaw n ≤ τ / 4 := by
      nlinarith
    linarith
  -- Now bound the integral on box
  let S : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  let K : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => S)
  let I : ℤ → Set ℝ := fun k => Set.Ico ((k : ℝ) / (2 : ℝ) ^ P) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ P)
  let cube : (Fin n → ℤ) → Set (Point n) := fun k => Set.pi Set.univ (fun i => I (k i))
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hI_meas : ∀ k : ℤ, MeasurableSet (I k) := fun _ => measurableSet_Ico
  have hcube_meas : ∀ k : Fin n → ℤ, MeasurableSet (cube k) := fun _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h_1d_cover : Set.Ico (-(M : ℝ)) (M : ℝ) = ⋃ k ∈ S, I k := by
    ext x
    simp only [Set.mem_Ico, Set.mem_iUnion, S, Finset.mem_Ico, I]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨⌊x * (2 : ℝ) ^ P⌋, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [Int.le_floor]
        have hN : ((-(N : ℤ) : ℤ) : ℝ) = -(M : ℝ) * (2 : ℝ) ^ P := by
          simp only [N]; push_cast; ring
        rw [hN]
        exact mul_le_mul_of_nonneg_right hx1 h2P_pos.le
      · rw [Int.floor_lt]
        have hN : ((N : ℤ) : ℝ) = (M : ℝ) * (2 : ℝ) ^ P := by
          simp only [N]; push_cast; ring
        rw [hN]
        exact mul_lt_mul_of_pos_right hx2 h2P_pos
      · rw [div_le_iff₀ h2P_pos]
        exact Int.floor_le _
      · rw [lt_div_iff₀ h2P_pos]
        exact_mod_cast Int.lt_floor_add_one (x * (2 : ℝ) ^ P)
    · rintro ⟨k, ⟨hk1, hk2⟩, hxk1, hxk2⟩
      rw [div_le_iff₀ h2P_pos] at hxk1
      rw [lt_div_iff₀ h2P_pos] at hxk2
      have hk1' : -(M : ℝ) * (2 : ℝ) ^ P ≤ (k : ℝ) := by
        have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk1
        have hN : ((-(N : ℤ) : ℤ) : ℝ) = -(M : ℝ) * (2 : ℝ) ^ P := by
          simp only [N]; push_cast; ring
        linarith
      have hk2' : ((k + 1 : ℤ) : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ P := by
        have h1 : (k + 1 : ℤ) ≤ (N : ℤ) := hk2
        have h2 : ((k + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        have hN : (N : ℝ) = (M : ℝ) * (2 : ℝ) ^ P := by
          simp only [N]; push_cast; ring
        linarith
      constructor <;> nlinarith
  have hI_disj : Set.Pairwise (S : Set ℤ) (fun k₁ k₂ => Disjoint (I k₁) (I k₂)) := by
    intro k₁ _ k₂ _ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hfl : ∀ k, x ∈ I k → ⌊x * (2 : ℝ) ^ P⌋ = k := by
      intro k ⟨ha, hb⟩
      rw [div_le_iff₀ h2P_pos] at ha
      rw [lt_div_iff₀ h2P_pos] at hb
      exact Int.floor_eq_iff.mpr ⟨ha, by exact_mod_cast hb⟩
    exact hne ((hfl k₁ hx₁).symm.trans (hfl k₂ hx₂))
  have hbox_cover : box = ⋃ k ∈ K, cube k := by
    ext x
    simp only [box, cube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iUnion,
      K, Fintype.mem_piFinset]
    constructor
    · intro hx
      have hcoord : ∀ i, ∃ k ∈ S, x i ∈ I k := fun i => by
        have hxi : x i ∈ Set.Ico (-(M : ℝ)) (M : ℝ) := hx i
        rw [h_1d_cover, Set.mem_iUnion₂] at hxi
        rcases hxi with ⟨k, hk, hxk⟩
        exact ⟨k, hk, hxk⟩
      choose k hk using hcoord
      exact ⟨k, fun i => (hk i).1, fun i => (hk i).2⟩
    · rintro ⟨k, hkS, hxk⟩ i
      rw [h_1d_cover, Set.mem_iUnion₂]
      exact ⟨k i, hkS i, hxk i⟩
  have hcube_disj : Set.Pairwise (K : Set (Fin n → ℤ)) (fun k₁ k₂ => Disjoint (cube k₁) (cube k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have hS₁ : k₁ i ∈ S := (Fintype.mem_piFinset.mp hk₁) i
    have hS₂ : k₂ i ∈ S := (Fintype.mem_piFinset.mp hk₂) i
    by_contra hnei
    exact Set.disjoint_left.mp (hI_disj hS₁ hS₂ hnei) (hx₁ i (Set.mem_univ i)) (hx₂ i (Set.mem_univ i))
  have h_box_sum : ∫ x in box, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n =
      ∑ k ∈ K, signed f (fun i => (k i : ℝ) / (2 : ℝ) ^ P) *
        ∏ i : Fin n, ∫ t in I (k i), hermiteFn (v i) t ∂gaussianReal 0 1 := by
    rw [hbox_cover, integral_biUnion_finset K (fun k _ => hcube_meas k) hcube_disj
      (fun k _ => h_g_int.integrableOn)]
    refine Finset.sum_congr rfl fun k _ => ?_
    let c : ℝ := signed f (fun i => (k i : ℝ) / (2 : ℝ) ^ P)
    have h_const : ∫ x in cube k, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n =
        ∫ x in cube k, c * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n := by
      refine setIntegral_congr_fun (hcube_meas k) fun x hx => ?_
      have hf_eq : f x = f (fun i => (k i : ℝ) / (2 : ℝ) ^ P) := by
        refine hcells x (fun i => (k i : ℝ) / (2 : ℝ) ^ P) fun i => ?_
        have hxi := hx i (Set.mem_univ i)
        simp only [I, Set.mem_Ico] at hxi
        rw [div_le_iff₀ h2P_pos] at hxi
        rw [lt_div_iff₀ h2P_pos] at hxi
        have hfl1 : ⌊x i * (2 : ℝ) ^ P⌋ = k i := Int.floor_eq_iff.mpr ⟨hxi.1, by exact_mod_cast hxi.2⟩
        have hfl2 : ⌊((k i : ℝ) / (2 : ℝ) ^ P) * (2 : ℝ) ^ P⌋ = k i := by
          rw [div_mul_cancel₀ _ h2P_pos.ne', Int.floor_intCast]
        exact hfl1.trans hfl2.symm
      simp only [c, signed, hf_eq]
    rw [h_const, integral_const_mul]
    congr 1
    rw [← integral_indicator (hcube_meas k)]
    have h_ind_eq : (fun x : Point n => (cube k).indicator (fun x => ∏ i, hermiteFn (v i) (x i)) x) =
        fun x => ∏ i, (I (k i)).indicator (hermiteFn (v i)) (x i) := by
      ext x
      by_cases hx : x ∈ cube k
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [cube, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
        rcases hx with ⟨i, hi⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [h_ind_eq, normalLaw, integral_fintype_prod_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [integral_indicator (hI_meas (k i))]
  have h_box_bound : |∫ x in box, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n| < τ / 2 := by
    rw [h_box_sum]
    have h1 : |∑ k ∈ K, signed f (fun i => (k i : ℝ) / (2 : ℝ) ^ P) *
          ∏ i : Fin n, ∫ t in I (k i), hermiteFn (v i) t ∂gaussianReal 0 1| ≤
        ∑ k ∈ K, ∏ i : Fin n, |∫ t in I (k i), hermiteFn (v i) t ∂gaussianReal 0 1| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, h_signed_abs, one_mul, Finset.abs_prod]
    have h2 : ∑ k ∈ K, ∏ i : Fin n, |∫ t in I (k i), hermiteFn (v i) t ∂gaussianReal 0 1| =
        ∏ i : Fin n, ∑ j ∈ S, |∫ t in I j, hermiteFn (v i) t ∂gaussianReal 0 1| :=
      Finset.sum_prod_piFinset S (fun i j => |∫ t in I j, hermiteFn (v i) t ∂gaussianReal 0 1|)
    let col : Fin n → ℝ := fun i => ∑ j ∈ S, |∫ t in I j, hermiteFn (v i) t ∂gaussianReal 0 1|
    have hcol_nonneg : ∀ i, 0 ≤ col i := fun i =>
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hcol_le_one : ∀ i, col i ≤ 1 := by
      intro i
      calc col i ≤ ∑ j ∈ S, ∫ t in I j, |hermiteFn (v i) t| ∂gaussianReal 0 1 :=
            Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
        _ = ∫ t in ⋃ j ∈ S, I j, |hermiteFn (v i) t| ∂gaussianReal 0 1 :=
            (integral_biUnion_finset S (fun j _ => hI_meas j) hI_disj
              (fun j _ => (hermiteFn_integrable (v i)).abs.integrableOn)).symm
        _ ≤ ∫ t : ℝ, |hermiteFn (v i) t| ∂gaussianReal 0 1 :=
            setIntegral_le_integral (hermiteFn_integrable (v i)).abs (ae_of_all _ fun _ => abs_nonneg _)
        _ ≤ 1 := integral_abs_hermiteFn_le_one (v i)
    have hprod_le_col : ∏ i : Fin n, col i ≤ col i₀ := by
      have h_erase := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) col (Finset.mem_univ i₀)
      have h_rest_le : ∏ i ∈ Finset.univ.erase i₀, col i ≤ 1 :=
        Finset.prod_le_one (fun i _ => hcol_nonneg i) (fun i _ => hcol_le_one i)
      calc ∏ i : Fin n, col i = col i₀ * ∏ i ∈ Finset.univ.erase i₀, col i := h_erase.symm
        _ ≤ col i₀ * 1 := mul_le_mul_of_nonneg_left h_rest_le (hcol_nonneg i₀)
        _ = col i₀ := mul_one _
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le D) hi₀))
    have hDm : D ≤ m := by omega
    have hcol_i₀ : col i₀ < τ / 2 := by
      have hterm : ∀ j : ℤ, |∫ t in I j, hermiteFn (v i₀) t ∂gaussianReal 0 1| ≤ 2 / √(D + 1 : ℝ) := by
        intro j
        rw [hm]
        have hab : (j : ℝ) / (2 : ℝ) ^ P ≤ ((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ P := by
          gcongr; norm_cast; omega
        have hb := hermiteFn_interval_integral_bound m ((j : ℝ) / (2 : ℝ) ^ P) (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ P) hab
        refine hb.trans ?_
        have hsqrt_le : √(D + 1 : ℝ) ≤ √(m + 1 : ℝ) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast Nat.succ_le_succ hDm
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_le
      have hcard : (S.card : ℝ) = 2 * (N : ℝ) := by
        simp only [S, Int.card_Ico]
        have hsub : (N : ℤ) - (-(N : ℤ)) = ((2 * N : ℕ) : ℤ) := by omega
        rw [hsub, Int.toNat_natCast]
        push_cast; ring
      have hsum_le : col i₀ ≤ (2 * (N : ℝ)) * (2 / √(D + 1 : ℝ)) := by
        calc col i₀ ≤ ∑ _j ∈ S, (2 / √(D + 1 : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
          _ = (S.card : ℝ) * (2 / √(D + 1 : ℝ)) := by simp
          _ = (2 * (N : ℝ)) * (2 / √(D + 1 : ℝ)) := by rw [hcard]
      have hD_big : (8 * (N : ℝ) / τ) ^ 2 < (D + 1 : ℝ) := by
        have hc := Nat.le_ceil ((8 * (N : ℝ) / τ) ^ 2)
        have h1 : (Nat.ceil ((8 * (N : ℝ) / τ) ^ 2) : ℝ) < (D + 1 : ℝ) := by
          simp only [D, Nat.cast_add, Nat.cast_one]; linarith
        exact hc.trans_lt h1
      have hsqrt_D : 8 * (N : ℝ) / τ < √(D + 1 : ℝ) := by
        rw [← Real.sqrt_sq (x := 8 * (N : ℝ) / τ) (by positivity)]
        exact Real.sqrt_lt_sqrt (by positivity) hD_big
      have hN_pos : 0 < (N : ℝ) := by positivity
      have h_final : (2 * (N : ℝ)) * (2 / √(D + 1 : ℝ)) < τ / 2 := by
        have h1 : 4 * (N : ℝ) / √(D + 1 : ℝ) < 4 * (N : ℝ) / (8 * (N : ℝ) / τ) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hsqrt_D
        have h2 : 4 * (N : ℝ) / (8 * (N : ℝ) / τ) = τ / 2 := by field_simp; ring
        have h3 : 2 * (N : ℝ) * (2 / √(D + 1 : ℝ)) = 4 * (N : ℝ) / √(D + 1 : ℝ) := by ring
        linarith
      linarith
    linarith
  rw [h_split]
  calc |∫ x in box, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n +
        ∫ x in boxᶜ, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n|
      ≤ |∫ x in box, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n| +
        |∫ x in boxᶜ, signed f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n| := abs_add_le _ _
    _ < τ / 2 + τ / 2 := add_lt_add_of_lt_of_le h_box_bound h_tail_compl
    _ = τ := by ring

end HermiteTail
end HermitePart

section ProbPart
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT
open scoped Classical

section CircuitUnitary

private noncomputable def splitQubits {k n : ℕ} (w : Fin k ↪ Fin n)
    (y : Qubits n) (v : Qubits k) : Qubits n :=
  fun a => if h : a ∈ Set.range w then v (Classical.choose h) else y a

private lemma splitQubits_off {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (v : Qubits k)
    {a : Fin n} (ha : a ∉ Set.range w) : splitQubits w y v a = y a :=
  dif_neg ha

private lemma splitQubits_comp {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (v : Qubits k) :
    splitQubits w y v ∘ w = v := by
  funext b
  have h : w b ∈ Set.range w := ⟨b, rfl⟩
  simp only [Function.comp_apply, splitQubits, dif_pos h]
  exact congrArg v (w.injective (Classical.choose_spec h))

private lemma splitQubits_injective {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) :
    Function.Injective (splitQubits w y) := by
  intro v1 v2 h
  calc v1 = splitQubits w y v1 ∘ w := (splitQubits_comp w y v1).symm
    _ = splitQubits w y v2 ∘ w := by rw [h]
    _ = v2 := splitQubits_comp w y v2

private lemma eq_splitQubits_of_agree {k n : ℕ} (w : Fin k ↪ Fin n) {y x : Qubits n}
    (h : ∀ a, a ∉ Set.range w → y a = x a) : splitQubits w y (x ∘ w) = x := by
  funext a
  by_cases ha : a ∈ Set.range w
  · simp only [splitQubits, dif_pos ha, Function.comp_apply]
    exact congrArg x (Classical.choose_spec ha)
  · rw [splitQubits_off w y (x ∘ w) ha, (h a ha).symm]

private lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (star A) w = star (embedOp A w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.star_apply]
  by_cases hyz : ∀ a, a ∉ Set.range w → y a = z a
  · have hzy : ∀ a, a ∉ Set.range w → z a = y a := fun a ha => (hyz a ha).symm
    rw [if_pos hyz, if_pos hzy]
  · have hzy : ¬ ∀ a, a ∉ Set.range w → z a = y a := fun h => hyz fun a ha => (h a ha).symm
    rw [if_neg hyz, if_neg hzy, star_zero]

private lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
        (if ∀ a, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x ∈ Finset.univ.image (splitQubits w y),
        (if ∀ a, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
        (if ∀ a, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro x _ hx
      by_cases hyx : ∀ a, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        rw [Finset.mem_image]
        exact ⟨x ∘ w, Finset.mem_univ _, eq_splitQubits_of_agree w hyx⟩
      · rw [if_neg hyx, zero_mul]
    rw [hsum, Finset.sum_image (fun v1 _ v2 _ h => splitQubits_injective w y h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : ∀ a, a ∉ Set.range w → y a = splitQubits w y v a := fun a ha =>
      (splitQubits_off w y v ha).symm
    have h2 : ∀ a, a ∉ Set.range w → splitQubits w y v a = z a := fun a ha => by
      rw [splitQubits_off w y v ha, hyz a ha]
    rw [if_pos h1, if_pos h2, splitQubits_comp]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ a, a ∉ Set.range w → y a = x a
    · have h2 : ¬ ∀ a, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz fun a ha => (h1 a ha).trans (hxz a ha)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma embedOp_mem_unitaryGroup {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ← embedOp_star, ← embedOp_mul,
    Matrix.mem_unitaryGroup_iff.mp hA, embedOp_one]

private lemma controlled_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    controlled U ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU' := Matrix.mem_unitaryGroup_iff.mp hU
  ext ⟨y0, y1⟩ ⟨z0, z1⟩
  simp only [Matrix.mul_apply, Matrix.star_apply, controlled, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases hyz : y0 = z0
  · subst hyz
    rw [Finset.sum_eq_single y0]
    · cases y0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single z1]
        · by_cases h1 : y1 = z1 <;> simp [h1]
        · intro x _ hx; simp [hx.symm]
        · intro hz; exact (hz (Finset.mem_univ _)).elim
      · simp only [↓reduceIte]
        have h := congrFun (congrFun hU' y1) z1
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
    · intro b _ hb
      cases y0 <;> simp [hb]
    · intro hy; exact (hy (Finset.mem_univ _)).elim
  · rw [if_neg (fun h => hyz (congrArg Prod.fst h))]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => ?_
    cases b <;> cases y0 <;> cases z0 <;> simp_all

private lemma controlledQubits_mem_unitaryGroup {m : ℕ} {M : Matrix (Qubits m) (Qubits m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits m) ℂ) :
    controlledQubits M ∈ Matrix.unitaryGroup (Qubits (m + 1)) ℂ := by
  let e : Qubits (m + 1) ≃ Bool × Qubits m :=
    { toFun := fun y => (y 0, Fin.tail y)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun y => by ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
      right_inv := fun ⟨b, t⟩ => by ext <;> rfl }
  have hsub : controlledQubits M = (controlled M).submatrix e e := rfl
  rw [hsub, Matrix.mem_unitaryGroup_iff]
  have hU := Matrix.mem_unitaryGroup_iff.mp (controlled_mem_unitaryGroup hM)
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [e.sum_comp (fun p => controlled M (e y) p * star (controlled M (e z) p))]
  have h_entry := congrFun (congrFun hU (e y)) (e z)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, e.apply_eq_iff_eq] at h_entry
  exact h_entry

private lemma phaseQuery_mem_unitaryGroup (n q : ℕ) (f : Point n → Bool) :
    phaseQuery q f ∈ Matrix.unitaryGroup (Qubits (n * q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  simp only [phaseQuery, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, signed]
      split_ifs <;> norm_num
    · intro x _ hx; simp [hx.symm]
    · intro hy; exact (hy (Finset.mem_univ _)).elim
  · rw [if_neg hyz]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hyx : y = x
    · subst hyx; simp [Ne.symm hyz]
    · simp [hyx]

private lemma oracleStep_mem_unitaryGroup {S : Set Gate} (hS : ∀ g ∈ S, g.IsUnitary)
    {r : ℕ} {a : Fin r → ℕ} {m : ℕ}
    {orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ}
    (horc : ∀ k, orc k ∈ Matrix.unitaryGroup (Qubits (a k)) ℂ)
    (step : OracleStep S a m) :
    step.mat orc ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  cases step with
  | gate g => exact embedOp_mem_unitaryGroup (hS g.gate g.mem) g.wires
  | query k adj ctrl wires hc =>
    have hmat : (if adj then star (orc k) else orc k) ∈ Matrix.unitaryGroup (Qubits (a k)) ℂ := by
      split_ifs
      · rw [Matrix.mem_unitaryGroup_iff, star_star]
        exact Matrix.mem_unitaryGroup_iff'.mp (horc k)
      · exact horc k
    cases ctrl with
    | none => exact embedOp_mem_unitaryGroup hmat wires
    | some c => exact embedOp_mem_unitaryGroup (controlledQubits_mem_unitaryGroup hmat) _

private lemma oracleCircuit_mem_unitaryGroup {S : Set Gate} (hS : ∀ g ∈ S, g.IsUnitary)
    {r : ℕ} {a : Fin r → ℕ} {m : ℕ}
    (U : OracleCircuit S a m)
    {orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ}
    (horc : ∀ k, orc k ∈ Matrix.unitaryGroup (Qubits (a k)) ℂ) :
    U.unitary orc ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  have hprod : ∀ L : List (Matrix (Qubits m) (Qubits m) ℂ),
      (∀ M ∈ L, M ∈ Matrix.unitaryGroup (Qubits m) ℂ) →
      L.prod ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
    intro L hL
    induction L with
    | nil => exact one_mem _
    | cons a t ih =>
      rw [List.prod_cons]
      exact mul_mem (hL _ List.mem_cons_self) (ih fun M hM => hL M (List.mem_cons_of_mem _ hM))
  rw [OracleCircuit.unitary]
  refine hprod _ fun M hM => ?_
  rw [List.mem_reverse, List.mem_map] at hM
  rcases hM with ⟨step, _, rfl⟩
  exact oracleStep_mem_unitaryGroup hS horc step

lemma born_phaseQuery_nonneg {n q m : ℕ} (U : Experiment (n * q) m) (f : Point n → Bool)
    (y : Qubits m) : 0 ≤ born U (phaseQuery q f) y :=
  sq_nonneg _

lemma born_phaseQuery_sum_eq_one {n q m : ℕ} (U : Experiment (n * q) m) (f : Point n → Bool) :
    ∑ y : Qubits m, born U (phaseQuery q f) y = 1 := by
  let W := U.unitary (fun _ => phaseQuery q f)
  have hW : W ∈ Matrix.unitaryGroup (Qubits m) ℂ :=
    oracleCircuit_mem_unitaryGroup (fun _ hg => hg.1) U (fun _ => phaseQuery_mem_unitaryGroup n q f)
  have hW' := Matrix.mem_unitaryGroup_iff'.mp hW
  let x₀ : Qubits m := fun _ => false
  have h_entry := congrFun (congrFun hW' x₀) x₀
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at h_entry
  have hre := congrArg Complex.re h_entry
  simp only [Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ y : Qubits m, (star (W y x₀) * W y x₀).re = ‖W y x₀‖ ^ 2 := by
    intro y
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hterm] at hre
  simpa only [born, W, x₀] using hre

end CircuitUnitary

section QGLProb

private lemma eventProb_compl {α : Type} [Fintype α] (p : α → ℝ) (hsum : ∑ x, p x = 1)
    (A : α → Prop) :
    eventProb p A = 1 - eventProb p (fun x => ¬ A x) := by
  apply eq_sub_of_add_eq
  rw [eventProb, eventProb, ← Finset.sum_add_distrib, ← hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [hx]

private lemma eventProb_exists_le_sum {α β : Type} [Fintype α] (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S : Finset β) (B : β → α → Prop) :
    eventProb p (fun x => ∃ b ∈ S, B b x) ≤ ∑ b ∈ S, eventProb p (B b) := by
  simp only [eventProb]
  have h_le : (∑ x : α, if ∃ b ∈ S, B b x then p x else 0) ≤
      ∑ x : α, ∑ b ∈ S, (if B b x then p x else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · rcases h with ⟨b, hb, hB⟩
      calc p x = (if B b x then p x else 0) := by rw [if_pos hB]
        _ ≤ ∑ b' ∈ S, (if B b' x then p x else 0) :=
          Finset.single_le_sum (f := fun b' => if B b' x then p x else 0)
            (fun b' _ => by split_ifs <;> [exact hp x; exact le_rfl]) hb
    · exact Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hp x; exact le_rfl]
  convert h_le.trans_eq Finset.sum_comm

private lemma trials_sum_eq_one {m r : ℕ} (p : Qubits m → ℝ) (hsum : ∑ y, p y = 1) :
    ∑ ys : Fin r → Qubits m, trials (r := r) p ys = 1 := by
  simp only [trials]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (y : Qubits m) => p y)]
  simp [hsum]

private lemma trials_nonneg {m r : ℕ} (p : Qubits m → ℝ) (hp : ∀ y, 0 ≤ p y)
    (ys : Fin r → Qubits m) : 0 ≤ trials (r := r) p ys :=
  Finset.prod_nonneg fun j _ => hp (ys j)

private lemma binomial_variance_bound {m r : ℕ} (p : Qubits m → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hsum : ∑ y, p y = 1) (A : Qubits m → Prop) :
    let qA := eventProb p A
    ∑ ys : Fin r → Qubits m, trials (r := r) p ys *
        (((Finset.univ.filter fun j : Fin r => A (ys j)).card : ℝ) - (r : ℝ) * qA) ^ 2 ≤
      (r : ℝ) * qA := by
  intro qA
  let Y : Qubits m → ℝ := fun y => (if A y then (1 : ℝ) else 0) - qA
  have hEY : ∑ y : Qubits m, p y * Y y = 0 := by
    have h1 : (∑ y : Qubits m, p y * Y y) =
        (∑ y : Qubits m, (if A y then p y else 0)) - qA * (∑ y : Qubits m, p y) := by
      simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · rw [mul_comm]
    rw [h1, hsum, mul_one]
    simp [qA, eventProb]
  have hEY2 : ∑ y : Qubits m, p y * (Y y) ^ 2 ≤ qA := by
    have h1 : (∑ y : Qubits m, p y * (Y y) ^ 2) = qA * (1 - qA) := by
      have hexp : ∀ y : Qubits m, p y * (Y y) ^ 2 =
          (1 - 2 * qA) * (if A y then p y else 0) + qA ^ 2 * p y := fun y => by
        simp only [Y]
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      have hqA : (∑ y : Qubits m, if A y then p y else 0) = qA := rfl
      rw [hqA]
      ring
    rw [h1]
    have hqA_nonneg : 0 ≤ qA := Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hp y; exact le_rfl]
    nlinarith [sq_nonneg qA]
  have hcount : ∀ ys : Fin r → Qubits m,
      ((Finset.univ.filter fun j : Fin r => A (ys j)).card : ℝ) - (r : ℝ) * qA =
        ∑ j : Fin r, Y (ys j) := fun ys => by
    have hc : ((Finset.univ.filter fun j : Fin r => A (ys j)).card : ℝ) =
        ∑ j : Fin r, (if A (ys j) then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hc]
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hcount]
  have hexpand : ∀ ys : Fin r → Qubits m,
      trials (r := r) p ys * (∑ j : Fin r, Y (ys j)) ^ 2 =
        ∑ j₁ : Fin r, ∑ j₂ : Fin r, trials (r := r) p ys * (Y (ys j₁) * Y (ys j₂)) := fun ys => by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : (∑ j₁ : Fin r, ∑ ys : Fin r → Qubits m, ∑ j₂ : Fin r,
      trials (r := r) p ys * (Y (ys j₁) * Y (ys j₂))) =
      ∑ j₁ : Fin r, ∑ j₂ : Fin r, ∑ ys : Fin r → Qubits m,
        trials (r := r) p ys * (Y (ys j₁) * Y (ys j₂)) := by
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
  rw [hswap]
  have hcross : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      ∑ ys : Fin r → Qubits m, trials (r := r) p ys * (Y (ys j₁) * Y (ys j₂)) = 0 := by
    intro j₁ j₂ hne
    let g : Fin r → Qubits m → ℝ := fun j y =>
      if j = j₁ ∨ j = j₂ then p y * Y y else p y
    have hprod_eq : ∀ ys : Fin r → Qubits m,
        trials (r := r) p ys * (Y (ys j₁) * Y (ys j₂)) = ∏ j : Fin r, g j (ys j) := by
      intro ys
      simp only [trials]
      have h_split : ∏ j : Fin r, g j (ys j) =
          g j₁ (ys j₁) * (g j₂ (ys j₂) * ∏ j ∈ (Finset.univ.erase j₁).erase j₂, g j (ys j)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
      have hp_split : ∏ j : Fin r, p (ys j) =
          p (ys j₁) * (p (ys j₂) * ∏ j ∈ (Finset.univ.erase j₁).erase j₂, p (ys j)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
      have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, g j (ys j) =
          ∏ j ∈ (Finset.univ.erase j₁).erase j₂, p (ys j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [g, hne1, hne2]
      rw [h_split, hp_split, hrest]
      simp only [g, true_or, or_true, ↓reduceIte]
      ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum g]
    refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
    simp [g, hEY]
  have hdiag : ∀ j₁ : Fin r,
      ∑ ys : Fin r → Qubits m, trials (r := r) p ys * (Y (ys j₁) * Y (ys j₁)) ≤ qA := by
    intro j₁
    let g : Fin r → Qubits m → ℝ := fun j y =>
      if j = j₁ then p y * (Y y) ^ 2 else p y
    have hprod_eq : ∀ ys : Fin r → Qubits m,
        trials (r := r) p ys * (Y (ys j₁) * Y (ys j₁)) = ∏ j : Fin r, g j (ys j) := by
      intro ys
      simp only [trials]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun j => g j (ys j)) (Finset.mem_univ j₁)]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun j => p (ys j)) (Finset.mem_univ j₁)]
      have hrest : ∏ j ∈ Finset.univ.erase j₁, g j (ys j) =
          ∏ j ∈ Finset.univ.erase j₁, p (ys j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        simp [g, hne1]
      rw [hrest]
      simp only [g, ↓reduceIte]
      ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum g]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
    have hrest_sum : ∏ j ∈ Finset.univ.erase j₁, ∑ y : Qubits m, g j y = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      simp [g, hne1, hsum]
    rw [hrest_sum, mul_one]
    simpa [g] using hEY2
  calc ∑ j₁ : Fin r, ∑ j₂ : Fin r, ∑ ys : Fin r → Qubits m,
          trials (r := r) p ys * (Y (ys j₁) * Y (ys j₂))
      = ∑ j₁ : Fin r, ∑ ys : Fin r → Qubits m,
          trials (r := r) p ys * (Y (ys j₁) * Y (ys j₁)) := by
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · intro j₂ _ hne; exact hcross j₁ j₂ hne.symm
        · intro hmem; exact (hmem (Finset.mem_univ j₁)).elim
    _ ≤ ∑ _j₁ : Fin r, qA := Finset.sum_le_sum fun j₁ _ => hdiag j₁
    _ = (r : ℝ) * qA := by simp

lemma qgl_reduction
    (h_tail : ∀ n P : ℕ, 0 < n → ∀ τ : ℝ, 0 < τ →
      ∃ D : ℕ, ∀ f : Point n → Bool, Measurable f → cells P f →
        ∀ v : Index n, (∃ i, D < v i) → |coeff (signed f) v| < τ)
    (h_34 : ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ n P D : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      let L := 1 + (P:ℝ) + Real.log n + Real.log (D+1:ℝ) + Real.log (1/ε)
      ∃ (q m : ℕ) (U : Experiment (n*q) m) (out : Fin (n*q) ↪ Fin m),
        0 < q ∧ D < 2^q ∧ (q:ℝ) ≤ C*L ∧ U.queryCount 0 = 1 ∧
        (U.gateCount:ℝ) ≤ C*n*L^p ∧
        ∀ f : Point n → Bool, Measurable f → cells P f →
          ∀ v : Index n, (∀ i, v i ≤ D) →
            |eventProb (born U (phaseQuery q f)) (fun y => readIndex n q out y = v) -
              (coeff (signed f) v)^2| ≤ ε) :
    ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ n P : ℕ, 0 < n → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∃ (q m r : ℕ) (U : Experiment (n*q) m) (out : Fin (n*q) ↪ Fin m)
          (report : (Fin r → Index n) → Finset (Index n)),
        0 < q ∧ U.queryCount 0 = 1 ∧ 0 < r ∧ (r:ℝ) ≤ C*(1/τ)^p ∧
        ∀ f : Point n → Bool, Measurable f → cells P f →
          2/3 ≤ eventProb (trials (r:=r) (born U (phaseQuery q f)))
            (fun ys => validList τ (signed f) (report (readIndex n q out ∘ ys))) := by
  rcases h_34 with ⟨_, _, _, h34⟩
  refine ⟨101, 4, by norm_num, fun n P hn τ hτ hτ1 => ?_⟩
  obtain ⟨D, hD⟩ := h_tail n P hn (τ / 2) (by linarith)
  have hε_pos : 0 < τ ^ 2 / 8 := by positivity
  have hε_le : τ ^ 2 / 8 ≤ 1 / 2 := by nlinarith [sq_nonneg τ]
  obtain ⟨q, m, U, out, hq, _, _, hqc, _, hU⟩ := h34 n P D hn (τ ^ 2 / 8) hε_pos hε_le
  let r : ℕ := Nat.ceil (100 / τ ^ 4)
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr_ge : 100 / τ ^ 4 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ 101 * (1 / τ) ^ 4 := by
    have hlt : (r : ℝ) < 100 / τ ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1τ : (1 : ℝ) ≤ (1 / τ) ^ 4 := by
      have hge1 : 1 ≤ 1 / τ := (one_le_div hτ).mpr hτ1
      exact one_le_pow₀ hge1
    have hpow : 100 / τ ^ 4 = 100 * (1 / τ) ^ 4 := by ring
    linarith
  let S_D : Finset (Index n) := Fintype.piFinset (fun _ : Fin n => Finset.range (D + 1))
  let report : (Fin r → Index n) → Finset (Index n) := fun vs =>
    S_D.filter fun v => (5 / 8 : ℝ) * τ ^ 2 * (r : ℝ) ≤
      ((Finset.univ.filter fun j : Fin r => vs j = v).card : ℝ)
  refine ⟨q, m, r, U, out, report, hq, hqc, hr_pos, hr_le, fun f hf hcells => ?_⟩
  let p := born U (phaseQuery q f)
  have hp_nn : ∀ y, 0 ≤ p y := born_phaseQuery_nonneg U f
  have hp_sum : ∑ y : Qubits m, p y = 1 := born_phaseQuery_sum_eq_one U f
  have htr_nn : ∀ ys, 0 ≤ trials (r := r) p ys := trials_nonneg p hp_nn
  have htr_sum : ∑ ys : Fin r → Qubits m, trials (r := r) p ys = 1 := trials_sum_eq_one p hp_sum
  rw [eventProb_compl (trials (r := r) p) htr_sum]
  suffices hfail : eventProb (trials (r := r) p)
      (fun ys => ¬ validList τ (signed f) (report (readIndex n q out ∘ ys))) ≤ 1 / 3 by
    linarith
  let bad : Index n → (Fin r → Qubits m) → Prop := fun v ys =>
    let cnt : ℝ := ((Finset.univ.filter fun j : Fin r => readIndex n q out (ys j) = v).card : ℝ)
    (τ ≤ |coeff (signed f) v| ∧ cnt < (5 / 8 : ℝ) * τ ^ 2 * (r : ℝ)) ∨
    (|coeff (signed f) v| < τ / 2 ∧ (5 / 8 : ℝ) * τ ^ 2 * (r : ℝ) ≤ cnt)
  have h_imp : ∀ ys, ¬ validList τ (signed f) (report (readIndex n q out ∘ ys)) →
      ∃ v ∈ S_D, bad v ys := by
    intro ys hnv
    simp only [validList, not_forall] at hnv
    rcases hnv with ⟨v, hv⟩
    have hv_cases : (τ ≤ |coeff (signed f) v| ∧ v ∉ report (readIndex n q out ∘ ys)) ∨
        (v ∈ report (readIndex n q out ∘ ys) ∧ ¬ τ / 2 ≤ |coeff (signed f) v|) := by tauto
    rcases hv_cases with ⟨hv1, hnot⟩ | ⟨hmem, hsmall⟩
    · have hv_mem : v ∈ S_D := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range, Nat.lt_succ_iff]
        by_contra hlt
        have hgt : D < v i := Nat.lt_of_not_le hlt
        have hsmall := hD f hf hcells v ⟨i, hgt⟩
        linarith
      simp only [report, Finset.mem_filter, hv_mem, true_and, not_le] at hnot
      exact ⟨v, hv_mem, Or.inl ⟨hv1, hnot⟩⟩
    · have hsmall' : |coeff (signed f) v| < τ / 2 := lt_of_not_ge hsmall
      simp only [report, Finset.mem_filter] at hmem
      exact ⟨v, hmem.1, Or.inr ⟨hsmall', hmem.2⟩⟩
  have h_union : eventProb (trials (r := r) p)
      (fun ys => ¬ validList τ (signed f) (report (readIndex n q out ∘ ys))) ≤
      ∑ v ∈ S_D, eventProb (trials (r := r) p) (bad v) := by
    have hmono : eventProb (trials (r := r) p)
        (fun ys => ¬ validList τ (signed f) (report (readIndex n q out ∘ ys))) ≤
        eventProb (trials (r := r) p) (fun ys => ∃ v ∈ S_D, bad v ys) := by
      simp only [eventProb]
      refine Finset.sum_le_sum fun ys _ => ?_
      by_cases h1 : ¬ validList τ (signed f) (report (readIndex n q out ∘ ys))
      · have h2 := h_imp ys h1
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]
        split_ifs
        · exact htr_nn ys
        · rfl
    exact hmono.trans (eventProb_exists_le_sum (trials (r := r) p) htr_nn S_D bad)
  have h_each : ∀ v ∈ S_D,
      eventProb (trials (r := r) p) (bad v) ≤
        16 * eventProb p (fun y => readIndex n q out y = v) / ((r : ℝ) * τ ^ 4) := by
    intro v hv
    have hv_le : ∀ i, v i ≤ D := fun i => by
      have hmem := (Fintype.mem_piFinset.mp hv) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    let qv := eventProb p (fun y => readIndex n q out y = v)
    have h34v := hU f hf hcells v hv_le
    rw [abs_sub_le_iff] at h34v
    have h_cheb_denom : (0 : ℝ) < ((1 / 4 : ℝ) * τ ^ 2 * (r : ℝ)) ^ 2 := by positivity
    by_cases h_case : τ ≤ |coeff (signed f) v| ∨ |coeff (signed f) v| < τ / 2
    · have hdev : ∀ ys, bad v ys → ((1 / 4 : ℝ) * τ ^ 2 * (r : ℝ)) ^ 2 ≤
          (((Finset.univ.filter fun j : Fin r => readIndex n q out (ys j) = v).card : ℝ) -
            (r : ℝ) * qv) ^ 2 := by
        intro ys hbad
        set cnt : ℝ := ((Finset.univ.filter fun j : Fin r => readIndex n q out (ys j) = v).card : ℝ)
        rcases hbad with ⟨hc1, hcnt⟩ | ⟨hc2, hcnt⟩
        · have hsq_c : τ ^ 2 ≤ (coeff (signed f) v) ^ 2 := by
            rw [← sq_abs (coeff (signed f) v)]
            exact pow_le_pow_left₀ hτ.le hc1 2
          have hqv_lb : (7 / 8 : ℝ) * τ ^ 2 ≤ qv := by
            have h34_2 : (coeff (signed f) v) ^ 2 - qv ≤ τ ^ 2 / 8 := h34v.2
            linarith
          have hdiff : (1 / 4 : ℝ) * τ ^ 2 * (r : ℝ) ≤ (r : ℝ) * qv - cnt := by
            have hrq : (7 / 8 : ℝ) * τ ^ 2 * (r : ℝ) ≤ (r : ℝ) * qv := by nlinarith
            linarith
          have hsq : ((1 / 4 : ℝ) * τ ^ 2 * (r : ℝ)) ^ 2 ≤ ((r : ℝ) * qv - cnt) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff 2
          linarith [show (cnt - (r : ℝ) * qv) ^ 2 = ((r : ℝ) * qv - cnt) ^ 2 from by ring]
        · have hsq_c : (coeff (signed f) v) ^ 2 < τ ^ 2 / 4 := by
            have h1 : (coeff (signed f) v) ^ 2 = |coeff (signed f) v| ^ 2 := (sq_abs _).symm
            have h2 : |coeff (signed f) v| ^ 2 < (τ / 2) ^ 2 :=
              pow_lt_pow_left₀ hc2 (abs_nonneg _) (by norm_num)
            linarith [show (τ / 2) ^ 2 = τ ^ 2 / 4 from by ring]
          have hqv_ub : qv ≤ (3 / 8 : ℝ) * τ ^ 2 := by
            linarith [h34v.1]
          have hdiff : (1 / 4 : ℝ) * τ ^ 2 * (r : ℝ) ≤ cnt - (r : ℝ) * qv := by
            have hrq : (r : ℝ) * qv ≤ (3 / 8 : ℝ) * τ ^ 2 * (r : ℝ) := by nlinarith
            linarith
          exact pow_le_pow_left₀ (by positivity) hdiff 2
      have hmarkov : ((1 / 4 : ℝ) * τ ^ 2 * (r : ℝ)) ^ 2 * eventProb (trials (r := r) p) (bad v) ≤
          ∑ ys : Fin r → Qubits m, trials (r := r) p ys *
            (((Finset.univ.filter fun j : Fin r => readIndex n q out (ys j) = v).card : ℝ) -
              (r : ℝ) * qv) ^ 2 := by
        rw [eventProb, Finset.mul_sum]
        refine Finset.sum_le_sum fun ys _ => ?_
        split_ifs with hbad
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hdev ys hbad) (htr_nn ys)
        · rw [mul_zero]
          exact mul_nonneg (htr_nn ys) (sq_nonneg _)
      have hvar := binomial_variance_bound (r := r) p hp_nn hp_sum (fun y => readIndex n q out y = v)
      dsimp only at hvar
      have hvar' : ∑ ys : Fin r → Qubits m, trials (r := r) p ys *
            (((Finset.univ.filter fun j : Fin r => readIndex n q out (ys j) = v).card : ℝ) -
              (r : ℝ) * qv) ^ 2 ≤ (r : ℝ) * qv := by
        convert hvar
      have hle_var : ((1 / 4 : ℝ) * τ ^ 2 * (r : ℝ)) ^ 2 * eventProb (trials (r := r) p) (bad v) ≤
          (r : ℝ) * qv := hmarkov.trans hvar'
      have hdiv : eventProb (trials (r := r) p) (bad v) ≤
          (r : ℝ) * qv / ((1 / 4 : ℝ) * τ ^ 2 * (r : ℝ)) ^ 2 :=
        (le_div_iff₀ h_cheb_denom).mpr (by linarith)
      refine hdiv.trans_eq ?_
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      field_simp [hr_ne, hτ.ne']
      ring
    · push_neg at h_case
      have hzero : eventProb (trials (r := r) p) (bad v) = 0 := by
        rw [eventProb]
        refine Finset.sum_eq_zero fun ys _ => ?_
        rw [if_neg]
        rintro (⟨hc1, _⟩ | ⟨hc2, _⟩) <;> linarith
      rw [hzero]
      have hqv_nn : 0 ≤ qv :=
        Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hp_nn y; exact le_rfl]
      positivity
  have hsum_qv : ∑ v ∈ S_D, eventProb p (fun y => readIndex n q out y = v) ≤ 1 := by
    simp only [eventProb]
    rw [Finset.sum_comm, ← hp_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : readIndex n q out y ∈ S_D
    · rw [Finset.sum_eq_single (readIndex n q out y)]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hnot; exact absurd hy hnot
    · rw [Finset.sum_eq_zero]
      · exact hp_nn y
      · intro v hv
        have hne : readIndex n q out y ≠ v := fun heq => hy (heq ▸ hv)
        simp [hne]
  have hmul_rw : ∀ v : Index n,
      16 * eventProb p (fun y => readIndex n q out y = v) / ((r : ℝ) * τ ^ 4) =
      (16 / ((r : ℝ) * τ ^ 4)) * eventProb p (fun y => readIndex n q out y = v) := fun v => by ring
  have htotal : eventProb (trials (r := r) p)
      (fun ys => ¬ validList τ (signed f) (report (readIndex n q out ∘ ys))) ≤
      16 / ((r : ℝ) * τ ^ 4) := by
    calc eventProb (trials (r := r) p)
          (fun ys => ¬ validList τ (signed f) (report (readIndex n q out ∘ ys)))
        ≤ ∑ v ∈ S_D, eventProb (trials (r := r) p) (bad v) := h_union
      _ ≤ ∑ v ∈ S_D, 16 * eventProb p (fun y => readIndex n q out y = v) / ((r : ℝ) * τ ^ 4) :=
          Finset.sum_le_sum h_each
      _ = (16 / ((r : ℝ) * τ ^ 4)) * ∑ v ∈ S_D, eventProb p (fun y => readIndex n q out y = v) := by
          simp_rw [hmul_rw, ← Finset.mul_sum]
      _ ≤ (16 / ((r : ℝ) * τ ^ 4)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_qv (by positivity)
      _ = 16 / ((r : ℝ) * τ ^ 4) := mul_one _
  have h16 : 16 / ((r : ℝ) * τ ^ 4) ≤ 1 / 3 := by
    have hrτ : (100 : ℝ) ≤ (r : ℝ) * τ ^ 4 := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < τ ^ 4)).mp hr_ge
      exact h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact htotal.trans h16

end QGLProb
end ProbPart

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem solution :
    ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ n P : ℕ, 0 < n → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∃ (q m r : ℕ) (U : Experiment (n*q) m) (out : Fin (n*q) ↪ Fin m)
          (report : (Fin r → Index n) → Finset (Index n)),
        0 < q ∧ U.queryCount 0 = 1 ∧ 0 < r ∧ (r:ℝ) ≤ C*(1/τ)^p ∧
        ∀ f : Point n → Bool, Measurable f → cells P f →
          2/3 ≤ eventProb (trials (r:=r) (born U (phaseQuery q f)))
            (fun ys => validList τ (signed f) (report (readIndex n q out ∘ ys))) :=
  qgl_reduction hermite_tail_bound EfficientQHT.theorem_34
