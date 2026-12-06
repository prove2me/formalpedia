-- Prove2me | Definitions.hex_fe.hex_68.Def_RNotes_PartI_Chapter03_RRQuinticLambertBridge
-- name    : RNotes_PartI_Chapter03_RRQuinticLambertBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:06:52.001841+00:00
-- url     : https://prove2.me/theorems/fe68fd92-16a5-5874-bbc4-cceab6552400
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRQuinticLambertBridge
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRQuinticLambertBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRQuinticLambertBridge of the rnote repository at 10f18208.

import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
A differential bridge for Entry 3.2.6.

The fifth-power RR product identity gives the difference of the two
terms. Entry 3.2.4 supplies the logarithmic derivative of F, and the
Euler product derivative supplies the logarithmic derivative of the
Euler quotient. Differentiating the difference identity gives the
sum identity required by Entry 3.2.6.
-/

namespace RNotes.PartI.Chapter03.RRQuinticLambertBridge

open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter03.RRThetaBridge
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
open RNotes.PartI.Chapter02.ProductDerivative

private theorem complex_exp_pow_nat (z : ℂ) :
    ∀ n : ℕ, Complex.exp z ^ n = Complex.exp ((n : ℂ) * z) := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, ih, ← Complex.exp_add]
      congr 1
      push_cast
      ring

private theorem U_eq_rrUnitC (q : ℂ) :
    U q = rrUnitC q := by
  simp [RNotes.PartI.Chapter01.Entry_1_3_1_Products.U,
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct,
    RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC,
    RNotes.PartI.Chapter03.poch]

/-- The difference identity obtained from the fifth-power RR product formula. -/
private theorem quintic_difference (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * (1 / (q * (F q)^5) - q * (F q)^5) =
      11*q + fm q^6 / fm (q^5)^6 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  let r : ℂ := Complex.exp (Complex.log q / 5)
  have hrpow : r^5 = q := by
    dsimp [r]
    calc
      Complex.exp (Complex.log q / 5) ^ 5 =
          Complex.exp ((5 : ℂ) * (Complex.log q / 5)) :=
        complex_exp_pow_nat _ 5
      _ = q := by
        rw [show (5 : ℂ) * (Complex.log q / 5) = Complex.log q by field_simp,
          Complex.exp_log hq0]
  have hr25 : r^25 = q^5 := by
    calc
      r^25 = (r^5)^5 := by
        rw [show (25 : ℕ) = 5*5 by norm_num, pow_mul]
      _ = q^5 := by rw [hrpow]
  have hnorm : ‖r‖^5 = ‖q‖ := by
    rw [← norm_pow, hrpow]
  have hr : ‖r‖ < 1 := by
    by_contra hnot
    have hrle : (1 : ℝ) ≤ ‖r‖ := le_of_not_gt hnot
    have hpow : (1 : ℝ)^5 ≤ ‖r‖^5 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hrle 5
    rw [hnorm] at hpow
    linarith
  have hr0 : r ≠ 0 := by
    intro h
    apply hq0
    calc
      q = r^5 := hrpow.symm
      _ = 0 := by simp [h]
  have hF : F q = U q := by
    calc
      F q = rrUnitC q := F_eq_rrUnitC q hq
      _ = U q := (U_eq_rrUnitC q).symm
  have hUprod : (r * U q)^5 = q * (F q)^5 := by
    rw [mul_pow, hrpow, hF.symm]
  have hprod := RNotes.PartI.Chapter02.RRQuinticProduct.rr_quintic_product_mul_pow
    r hr hr0
  rw [hrpow, hr25, hUprod] at hprod
  have hprod' :
      1 / (q * (F q)^5) - q * (F q)^5 =
        11 + fm q^6 / (q * fm (q^5)^6) := by
    simpa [RNotes.eulerFunction, fm] using hprod
  have hB0 : fm (q^5) ≠ 0 := by
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q^5) (q^5) hq5 hq5
  have hmul := congrArg (fun z : ℂ => q*z) hprod'
  calc
    q * (1 / (q * (F q)^5) - q * (F q)^5) =
        q * (11 + fm q^6 / (q * fm (q^5)^6)) := hmul
    _ = 11*q + fm q^6 / fm (q^5)^6 := by
      field_simp [hq0, hB0] <;> ring

private theorem lambert_eq_weighted (z : ℂ) :
    lambert z =
      ∑' n : ℕ,
        RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 z n := by
  unfold lambert
  apply tsum_congr
  intro n
  simp [RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm,
    Nat.add_comm]

/-- The series used by Entry 3.2.6 is the difference of two Euler Lambert series. -/
theorem rhs_series_eq (q : ℂ) (hq : ‖q‖ < 1) :
    1 + 6 * ∑' n : ℕ,
      (((n + 1 : ℕ) : ℂ) * q^(n+1) / (1-q^(n+1)) -
        5 * ((n + 1 : ℕ) : ℂ) * q^(5*(n+1)) / (1-q^(5*(n+1)))) =
      1 + 6 * (lambert q - 5*lambert (q^5)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs1 := RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm_summable
    1 1 (by decide) (by decide) hq
  have hs5 := RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm_summable
    1 1 (by decide) (by decide) hq5
  have hterms : ∀ n : ℕ,
      (((n + 1 : ℕ) : ℂ) * q^(n+1) / (1-q^(n+1)) -
        5 * ((n + 1 : ℕ) : ℂ) * q^(5*(n+1)) / (1-q^(5*(n+1)))) =
      RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 q n -
        5 * RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 (q^5) n := by
    intro n
    simp [RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm,
      Nat.add_comm, pow_mul] <;> ring
  have hseries :
      HasSum
        (fun n : ℕ =>
          RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 q n -
            5 * RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 (q^5) n)
        ((∑' n : ℕ,
            RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 q n) -
          5 * (∑' n : ℕ,
            RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 (q^5) n)) :=
    hs1.hasSum.sub (hs5.hasSum.mul_left (5 : ℂ))
  have htsum :
      (∑' n : ℕ,
        (((n + 1 : ℕ) : ℂ) * q^(n+1) / (1-q^(n+1)) -
          5 * ((n + 1 : ℕ) : ℂ) * q^(5*(n+1)) / (1-q^(5*(n+1))))) =
      (∑' n : ℕ,
        RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 q n) -
        5 * (∑' n : ℕ,
          RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 (q^5) n) := by
    calc
      _ = ∑' n : ℕ,
          (RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 q n -
            5 * RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 (q^5) n) :=
        tsum_congr hterms
      _ = _ := hseries.tsum_eq
  have hL1 := lambert_eq_weighted q
  have hL5 := lambert_eq_weighted (q^5)
  calc
    _ = 1 + 6 *
        ((∑' n : ℕ,
            RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 q n) -
          5 * (∑' n : ℕ,
            RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm 1 1 (q^5) n)) := by
      rw [htsum]
    _ = 1 + 6 * (lambert q - 5*lambert (q^5)) := by
      rw [← hL1, ← hL5]

/-- The sum identity, obtained by differentiating the quintic difference identity. -/
theorem scalar_identity (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * (1 / (q * (F q)^5) + q * (F q)^5) *
      fm (q^5)^5 / fm q =
      1 + 6 * (lambert q - 5*lambert (q^5)) := by
  let A : ℂ := fm q
  let B : ℂ := fm (q^5)
  let t : ℂ := q * (F q)^5
  let tfun : ℂ → ℂ := fun z => z * (F z)^5
  let ratioFun : ℂ → ℂ := fun z => fm z^6 / fm (z^5)^6
  let diffFun : ℂ → ℂ := fun z => z * ((tfun z)⁻¹ - tfun z)
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hA0 : A ≠ 0 := by
    dsimp [A, fm]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hB0 : B ≠ 0 := by
    dsimp [B, fm]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q^5) (q^5) hq5 hq5
  have ht0 : t ≠ 0 := by
    dsimp [t]
    exact mul_ne_zero hq0 (pow_ne_zero 5 (F_ne_zero_disk q hq))
  obtain ⟨c', hc, hc'⟩ := RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 q hq
  have hF0 : F q ≠ 0 := F_ne_zero_disk q hq
  have hC0 : C q ≠ 0 := by
    change (1 : ℂ) / F q ≠ 0
    exact div_ne_zero (by norm_num : (1 : ℂ) ≠ 0) hF0
  have hFC : F q = (C q)⁻¹ := by
    change F q = ((1 : ℂ) / F q)⁻¹
    field_simp [hF0]
  have hball : Metric.ball (0 : ℂ) 1 ∈ nhds q :=
    Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_zero_right] using hq)
  have heqF : (fun z : ℂ => (C z)⁻¹) =ᶠ[nhds q] F := by
    filter_upwards [hball] with z hz
    have hz' : ‖z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have hFz : F z ≠ 0 := F_ne_zero_disk z hz'
    simpa [C, hFz]
  let f' : ℂ := -c' / (C q)^2
  have hFderiv : HasDerivAt F f' q := by
    have hh := (hc.inv hC0).congr_of_eventuallyEq heqF.symm
    simpa [f'] using hh
  have hFlog : 5*q*f' = -(1 - A^5/B)*F q := by
    calc
      5*q*f' = -((5*q*c')/(C q)^2) := by dsimp [f']; ring
      _ = -(((1 - fm q^5 / fm (q^5))*C q)/(C q)^2) := by
        rw [hc']
      _ = -(1 - A^5/B)*F q := by
        rw [hFC]
        field_simp [hC0, hB0, A, B] <;> ring
  let t' : ℂ := (F q)^5 + q*(5*(F q)^4*f')
  have hTderiv : HasDerivAt tfun t' q := by
    have hh := (hasDerivAt_id q).mul (hFderiv.pow 5)
    first | (have hsimpa_aux := hh; simp [tfun, t', mul_comm, mul_left_comm, mul_assoc] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hh; simp [tfun, t', mul_comm, mul_left_comm, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hh
          | (delta tfun; simpa [tfun, t', mul_comm, mul_left_comm, mul_assoc] using hh)
          | (delta t'; simpa [tfun, t', mul_comm, mul_left_comm, mul_assoc] using hh)
          | (delta mul_comm; simpa [tfun, t', mul_comm, mul_left_comm, mul_assoc] using hh)
          | (delta mul_left_comm; simpa [tfun, t', mul_comm, mul_left_comm, mul_assoc] using hh)
          | (delta mul_assoc; simpa [tfun, t', mul_comm, mul_left_comm, mul_assoc] using hh)
          | (convert hh using 2 <;> first | rfl | (funext n; simp [tfun, t', mul_comm, mul_left_comm, mul_assoc]) | simp [tfun, t', mul_comm, mul_left_comm, mul_assoc])
          | simpa [tfun, t', mul_comm, mul_left_comm, mul_assoc] using hh
  have hTlog : q*t' = t*(A^5/B) := by
    calc
      q*t' = q*(F q)^5 + q*(F q)^4*(5*q*f') := by
        dsimp [t']
        ring
      _ = q*(F q)^5 + q*(F q)^4*(-(1 - A^5/B)*F q) := by
        rw [hFlog]
      _ = t*(A^5/B) := by
        dsimp [t]
        ring
  let a' : ℂ := -fm q *
    ∑' n : ℕ, ((n+1 : ℕ) : ℂ) * q^n / (1-q^(n+1))
  let b' : ℂ := -fm (q^5) *
    ∑' n : ℕ, ((n+1 : ℕ) : ℂ) * (q^5)^n / (1-(q^5)^(n+1))
  have hAderiv : HasDerivAt fm a' q := by
    dsimp [a']
    exact RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hq
  have hBbase : HasDerivAt fm b' (q^5) := by
    dsimp [b']
    exact RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hq5
  have hBderiv : HasDerivAt (fun z : ℂ => fm (z^5)) (b'*(5*q^4)) q := by
    have hh := hBbase.comp q (hasDerivAt_pow 5 q)
    simpa [Function.comp_def] using hh
  let a6' : ℂ := 6*A^5*a'
  let b6' : ℂ := 6*B^5*(b'*(5*q^4))
  have hA6 : HasDerivAt (fun z : ℂ => fm z ^ 6) a6' q := by
    have hh := hAderiv.pow 6
    first | (have hsimpa_aux := hh; simp [a6', A] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hh; simp [a6', A] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hh | (delta a6'; simpa [a6', A] using hh) | (delta A; simpa [a6', A] using hh) | (convert hh using 2 <;> first | rfl | (funext n; simp [a6', A]) | simp [a6', A]) | simpa [a6', A] using hh
  have hB6 : HasDerivAt (fun z : ℂ => fm (z^5)^6) b6' q := by
    have hh := hBderiv.pow 6
    first | (have hsimpa_aux := hh; simp [b6', B] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hh; simp [b6', B] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hh | (delta b6'; simpa [b6', B] using hh) | (delta B; simpa [b6', B] using hh) | (convert hh using 2 <;> first | rfl | (funext n; simp [b6', B]) | simp [b6', B]) | simpa [b6', B] using hh
  let r' : ℂ := (a6'*B^6 - A^6*b6')/(B^6)^2
  have hRatio : HasDerivAt ratioFun r' q := by
    have hh := hA6.div hB6 (pow_ne_zero 6 hB0)
    first | (have hsimpa_aux := hh; simp [ratioFun, r', A, B] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hh; simp [ratioFun, r', A, B] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hh
          | (delta ratioFun; simpa [ratioFun, r', A, B] using hh)
          | (delta r'; simpa [ratioFun, r', A, B] using hh)
          | (delta A; simpa [ratioFun, r', A, B] using hh)
          | (delta B; simpa [ratioFun, r', A, B] using hh)
          | (convert hh using 2 <;> first | rfl | (funext n; simp [ratioFun, r', A, B]) | simp [ratioFun, r', A, B])
          | simpa [ratioFun, r', A, B] using hh
  have hAlog : q*a' = -A*lambert q := by
    calc
      q*a' = q*deriv fm q := by rw [← hAderiv.deriv]
      _ = -A*lambert q := by
        simpa [A] using RNotes.PartI.Chapter02.ProductDerivative.mul_deriv_fm hq
  have hBlog : q*(b'*(5*q^4)) = -5*B*lambert (q^5) := by
    calc
      q*(b'*(5*q^4)) = 5*(q^5*b') := by ring
      _ = 5*(q^5*deriv fm (q^5)) := by rw [← hBbase.deriv]
      _ = -5*B*lambert (q^5) := by
        rw [RNotes.PartI.Chapter02.ProductDerivative.mul_deriv_fm hq5]
        simp [B]
        ring
  have hA6log : q*a6' = -6*A^6*lambert q := by
    calc
      q*a6' = 6*A^5*(q*a') := by dsimp [a6']; ring
      _ = -6*A^6*lambert q := by rw [hAlog]; ring
  have hB6log : q*b6' = -30*B^6*lambert (q^5) := by
    calc
      q*b6' = 6*B^5*(q*(b'*(5*q^4))) := by dsimp [b6']; ring
      _ = -30*B^6*lambert (q^5) := by rw [hBlog]; ring
  have hRlog : q*r' =
      ratioFun q * (-6*lambert q + 30*lambert (q^5)) := by
    calc
      q*r' =
          ((q*a6')*B^6 - A^6*(q*b6'))/(B^6)^2 := by
        dsimp [r']
        field_simp [hB0] <;> ring
      _ = ratioFun q * (-6*lambert q + 30*lambert (q^5)) := by
        rw [hA6log, hB6log]
        dsimp [ratioFun, A, B]
        field_simp [hB0] <;> ring
  have htfun0 : tfun q ≠ 0 := by
    dsimp [tfun]
    exact mul_ne_zero hq0 (pow_ne_zero 5 (F_ne_zero_disk q hq))
  have hTinv : HasDerivAt (fun z : ℂ => (tfun z)⁻¹) (-t'/t^2) q := by
    exact hTderiv.inv htfun0
  have hLeft : HasDerivAt diffFun
      ((t⁻¹ - t) + q*(-t'/t^2 - t')) q := by
    have hh := (hasDerivAt_id q).mul (hTinv.sub hTderiv)
    first | (have hsimpa_aux := hh; simp [diffFun, tfun, t] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hh; simp [diffFun, tfun, t] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hh | (delta diffFun; simpa [diffFun, tfun, t] using hh) | (delta tfun; simpa [diffFun, tfun, t] using hh) | (delta t; simpa [diffFun, tfun, t] using hh) | (convert hh using 2 <;> first | rfl | (funext n; simp [diffFun, tfun, t]) | simp [diffFun, tfun, t]) | simpa [diffFun, tfun, t] using hh
  have hRight : HasDerivAt (fun z : ℂ => 11*z + ratioFun z) (11+r') q := by
    have h11 : HasDerivAt (fun z : ℂ => (11 : ℂ)*z) 11 q := by
      first | (have hsimpa_aux := (hasDerivAt_const q (11 : ℂ)).mul (hasDerivAt_id q); simp at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (hasDerivAt_const q (11 : ℂ)).mul (hasDerivAt_id q); simp at hsimpa_aux ⊢; exact hsimpa_aux)
            | exact (hasDerivAt_const q (11 : ℂ)).mul (hasDerivAt_id q)
            | (convert (hasDerivAt_const q (11 : ℂ)).mul (hasDerivAt_id q) using 2 <;> first | rfl | (funext n; simp) | simp)
            | simpa using (hasDerivAt_const q (11 : ℂ)).mul (hasDerivAt_id q)
    exact h11.add hRatio
  have heqLocal : diffFun =ᶠ[nhds q] (fun z : ℂ => 11*z + ratioFun z) := by
    have hne : {z : ℂ | z ≠ 0} ∈ nhds q := isOpen_ne.mem_nhds hq0
    filter_upwards [hball, hne] with z hz hz0
    have hz' : ‖z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    simpa [diffFun, tfun, ratioFun, div_eq_mul_inv] using
      quintic_difference z hz' hz0
  have hderiv :
      (t⁻¹ - t) + q*(-t'/t^2 - t') = 11+r' :=
    (hLeft.congr_of_eventuallyEq heqLocal.symm).unique hRight
  have hstep :
      q*((t⁻¹ - t) + q*(-t'/t^2 - t')) = 11*q + q*r' := by
    calc
      _ = q*(11+r') := congrArg (fun z : ℂ => q*z) hderiv
      _ = 11*q + q*r' := by ring
  have hTfactor :
      q^2*(-t'/t^2 - t') = -q*(A^5/B)*(t⁻¹+t) := by
    calc
      q^2*(-t'/t^2 - t') =
          -q*(q*t')/t^2 - q*(q*t') := by ring
      _ = -q*(t*(A^5/B))/t^2 - q*(t*(A^5/B)) := by rw [hTlog]
      _ = -q*(A^5/B)*(t⁻¹+t) := by
        field_simp [ht0, hB0] <;> ring
  have hdiffq : q*(t⁻¹-t) = 11*q + ratioFun q := by
    simpa [t, ratioFun, div_eq_mul_inv] using quintic_difference q hq hq0
  have hstepL :
      q*((t⁻¹ - t) + q*(-t'/t^2 - t')) =
        11*q + ratioFun q - q*(A^5/B)*(t⁻¹+t) := by
    calc
      _ = q*(t⁻¹-t) + q^2*(-t'/t^2-t') := by ring
      _ = 11*q + ratioFun q - q*(A^5/B)*(t⁻¹+t) := by
        rw [hdiffq, hTfactor]
        ring
  have heq := hstepL.symm.trans hstep
  have hkey : ratioFun q - q*r' = q*(A^5/B)*(t⁻¹+t) := by
    linear_combination heq
  have hRL : ratioFun q - q*r' =
      ratioFun q * (1 + 6*(lambert q - 5*lambert (q^5))) := by
    rw [hRlog]
    ring
  let L : ℂ := 1 + 6*(lambert q - 5*lambert (q^5))
  have hfinal : ratioFun q * L = q*(A^5/B)*(t⁻¹+t) := by
    calc
      ratioFun q * L = ratioFun q - q*r' := by
        dsimp [L]
        rw [hRL]
      _ = _ := hkey
  have hpoly : A^6*L = q*A^5*B^5*(t⁻¹+t) := by
    have hfinal' : A^6 / B^6 * L =
        q * (A^5 / B) * (t⁻¹ + t) := by
      simpa [ratioFun, A, B] using hfinal
    have hh := congrArg (fun z : ℂ => B^6 * z) hfinal'
    have hmul : B^6 * (q * (A^5 / B)) = q * A^5 * B^5 := by
      field_simp [hB0] <;> ring
    calc
      A^6 * L = B^6 * (A^6 / B^6 * L) := by
        field_simp [hB0] <;> ring
      _ = B^6 * (q * (A^5 / B) * (t⁻¹ + t)) := hh
      _ = (B^6 * (q * (A^5 / B))) * (t⁻¹ + t) := by ring
      _ = (q * A^5 * B^5) * (t⁻¹ + t) := by rw [hmul]
      _ = q * A^5 * B^5 * (t⁻¹ + t) := by ring
  have hA5 : A^5 ≠ 0 := pow_ne_zero 5 hA0
  have hcancel : A*L = q*B^5*(t⁻¹+t) := by
    apply mul_left_cancel₀ hA5
    calc
      A^5*(A*L) = A^6*L := by ring
      _ = q*A^5*B^5*(t⁻¹+t) := hpoly
      _ = A^5*(q*B^5*(t⁻¹+t)) := by ring
  have hgoal : q*(t⁻¹+t)*B^5/A = L := by
    calc
      q*(t⁻¹+t)*B^5/A = (q*B^5*(t⁻¹+t))/A := by ring
      _ = (A*L)/A := by rw [hcancel]
      _ = L := by field_simp [hA0]
  simpa [t, A, B, L, div_eq_mul_inv] using hgoal

end RNotes.PartI.Chapter03.RRQuinticLambertBridge


