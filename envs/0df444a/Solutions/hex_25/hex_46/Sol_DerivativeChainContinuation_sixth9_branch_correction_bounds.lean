-- Prove2me | solution 1 for DerivativeChainContinuation.sixth9_branch_correction_bounds
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:24:04.502808+00:00
-- url     : https://prove2.me/submissions/1aafa754-08be-48b3-87b8-4cc0a01a7ac9

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_af.hex_36.Def_DerivativeChainContinuation_Sixth9CompleteInverse
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_b9.hex_be.Thm_DerivativeChainContinuation_sixth9_polynomial_error_budgets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 theorem scalar_inverse_intervals_absolute (γ D U K A B : ℝ) (hU : 0<U)
    (hN : |γ|+D≤K*U)
    (h : (γ-D)/U≤A ∧ A≤(γ+D)/U ∧ -(γ+D)/U≤B ∧ B≤-(γ-D)/U) :
    |A|≤K ∧ |B|≤K := by
  have hγlo:=neg_le_abs γ
  have hγhi:=le_abs_self γ
  have hAlo : -K≤(γ-D)/U := by apply (le_div_iff₀ hU).mpr; linarith
  have hAhi : (γ+D)/U≤K := by apply (div_le_iff₀ hU).mpr; linarith
  have hBlo : -K≤ -(γ+D)/U := by apply (le_div_iff₀ hU).mpr; linarith
  have hBhi : -(γ-D)/U≤K := by apply (div_le_iff₀ hU).mpr; linarith
  exact ⟨abs_le.mpr ⟨hAlo.trans h.1,h.2.1.trans hAhi⟩,
    abs_le.mpr ⟨hBlo.trans h.2.2.1,h.2.2.2.trans hBhi⟩⟩

theorem sixth9_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 3/5≤z.re^2) : ‖z⁻¹‖^2≤5/3 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]






end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators











theorem real_power_polynomial_pad25 (c : Fin 25 → ℝ) (t : ℂ) :
    realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then c ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial c t := by
  calc
    _=(∑ i : Fin (25+7),((if h : i.val<25 then c ⟨i.val,h⟩ else 0):ℂ)*t^i.val) := by
      unfold realPowerPolynomial
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val<25 <;> simp [hi]
    _=realPowerPolynomial c t := padded_real_power_sum 25 7 c t

theorem sixth9_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth9InverseCoefficients i) t=sixth9InverseCentres i t := by
  fin_cases i
  · rfl
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastTwoPCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastTwoPCoeffs t
    exact real_power_polynomial_pad25 sixth9FastTwoPCoeffs t
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastThreePCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastThreePCoeffs t
    exact real_power_polynomial_pad25 sixth9FastThreePCoeffs t



end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation






 theorem sixth9_branch_certificate (i : Fin 3) :
    (∀ t,sixth9InverseBranches i t=(sixth9Alpha i:ℂ)-(sixth9Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 30 => sixth9InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth9InverseBranches i) (realPowerPolynomial (sixth9InverseCoefficients i)) t)) ∧
    |sixth9Alpha i-sixth9InverseCoefficients i 0|≤1/100000000 ∧
    |sixth9Slope i+sixth9InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth9_complete_validated_inverse
  apply certified_polynomial_graph 30 (sixth9InverseCoefficients i) (sixth9InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth9_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le






end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators



theorem sixth9_absolute_correction_budgets (i : Fin 3) :
    |sixth9InverseCoefficients i 2|+sixth9PolynomialDelta i+28*(1/100000000)≤
      sixth9CorrectionBudget i*(3/5) := by
  fin_cases i
  · change |(19677513678588942162870295217646800513/340282366920938463463374607431768211456:ℝ)|+(29/1000)+28*(1/100000000)≤(3/20)*(3/5)
    norm_num
  · change |(5840614215382452961074004406052374255/42535295865117307932921825928971026432:ℝ)|+(9/200)+28*(1/100000000)≤(31/100)*(3/5)
    norm_num
  · change |(-66402427401648565851462330466065794553/340282366920938463463374607431768211456:ℝ)|+(73/1000)+28*(1/100000000)≤(9/20)*(3/5)
    norm_num










end DerivativeChainContinuation

theorem solution (i : Fin 3) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 3/5≤z.re^2) :
    |(sixth9Remainder i z).re/z.re|≤ sixth9CorrectionBudget i ∧
      |(sixth9Remainder i z).im/z.im|≤ sixth9CorrectionBudget i := by
  have hc:=sixth9_branch_certificate i
  have hh:=certified_polynomial_signed_bounds 29 (sixth9InverseCoefficients i)
    (sixth9InverseBranches i) (1/100000000) (sixth9PolynomialDelta i)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth9_polynomial_error_budgets i)
    z hx hy (sixth9_inverse_norm z hx hX)
  have hK : 0≤ sixth9CorrectionBudget i := by fin_cases i <;> norm_num [sixth9CorrectionBudget]
  have hU : 3/5≤z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im]
  have hN:=sixth9_absolute_correction_budgets i
  have hKU:=mul_le_mul_of_nonneg_left hU hK
  apply scalar_inverse_intervals_absolute (sixth9InverseCoefficients i 2)
    (sixth9PolynomialDelta i+28*(1/100000000)) (z.re^2+z.im^2) (sixth9CorrectionBudget i)
    ((sixth9Remainder i z).re/z.re) ((sixth9Remainder i z).im/z.im)
    (by linarith) (by linarith) hh
