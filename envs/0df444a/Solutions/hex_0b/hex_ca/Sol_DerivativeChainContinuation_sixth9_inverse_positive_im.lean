-- Prove2me | solution 1 for DerivativeChainContinuation.sixth9_inverse_positive_im
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:26:47.613239+00:00
-- url     : https://prove2.me/submissions/143f0105-1f86-49d9-8540-08367c6b1d49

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
import Theorems.hex_d4.hex_91.Thm_DerivativeChainContinuation_inverse_graph_positive_phase_budget
import Theorems.hex_25.hex_46.Thm_DerivativeChainContinuation_sixth9_branch_correction_bounds
import Theorems.hex_90.hex_57.Thm_DerivativeChainContinuation_sixth9_initial_coefficient_bounds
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
open scoped BigOperators











theorem certified_polynomial_graph_at (n : ℕ) (c : Fin (n+2) → ℝ) (W : ℂ → ℂ)
    (hgraph : ∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(realPowerPolynomial (fun i : Fin n => c i.succ.succ) t+
        certifiedGraphTail W (realPowerPolynomial c) t))
    (Γ z : ℂ) (hz : z≠0) (hvalue : W (z⁻¹^2)=Γ/z^3) :
    Γ/z=(certifiedGraphAlpha W:ℂ)*z^2-(certifiedGraphSlope W:ℂ)+
      certifiedPolynomialRemainder c W z/z := by
  have hh := hgraph (z⁻¹^2)
  rw [hvalue] at hh
  unfold certifiedPolynomialRemainder
  field_simp at hh ⊢
  linear_combination hh


end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 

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

theorem sixth9_branch_scalar_bounds (i : Fin 3) :
    sixth9AlphaLower i<sixth9Alpha i ∧ sixth9Alpha i<sixth9AlphaUpper i ∧
    sixth9SlopeLower i<sixth9Slope i ∧ sixth9Slope i<sixth9SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth9_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth9_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth9_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth9_branch_graph (i : Fin 3) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth9InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth9Alpha i:ℂ)*z^2-(sixth9Slope i:ℂ)+sixth9Remainder i z/z :=
  certified_polynomial_graph_at 30 (sixth9InverseCoefficients i) (sixth9InverseBranches i)
    (sixth9_branch_certificate i).1 Γ z hz hv

theorem sixth9_branch_cover (t v : ℂ) (ht : ‖t‖≤2) (hv : sixth9G t v=0) :
    ∃ i,v=sixth9InverseBranches i t :=
  (Classical.choose_spec sixth9_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open DerivativeChainPrivate



theorem sixth9_positive_phase_of_inverse (Γ z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 3/5≤z.re^2)
    (hroot : sixth9G (z⁻¹^2) (Γ/z^3)=0) : 0<(Γ/z).im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have ht : ‖z⁻¹^2‖≤2 := by rw [norm_pow]; linarith [sixth9_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth9_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hg:=sixth9_branch_graph i Γ z hz hi.symm
  have hc:=sixth9_branch_correction_bounds i z hx hy hX
  have hα:=(sixth9_branch_scalar_bounds i).1
  have hαpos : 0<sixth9AlphaLower i := by fin_cases i <;> norm_num [sixth9AlphaLower]
  have hgap0 : sixth9CorrectionBudget i<sixth9AlphaLower i*(3/5) := by
    fin_cases i <;> norm_num [sixth9CorrectionBudget,sixth9AlphaLower]
  apply inverse_graph_positive_phase_budget Γ z (sixth9Remainder i z)
    (sixth9Alpha i) (sixth9Slope i) (sixth9CorrectionBudget i) (3/5) hx hy
    (by nlinarith [sq_nonneg z.im]) (by linarith) (by nlinarith) (abs_le.mp hc.1).2 (abs_le.mp hc.2).1 hg

theorem sixth9_inverse_conjugate (t w : ℂ) (h : sixth9G t w=0) :
    sixth9G (starRingEnd ℂ t) (starRingEnd ℂ w)=0 := by
  simpa only [sixth9G,sixth9G0,sixth9G1,sixth9G2,map_add,map_sub,map_mul,map_pow,
    map_neg,map_ofNat,map_zero] using congrArg (starRingEnd ℂ) h


end DerivativeChainContinuation

theorem solution (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 3/5≤z.re^2)
    (hroot : sixth9G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have hy : 0≤z.im := by
    by_contra hn
    have hneg : z.im<0 := lt_of_not_ge hn
    have hc:=sixth9_inverse_conjugate (z⁻¹^2) (Γ/z^3) hroot
    have hroot' : sixth9G ((starRingEnd ℂ z)⁻¹^2)
        ((starRingEnd ℂ Γ)/(starRingEnd ℂ z)^3)=0 := by simpa only [map_pow,map_inv₀,map_div₀] using hc
    have hp:=sixth9_positive_phase_of_inverse (starRingEnd ℂ Γ) (starRingEnd ℂ z)
      (by simpa using hx) (by simpa using neg_pos.mpr hneg) (by simpa using hX) hroot'
    have hrat : 0≤(Γ/z).im := by
      rw [Complex.div_im,←sub_div]
      exact div_nonneg (by nlinarith [mul_nonneg hI.le hx.le,mul_nonpos_of_nonneg_of_nonpos hR hneg.le])
        (Complex.normSq_nonneg z)
    have he : (starRingEnd ℂ Γ)/(starRingEnd ℂ z)=starRingEnd ℂ (Γ/z) := by simp
    rw [he,Complex.conj_im] at hp
    linarith
  by_contra hn
  have hzero : z.im=0 := le_antisymm (le_of_not_gt hn) hy
  have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hzero]
  have ht : ‖z⁻¹^2‖≤2 := by rw [norm_pow]; linarith [sixth9_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth9_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hu : |z.re⁻¹^2|≤2 := by
    rw [he] at ht
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs] using ht
  have hr:=(Classical.choose_spec sixth9_complete_validated_inverse).2.2.1 i (z.re⁻¹^2) hu
  change (sixth9InverseBranches i ((z.re⁻¹^2:ℝ):ℂ)).im=0 at hr
  have hW : (sixth9InverseBranches i (z⁻¹^2)).im=0 := by
    rw [he]
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow] using hr
  have hΓ : Γ=sixth9InverseBranches i (z⁻¹^2)*z^3 := by rw [←hi]; field_simp
  have hΓI : Γ.im=0 := by
    rw [hΓ,Complex.mul_im,hW,zero_mul,add_zero,he]
    simp [←Complex.ofReal_pow]
  linarith
