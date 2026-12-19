-- Prove2me | solution 1 for DerivativeChainContinuation.sixth11_inverse_positive_im
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:34:08.082652+00:00
-- url     : https://prove2.me/submissions/a46d8c54-8753-4fd2-8f3c-3806669b8194

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
import Definitions.hex_87.hex_57.Def_DerivativeChainContinuation_Sixth11CompleteInverse
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_d4.hex_91.Thm_DerivativeChainContinuation_inverse_graph_positive_phase_budget
import Theorems.hex_da.hex_4a.Thm_DerivativeChainContinuation_sixth11_branch_correction_bounds
import Theorems.hex_b7.hex_f6.Thm_DerivativeChainContinuation_sixth11_initial_coefficient_bounds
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
theorem sixth11_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 4/5≤z.re^2) : ‖z⁻¹‖^2≤5/4 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]






end DerivativeChainContinuation


set_option autoImplicit false
namespace DerivativeChainContinuation








theorem sixth11_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth11InverseCoefficients i) t=sixth11InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation






 theorem sixth11_branch_certificate (i : Fin 3) :
    (∀ t,sixth11InverseBranches i t=(sixth11Alpha i:ℂ)-(sixth11Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 23 => sixth11InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth11InverseBranches i) (realPowerPolynomial (sixth11InverseCoefficients i)) t)) ∧
    |sixth11Alpha i-sixth11InverseCoefficients i 0|≤1/100000000 ∧
    |sixth11Slope i+sixth11InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth11_complete_validated_inverse
  apply certified_polynomial_graph 23 (sixth11InverseCoefficients i) (sixth11InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth11_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth11_branch_scalar_bounds (i : Fin 3) :
    sixth11AlphaLower i<sixth11Alpha i ∧ sixth11Alpha i<sixth11AlphaUpper i ∧
    sixth11SlopeLower i<sixth11Slope i ∧ sixth11Slope i<sixth11SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth11_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth11_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth11_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth11_branch_graph (i : Fin 3) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth11InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth11Alpha i:ℂ)*z^2-(sixth11Slope i:ℂ)+sixth11Remainder i z/z :=
  certified_polynomial_graph_at 23 (sixth11InverseCoefficients i) (sixth11InverseBranches i)
    (sixth11_branch_certificate i).1 Γ z hz hv

theorem sixth11_branch_cover (t v : ℂ) (ht : ‖t‖≤5/4) (hv : sixth11G t v=0) :
    ∃ i,v=sixth11InverseBranches i t :=
  (Classical.choose_spec sixth11_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open DerivativeChainPrivate
theorem sixth11_positive_phase_of_inverse (Γ z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 4/5≤z.re^2)
    (hroot : sixth11G (z⁻¹^2) (Γ/z^3)=0) : 0<(Γ/z).im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have ht : ‖z⁻¹^2‖≤5/4 := by rw [norm_pow]; linarith [sixth11_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth11_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hg:=sixth11_branch_graph i Γ z hz hi.symm
  have hc:=sixth11_branch_correction_bounds i z hx hy hX
  have hα:=(sixth11_branch_scalar_bounds i).1
  have hαpos : 0<sixth11AlphaLower i := by fin_cases i <;> norm_num [sixth11AlphaLower]
  have hgap0 : sixth11CorrectionBudget i<sixth11AlphaLower i*(4/5) := by
    fin_cases i <;> norm_num [sixth11CorrectionBudget,sixth11AlphaLower]
  apply inverse_graph_positive_phase_budget Γ z (sixth11Remainder i z)
    (sixth11Alpha i) (sixth11Slope i) (sixth11CorrectionBudget i) (4/5) hx hy
    (by nlinarith [sq_nonneg z.im]) (by linarith) (by nlinarith) (abs_le.mp hc.1).2 (abs_le.mp hc.2).1 hg

theorem sixth11_inverse_conjugate (t w : ℂ) (h : sixth11G t w=0) :
    sixth11G (starRingEnd ℂ t) (starRingEnd ℂ w)=0 := by
  simpa only [sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,map_add,map_sub,map_mul,map_pow,
    map_neg,map_ofNat,map_zero] using congrArg (starRingEnd ℂ) h


end DerivativeChainContinuation

theorem solution (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 4/5≤z.re^2)
    (hroot : sixth11G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have hy : 0≤z.im := by
    by_contra hn
    have hneg : z.im<0 := lt_of_not_ge hn
    have hc:=sixth11_inverse_conjugate (z⁻¹^2) (Γ/z^3) hroot
    have hroot' : sixth11G ((starRingEnd ℂ z)⁻¹^2)
        ((starRingEnd ℂ Γ)/(starRingEnd ℂ z)^3)=0 := by simpa only [map_pow,map_inv₀,map_div₀] using hc
    have hp:=sixth11_positive_phase_of_inverse (starRingEnd ℂ Γ) (starRingEnd ℂ z)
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
  have ht : ‖z⁻¹^2‖≤5/4 := by rw [norm_pow]; linarith [sixth11_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth11_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hu : |z.re⁻¹^2|≤2 := by
    have ht2 : ‖z⁻¹^2‖≤2 := by linarith
    rw [he] at ht2
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs] using ht2
  have hr:=(Classical.choose_spec sixth11_complete_validated_inverse).2.2.1 i (z.re⁻¹^2) hu
  change (sixth11InverseBranches i ((z.re⁻¹^2:ℝ):ℂ)).im=0 at hr
  have hW : (sixth11InverseBranches i (z⁻¹^2)).im=0 := by
    rw [he]
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow] using hr
  have hΓ : Γ=sixth11InverseBranches i (z⁻¹^2)*z^3 := by rw [←hi]; field_simp
  have hΓI : Γ.im=0 := by
    rw [hΓ,Complex.mul_im,hW,zero_mul,add_zero,he]
    simp [←Complex.ofReal_pow]
  linarith
