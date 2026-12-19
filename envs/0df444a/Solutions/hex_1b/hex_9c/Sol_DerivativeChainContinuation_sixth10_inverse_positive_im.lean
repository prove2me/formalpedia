-- Prove2me | solution 1 for DerivativeChainContinuation.sixth10_inverse_positive_im
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T05:45:15.58755+00:00
-- url     : https://prove2.me/submissions/d2b75650-ae4b-4e60-a979-5c17ce7a2c95

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
import Definitions.hex_a4.hex_cc.Def_DerivativeChainContinuation_Sixth10CentreSeparation
import Definitions.hex_b2.hex_b9.Def_DerivativeChainContinuation_Sixth10GraphCoefficientDefs
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_d8.hex_b2.Def_DerivativeChainContinuation_Sixth10OneValidated
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_b0.hex_a2.Def_DerivativeChainContinuation_Sixth10ThreeValidated
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_49.hex_8a.Def_DerivativeChainContinuation_Sixth10TwoValidated
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_d4.hex_91.Thm_DerivativeChainContinuation_inverse_graph_positive_phase_budget
import Theorems.hex_5f.hex_10.Thm_DerivativeChainContinuation_sixth10_initial_coefficient_bounds
import Theorems.hex_fd.hex_2f.Thm_DerivativeChainContinuation_sixth10_polynomial_error_budgets

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

noncomputable def sixth10InverseCentres (i : Fin 3) : ℂ → ℂ :=
  ![sixth10OneP,sixth10TwoP,sixth10ThreeP] i
noncomputable def sixth10InverseEquation (t : ℂ) : Polynomial ℂ :=
  C (sixth10G0 t)+C (sixth10G1 t)*X+C (sixth10G2 t)*X^2-C 60*X^3

theorem sixth10_inverse_equation_eval (t w : ℂ) :
    (sixth10InverseEquation t).eval w=sixth10G t w := by
  simp [sixth10InverseEquation,sixth10G]

theorem sixth10_inverse_equation_nonzero (t : ℂ) : sixth10InverseEquation t≠0 := by
  intro h
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
  norm_num [sixth10InverseEquation,coeff_add,coeff_sub,coeff_C_mul_X,coeff_C_mul_X_pow] at hh

theorem sixth10_inverse_equation_degree (t : ℂ) : (sixth10InverseEquation t).natDegree≤3 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · have hh : (C (sixth10G1 t)*X).natDegree≤1 := by
          simpa using natDegree_C_mul_X_pow_le (sixth10G1 t) 1
        exact hh.trans (by omega)
    · exact (natDegree_C_mul_X_pow_le (sixth10G2 t) 2).trans (by omega)
  · exact natDegree_C_mul_X_pow_le 60 3

theorem sixth10_inverse_cover (W : Fin 3 → ℂ → ℂ)
    (hnear : ∀ i t,‖t‖≤2 → ‖W i t-sixth10InverseCentres i t‖≤1/100000000)
    (hroot : ∀ i t,‖t‖≤2 → sixth10G t (W i t)=0)
    (t v : ℂ) (ht : ‖t‖≤3/2) (hv : sixth10G t v=0) : ∃ i,v=W i t := by
  have ht2 : ‖t‖≤2 := by linarith
  have h10 : W 1 t≠W 0 t := certified_roots_distinct
    (sixth10TwoP t) (sixth10OneP t) (W 1 t) (W 0 t) (1/100000000) (1/2)
    (by norm_num) (sixth10_centres_separated_two t ht) (hnear 1 t ht2) (hnear 0 t ht2)
  have h20 : W 2 t≠W 0 t := certified_roots_distinct
    (sixth10ThreeP t) (sixth10OneP t) (W 2 t) (W 0 t) (1/100000000) (1/2)
    (by norm_num) (sixth10_centres_separated_three t ht) (hnear 2 t ht2) (hnear 0 t ht2)
  have h21 : W 2 t≠W 1 t := certified_roots_distinct
    (sixth10ThreeP t) (sixth10TwoP t) (W 2 t) (W 1 t) (1/100000000) (1/2)
    (by norm_num) (sixth10_centres_separated_fast t ht) (hnear 2 t ht2) (hnear 1 t ht2)
  have hinj : Function.Injective (fun i => W i t) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  apply finite_polynomial_roots_cover 3 (sixth10InverseEquation t)
    (sixth10_inverse_equation_nonzero t) (sixth10_inverse_equation_degree t) (fun i => W i t) hinj
  · intro i
    rw [sixth10_inverse_equation_eval]
    exact hroot i t ht2
  · rw [sixth10_inverse_equation_eval]
    exact hv

theorem sixth10_complete_validated_inverse :
    ∃ W : Fin 3 → ℂ → ℂ,
      (∀ i t,‖t‖≤2 → ‖W i t-sixth10InverseCentres i t‖≤1/100000000 ∧ sixth10G t (W i t)=0) ∧
      (∀ i,DifferentiableOn ℂ (W i) (Metric.ball 0 2)) ∧
      (∀ i (x : ℝ),|x|≤2 → (W i (x:ℂ)).im=0) ∧
      (∀ t v : ℂ,‖t‖≤3/2 → sixth10G t v=0 → ∃ i,v=W i t) := by
  obtain ⟨W0,h0,d0,r0⟩ := sixth10One_validated_inverse
  obtain ⟨W1,h1,d1,r1⟩ := sixth10Two_validated_inverse
  obtain ⟨W2,h2,d2,r2⟩ := sixth10Three_validated_inverse
  let W : Fin 3 → ℂ → ℂ := ![W0,W1,W2]
  have hb : ∀ i t,‖t‖≤2 → ‖W i t-sixth10InverseCentres i t‖≤1/100000000 ∧ sixth10G t (W i t)=0 := by
    intro i t ht
    fin_cases i
    · exact h0 t ht
    · exact h1 t ht
    · exact h2 t ht
  refine ⟨W,hb,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
  · intro i x hx
    fin_cases i
    · exact r0 x hx
    · exact r1 x hx
    · exact r2 x hx
  · intro t v ht hv
    exact sixth10_inverse_cover W (fun i u hu => (hb i u hu).1)
      (fun i u hu => (hb i u hu).2) t v ht hv
end DerivativeChainContinuation

end

section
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

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
theorem sixth10_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth10InverseCoefficients i) t=sixth10InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

noncomputable def sixth10InverseBranches : Fin 3 → ℂ → ℂ :=
  Classical.choose sixth10_complete_validated_inverse
noncomputable def sixth10Alpha (i : Fin 3) : ℝ := certifiedGraphAlpha (sixth10InverseBranches i)
noncomputable def sixth10Slope (i : Fin 3) : ℝ := certifiedGraphSlope (sixth10InverseBranches i)
noncomputable def sixth10Remainder (i : Fin 3) (z : ℂ) : ℂ :=
  certifiedPolynomialRemainder (sixth10InverseCoefficients i) (sixth10InverseBranches i) z

 theorem sixth10_branch_certificate (i : Fin 3) :
    (∀ t,sixth10InverseBranches i t=(sixth10Alpha i:ℂ)-(sixth10Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 31 => sixth10InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth10InverseBranches i) (realPowerPolynomial (sixth10InverseCoefficients i)) t)) ∧
    |sixth10Alpha i-sixth10InverseCoefficients i 0|≤1/100000000 ∧
    |sixth10Slope i+sixth10InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth10InverseBranches i)
      (realPowerPolynomial (sixth10InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth10InverseBranches i)
      (realPowerPolynomial (sixth10InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth10InverseBranches i)
      (realPowerPolynomial (sixth10InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth10_complete_validated_inverse
  apply certified_polynomial_graph 31 (sixth10InverseCoefficients i) (sixth10InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth10_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth10_branch_scalar_bounds (i : Fin 3) :
    sixth10AlphaLower i<sixth10Alpha i ∧ sixth10Alpha i<sixth10AlphaUpper i ∧
    sixth10SlopeLower i<sixth10Slope i ∧ sixth10Slope i<sixth10SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth10_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth10_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth10_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth10_branch_graph (i : Fin 3) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth10InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth10Alpha i:ℂ)*z^2-(sixth10Slope i:ℂ)+sixth10Remainder i z/z :=
  certified_polynomial_graph_at 31 (sixth10InverseCoefficients i) (sixth10InverseBranches i)
    (sixth10_branch_certificate i).1 Γ z hz hv

theorem sixth10_branch_cover (t v : ℂ) (ht : ‖t‖≤3/2) (hv : sixth10G t v=0) :
    ∃ i,v=sixth10InverseBranches i t :=
  (Classical.choose_spec sixth10_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth10_absolute_correction_budgets (i : Fin 3) :
    |sixth10InverseCoefficients i 2|+sixth10PolynomialDelta i+28*(1/100000000)≤
      sixth10CorrectionBudget i*(7/10) := by
  fin_cases i
  · change |(14700762419561096159360240730975429331/340282366920938463463374607431768211456:ℝ)|+(17/1000)+28*(1/100000000)≤(87/1000)*(7/10)
    norm_num
  · change |(9437730988390105281216527012887300929/85070591730234615865843651857942052864:ℝ)|+(13/200)+28*(1/100000000)≤(63/250)*(7/10)
    norm_num
  · change |(117689497087347714447460954933359472681/340282366920938463463374607431768211456:ℝ)|+(41/500)+28*(1/100000000)≤(153/250)*(7/10)
    norm_num

end DerivativeChainContinuation

end

section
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

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
theorem sixth10_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 7/10≤z.re^2) : ‖z⁻¹‖^2≤10/7 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]

theorem sixth10_branch_correction_bounds (i : Fin 3) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 7/10≤z.re^2) :
    |(sixth10Remainder i z).re/z.re|≤ sixth10CorrectionBudget i ∧
      |(sixth10Remainder i z).im/z.im|≤ sixth10CorrectionBudget i := by
  have hc:=sixth10_branch_certificate i
  have hh:=certified_polynomial_signed_bounds 30 (sixth10InverseCoefficients i)
    (sixth10InverseBranches i) (1/100000000) (sixth10PolynomialDelta i)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth10_polynomial_error_budgets i)
    z hx hy (by linarith [sixth10_inverse_norm z hx hX])
  have hK : 0≤ sixth10CorrectionBudget i := by fin_cases i <;> norm_num [sixth10CorrectionBudget]
  have hU : 7/10≤z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im]
  have hN:=sixth10_absolute_correction_budgets i
  have hKU:=mul_le_mul_of_nonneg_left hU hK
  apply scalar_inverse_intervals_absolute (sixth10InverseCoefficients i 2)
    (sixth10PolynomialDelta i+28*(1/100000000)) (z.re^2+z.im^2) (sixth10CorrectionBudget i)
    ((sixth10Remainder i z).re/z.re) ((sixth10Remainder i z).im/z.im)
    (by linarith) (by linarith) hh

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open DerivativeChainPrivate
theorem sixth10_positive_phase_of_inverse (Γ z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 7/10≤z.re^2)
    (hroot : sixth10G (z⁻¹^2) (Γ/z^3)=0) : 0<(Γ/z).im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have ht : ‖z⁻¹^2‖≤3/2 := by rw [norm_pow]; linarith [sixth10_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth10_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hg:=sixth10_branch_graph i Γ z hz hi.symm
  have hc:=sixth10_branch_correction_bounds i z hx hy hX
  have hα:=(sixth10_branch_scalar_bounds i).1
  have hαpos : 0<sixth10AlphaLower i := by fin_cases i <;> norm_num [sixth10AlphaLower]
  have hgap0 : sixth10CorrectionBudget i<sixth10AlphaLower i*(7/10) := by
    fin_cases i <;> norm_num [sixth10CorrectionBudget,sixth10AlphaLower]
  apply inverse_graph_positive_phase_budget Γ z (sixth10Remainder i z)
    (sixth10Alpha i) (sixth10Slope i) (sixth10CorrectionBudget i) (7/10) hx hy
    (by nlinarith [sq_nonneg z.im]) (by linarith) (by nlinarith) (abs_le.mp hc.1).2 (abs_le.mp hc.2).1 hg

theorem sixth10_inverse_conjugate (t w : ℂ) (h : sixth10G t w=0) :
    sixth10G (starRingEnd ℂ t) (starRingEnd ℂ w)=0 := by
  simpa only [sixth10G,sixth10G0,sixth10G1,sixth10G2,map_add,map_sub,map_mul,map_pow,
    map_neg,map_ofNat,map_zero] using congrArg (starRingEnd ℂ) h

theorem sixth10_inverse_positive_im (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 7/10≤z.re^2)
    (hroot : sixth10G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by
  have hz : z≠0 := by intro he; simp [he] at hx
  have hy : 0≤z.im := by
    by_contra hn
    have hneg : z.im<0 := lt_of_not_ge hn
    have hc:=sixth10_inverse_conjugate (z⁻¹^2) (Γ/z^3) hroot
    have hroot' : sixth10G ((starRingEnd ℂ z)⁻¹^2)
        ((starRingEnd ℂ Γ)/(starRingEnd ℂ z)^3)=0 := by simpa only [map_pow,map_inv₀,map_div₀] using hc
    have hp:=sixth10_positive_phase_of_inverse (starRingEnd ℂ Γ) (starRingEnd ℂ z)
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
  have ht : ‖z⁻¹^2‖≤3/2 := by rw [norm_pow]; linarith [sixth10_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth10_branch_cover (z⁻¹^2) (Γ/z^3) ht hroot
  have hu : |z.re⁻¹^2|≤2 := by
    have ht2 : ‖z⁻¹^2‖≤2 := by linarith
    rw [he] at ht2
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs] using ht2
  have hr:=(Classical.choose_spec sixth10_complete_validated_inverse).2.2.1 i (z.re⁻¹^2) hu
  change (sixth10InverseBranches i ((z.re⁻¹^2:ℝ):ℂ)).im=0 at hr
  have hW : (sixth10InverseBranches i (z⁻¹^2)).im=0 := by
    rw [he]
    simpa only [←Complex.ofReal_inv,←Complex.ofReal_pow] using hr
  have hΓ : Γ=sixth10InverseBranches i (z⁻¹^2)*z^3 := by rw [←hi]; field_simp
  have hΓI : Γ.im=0 := by
    rw [hΓ,Complex.mul_im,hW,zero_mul,add_zero,he]
    simp [←Complex.ofReal_pow]
  linarith
end DerivativeChainContinuation

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem solution (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 7/10≤z.re^2)
    (hroot : sixth10G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im :=
  DerivativeChainContinuation.sixth10_inverse_positive_im Γ z hR hI hx hX hroot
