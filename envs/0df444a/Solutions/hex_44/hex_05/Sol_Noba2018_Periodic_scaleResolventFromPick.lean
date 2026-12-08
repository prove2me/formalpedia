-- Prove2me | solution 1 for Noba2018.Periodic.scaleResolventFromPick
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:48:41.873666+00:00
-- url     : https://prove2.me/submissions/d1801510-3a6f-4311-8fb2-bd2ade27eae1

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_be.hex_15.Thm_Noba2018_Periodic_pickIntegralAnalytic
import Theorems.hex_35.hex_63.Thm_Noba2018_Periodic_pickQuotientOriginLimit
import Theorems.hex_fe.hex_61.Thm_Noba2018_Periodic_stieltjesNoEndpointAtom
import Theorems.hex_07.hex_86.Thm_Noba2018_Periodic_compactStieltjesDifferenceMeasure
import Theorems.hex_d5.hex_82.Thm_Noba2018_Periodic_compactInverseMoment

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The gap between the actual Lévy divided difference and its compact
Stieltjes reciprocal is precisely the finite positive scale resolvent measure. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hroot : L.ψ a = q)
    (hdom : ∀ s > a, q < L.ψ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (hG : ∀ s > 0, s ≠ a → (L.ψ s-q)/(s-a) =
      q/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂μ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ → ℝ) (hu : Measurable u)
    (huI : ∀ x, u x ∈ Icc (0:ℝ) 1) (c : ℝ) (hc : 0 ≤ c)
    (hνI : ∀ s > 0, Integrable (fun x => (1+(s-1)*u x)⁻¹) ν)
    (hν : ∀ s > 0, (q/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂μ)⁻¹ =
      c+∫ x, (1+(s-1)*u x)⁻¹ ∂ν) :
    ∃ (ρ : Measure ℝ), IsFiniteMeasure ρ ∧ ρ (Iic 0) = 0 ∧ 0 < deriv L.ψ a ∧
      (∀ s > a, (L.ψ s-q)⁻¹ = (deriv L.ψ a)⁻¹/(s-a)-∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ρ) ∧
      IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ρ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂ρ) = q⁻¹ - (a*deriv L.ψ a)⁻¹ := by
  let d := q/a
  let k := L.σ^2/2
  let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
  let G (z : ℂ) := (d:ℂ)+(k:ℂ)*z+∫ t, F z t ∂μ
  let g (s : ℝ) := d+k*s+∫ t, s*(1+t)/(s+t) ∂μ
  let R (s : ℝ) := (g s)⁻¹
  have hd : 0 < d := div_pos hq ha
  have hk : 0 ≤ k := by unfold k; positivity
  have hGp (s : ℝ) (hs : 0 < s) : 0 < g s := by
    have hi : 0 ≤ ∫ t, s*(1+t)/(s+t) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hμ] with t ht
      exact (div_pos (mul_pos hs (add_pos zero_lt_one ht)) (add_pos hs ht)).le
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd (mul_nonneg hk hs.le)) hi
  have hre (s : ℝ) : G (s:ℂ) = (g s : ℂ) := by
    have he (t : ℝ) : F (s:ℂ) t = ((s*(1+t)/(s+t) : ℝ):ℂ) := by unfold F; push_cast; ring
    unfold G g
    simp only [he,integral_complex_ofReal,Complex.ofReal_add, Complex.ofReal_mul]
  have hg : AnalyticAt ℝ g a := by
    have haG : AnalyticAt ℂ G (a:ℂ) :=
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (d:ℂ)+(k:ℂ)*z) (a:ℂ)).add
        ((pickIntegralAnalytic μ hμ).1 (a:ℂ) (Or.inr (by simpa using ha)))
    have hAr : AnalyticAt ℝ G (a:ℂ) := haG.restrictScalars
    have hAq : AnalyticAt ℝ (fun s : ℝ => G (s:ℂ)) a := hAr.comp (Complex.ofRealCLM.analyticAt a)
    have hA' : AnalyticAt ℝ (fun s : ℝ => (G (s:ℂ)).re) a :=
      AnalyticAt.comp (f := fun s : ℝ => G (s:ℂ)) (x := a) (Complex.reCLM.analyticAt (G (a:ℂ))) hAq
    have he : (fun s : ℝ => (G (s:ℂ)).re) = g := by
      funext s
      rw [hre,Complex.ofReal_re]
    rw [← he]
    exact hA'
  have hψ : HasDerivAt L.ψ (g a) a := by
    have H := (((hasDerivAt_id a).sub_const a).mul hg.differentiableAt.hasDerivAt).const_add q
    have hH : HasDerivAt (fun s : ℝ => q+(s-a)*g s) (g a) a := by
      simpa only [id_eq,sub_self,one_mul,zero_mul,add_zero,Pi.mul_def] using H
    apply hH.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha] with s hs
    by_cases hsa : s = a
    · simp [hsa,hroot]
    · have he := (div_eq_iff (sub_ne_zero.mpr hsa)).mp (hG s hs hsa)
      change L.ψ s-q = g s*(s-a) at he
      linarith [mul_comm (g s) (s-a)]
  have hlim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 d⁻¹) := pickQuotientOriginLimit μ hμ d k hd
  have h0 := stieltjesNoEndpointAtom ν u hu huI R c d⁻¹ hc hνI hν hlim
  obtain ⟨ρ,hρfin,hρp,hρ⟩ := compactStieltjesDifferenceMeasure ν u hu huI h0 R c a ha hν
  letI : IsFiniteMeasure ρ := hρfin
  have hco : R a = (deriv L.ψ a)⁻¹ := by rw [hψ.deriv]
  obtain ⟨hInv,hInvV⟩ := compactInverseMoment ρ R a d⁻¹ ha hlim hρ
  have hiEq : (d⁻¹-R a)/a = q⁻¹ - (a*deriv L.ψ a)⁻¹ := by
    rw [hco]
    have hδ : 0 < deriv L.ψ a := by rw [hψ.deriv]; exact hGp a ha
    dsimp [d]
    field_simp [hq.ne',ha.ne',hδ.ne'] <;> ring
  refine ⟨ρ,hρfin,hρp,by rw [hψ.deriv]; exact hGp a ha,?_,hInv,hInvV.trans hiEq⟩
  intro s hs
  have hs0 : 0 < s := ha.trans hs
  have hne : s ≠ a := hs.ne'
  have hv : R s/(s-a) = (L.ψ s-q)⁻¹ := by
    have he : g s = (L.ψ s-q)/(s-a) := (hG s hs0 hne).symm
    unfold R
    rw [he]
    field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr (hdom s hs).ne'] <;> ring
  have hsolve := hρ s hs0 hne
  rw [sub_div,hv,hco] at hsolve
  linarith

#print axioms solution
