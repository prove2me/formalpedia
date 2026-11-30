-- Prove2me | solution 1 for Arxiv1810_02867.same_medium_correlation_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-11-29T04:36:00.751002+00:00
-- url     : https://prove2.me/submissions/f8ee5c1f-e720-46db-b7cc-488f2c2d0ae3

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Arxiv1810_02867_Basic

open MeasureTheory Matrix

noncomputable section
namespace Arxiv1810_02867.CorrelationReciprocityProof

def flux (SA SB : FreqState) (x : Plane) (r : Fin 2) : ℂ :=
  starRingEnd ℂ (SA.P x) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.P x

def contrast (SA SB : FreqState) (x : Plane) : ℂ :=
  ((SB.alpha x - SA.alpha x : ℝ) : ℂ) * starRingEnd ℂ (SA.P x) * SB.P x +
    ∑ r, ∑ s, ((SB.beta x r s - SA.beta x r s : ℝ) : ℂ) *
      starRingEnd ℂ (SA.Q x r) * SB.Q x s

def coupling (SA SB : FreqState) (x : Plane) : ℂ :=
  ∑ r, ((SB.gamma x r - SA.gamma x r : ℝ) : ℂ) * flux SA SB x r

def sources (SA SB : FreqState) (x : Plane) : ℂ :=
  (∑ r, (starRingEnd ℂ (SA.C x r) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.C x r)) +
    starRingEnd ℂ (SA.P x) * SB.B x + starRingEnd ℂ (SA.B x) * SB.P x

/-- Conjugation commutes with the real coordinate-line derivative. -/
theorem pd_conj (f : Plane → ℂ) (hf : ContDiff ℝ 1 f) (r : Fin 2) (x : Plane) :
    pd r (fun y => starRingEnd ℂ (f y)) x = starRingEnd ℂ (pd r f x) := by
  have hd := ((hf.comp (contDiff_update 1 x r)).differentiable (by norm_num) (x r)).hasDerivAt
  exact hd.star.deriv

/-- The coordinate-line product rule for the correlation flux. -/
theorem pd_mul_add (f g h k : Plane → ℂ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 1 k) (r : Fin 2) (x : Plane) :
    pd r (fun y => f y * g y + h y * k y) x =
      pd r f x * g x + f x * pd r g x +
        (pd r h x * k x + h x * pd r k x) := by
  have hd (a : Plane → ℂ) (ha : ContDiff ℝ 1 a) :
      HasDerivAt (fun y => a (Function.update x r y)) (pd r a x) (x r) :=
    ((ha.comp (contDiff_update 1 x r)).differentiable (by norm_num) (x r)).hasDerivAt
  have hp := (((hd f hf).fun_mul (hd g hg)).fun_add
    ((hd h hh).fun_mul (hd k hk))).deriv
  simpa only [pd, Function.update_eq_self] using hp

/-- Substitute the conjugated A equations and the B equations into the flux divergence. -/
theorem divergence_identity (ω : ℝ) (D : Set Plane) (SA SB : FreqState)
    (hA : FreqEqs ω SA D) (hB : FreqEqs ω SB D)
    (hregA : SA.Regular) (hregB : SB.Regular)
    (hsymA : ∀ x r s, SA.beta x r s = SA.beta x s r)
    (hsymB : ∀ x r s, SB.beta x r s = SB.beta x s r) (x : Plane) (hx : x ∈ D) :
    (∑ r, pd r (fun y => flux SA SB y r) x) =
      Complex.I * ω * contrast SA SB x + Complex.I * ω * coupling SA SB x + sources SA SB x := by
  have hQA (r : Fin 2) : ContDiff ℝ 1 (fun y => SA.Q y r) :=
    (contDiff_apply ℝ ℂ r).comp hregA.2.1
  have hQB (r : Fin 2) : ContDiff ℝ 1 (fun y => SB.Q y r) :=
    (contDiff_apply ℝ ℂ r).comp hregB.2.1
  have hPAstar : ContDiff ℝ 1 (fun y => starRingEnd ℂ (SA.P y)) :=
    Complex.conjCLE.contDiff.comp hregA.1
  have hQAstar (r : Fin 2) : ContDiff ℝ 1 (fun y => starRingEnd ℂ (SA.Q y r)) :=
    Complex.conjCLE.contDiff.comp (hQA r)
  unfold flux
  simp_rw [pd_mul_add _ _ _ _ hPAstar (hQB _) (hQAstar _) hregB.1,
    pd_conj _ hregA.1, pd_conj _ (hQA _)]
  have ha0 := congrArg (starRingEnd ℂ) (hA x hx).1
  have ha1 := congrArg (starRingEnd ℂ) ((hA x hx).2 0)
  have ha2 := congrArg (starRingEnd ℂ) ((hA x hx).2 1)
  have hb0 := (hB x hx).1
  have hb1 := (hB x hx).2 0
  have hb2 := (hB x hx).2 1
  simp only [Fin.sum_univ_two, map_add, map_sub, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal] at ha0 ha1 ha2
  simp only [contrast, coupling, sources, flux, Fin.sum_univ_two, Complex.ofReal_sub] at hb0 hb1 hb2 ⊢
  simp only [hsymA x 0 1, hsymB x 0 1] at ha1 hb1 ⊢
  linear_combination SB.Q x 0 * ha1 + SB.Q x 1 * ha2 +
    starRingEnd ℂ (SA.Q x 0) * hb1 + starRingEnd ℂ (SA.Q x 1) * hb2 +
    starRingEnd ℂ (SA.P x) * hb0 + SB.P x * ha0

/-- All three volume densities are continuous, including the contrast terms. -/
theorem terms_continuous (SA SB : FreqState) (hregA : SA.Regular) (hregB : SB.Regular) :
    Continuous (contrast SA SB) ∧ Continuous (coupling SA SB) ∧ Continuous (sources SA SB) := by
  rcases hregA with ⟨hPA, hQA, hBA, hCA, haA, hbA, hgA⟩
  rcases hregB with ⟨hPB, hQB, hBB, hCB, haB, hbB, hgB⟩
  have hPAc := hPA.continuous
  have hQAc := hQA.continuous
  have hPBc := hPB.continuous
  have hQBc := hQB.continuous
  unfold contrast coupling sources flux
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

/-- Continuity on the whole finite-dimensional plane gives integrability on the bounded domain. -/
theorem integrableOn_domain (G : GaussDomain) (f : Plane → ℂ) (hf : Continuous f) :
    IntegrableOn f G.D := by
  exact (hf.continuousOn.integrableOn_compact G.isBounded_D.isCompact_closure).mono_set
    subset_closure

end Arxiv1810_02867.CorrelationReciprocityProof

open Arxiv1810_02867 Arxiv1810_02867.CorrelationReciprocityProof

theorem grouped_correlation_identity (ω : ℝ) (G : GaussDomain) (SA SB : FreqState)
    (hA : FreqEqs ω SA G.D) (hB : FreqEqs ω SB G.D) (hregA : SA.Regular) (hregB : SB.Regular)
    (hsymA : ∀ x r s, SA.beta x r s = SA.beta x s r)
    (hsymB : ∀ x r s, SB.beta x r s = SB.beta x s r) :
    (∫ x, ∑ r, flux SA SB x r * (G.normal x r : ℂ) ∂G.sigma) =
      Complex.I * ω * (∫ x in G.D, contrast SA SB x) +
        Complex.I * ω * (∫ x in G.D, coupling SA SB x) +
          (∫ x in G.D, sources SA SB x) := by
  have hF : ContDiff ℝ 1 (flux SA SB) := by
    apply contDiff_pi.mpr
    intro r
    exact ((Complex.conjCLE.contDiff.comp hregA.1).mul
      ((contDiff_apply ℝ ℂ r).comp hregB.2.1)).add
      ((Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ r).comp hregA.2.1)).mul hregB.1)
  obtain ⟨hc, hk, hs⟩ := terms_continuous SA SB hregA hregB
  have hic := (integrableOn_domain G _ hc).const_mul (Complex.I * ω)
  have hik := (integrableOn_domain G _ hk).const_mul (Complex.I * ω)
  have his := integrableOn_domain G _ hs
  change (∫ x, ∑ r, flux SA SB x r * (G.normal x r : ℂ) ∂G.sigma) =
    Complex.I * ω * (∫ x in G.D, contrast SA SB x) +
      Complex.I * ω * (∫ x in G.D, coupling SA SB x) + ∫ x in G.D, sources SA SB x
  calc
    _ = ∫ x in G.D, ∑ r, pd r (fun y => flux SA SB y r) x := G.gauss _ hF
    _ = ∫ x in G.D, (Complex.I * ω * contrast SA SB x +
        Complex.I * ω * coupling SA SB x + sources SA SB x) :=
      setIntegral_congr_fun G.isOpen_D.measurableSet (fun x hx =>
        divergence_identity ω G.D SA SB hA hB hregA hregB hsymA hsymB x hx)
    _ = _ := by
      rw [integral_add (hic.fun_add hik) his, integral_add hic hik,
        integral_const_mul, integral_const_mul]

theorem solution (ω : ℝ) (G : GaussDomain) (SA SB : FreqState)
    (hA : FreqEqs ω SA G.D) (hB : FreqEqs ω SB G.D) (hregA : SA.Regular) (hregB : SB.Regular)
    (hsym : ∀ x r s, SB.beta x r s = SB.beta x s r)
    (halpha : SA.alpha = SB.alpha) (hbeta : SA.beta = SB.beta) (hgamma : SA.gamma = SB.gamma) :
    ∫ x, ∑ r, (starRingEnd ℂ (SA.P x) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.P x) *
        (G.normal x r : ℂ) ∂G.sigma =
      ∫ x in G.D, (∑ r, (starRingEnd ℂ (SA.C x r) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.C x r) +
          starRingEnd ℂ (SA.P x) * SB.B x + starRingEnd ℂ (SA.B x) * SB.P x) := by
  have hsymA : ∀ x r s, SA.beta x r s = SA.beta x s r := by
    simpa only [hbeta] using hsym
  have hM : contrast SA SB = 0 := by
    funext x
    simp [contrast, halpha, hbeta]
  have hK : coupling SA SB = 0 := by
    funext x
    simp [coupling, hgamma]
  have h := grouped_correlation_identity ω G SA SB hA hB hregA hregB hsymA hsym
  simpa only [hM, hK, Pi.zero_apply, integral_zero, mul_zero, zero_add, flux, sources] using h

