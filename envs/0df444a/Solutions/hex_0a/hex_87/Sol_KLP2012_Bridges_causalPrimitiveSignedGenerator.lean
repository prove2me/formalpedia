-- Prove2me | solution 1 for KLP2012.Bridges.causalPrimitiveSignedGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:58:45.950473+00:00
-- url     : https://prove2.me/submissions/1b141d46-723a-4594-80f9-e614c2ae6f45

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_9b.hex_d9.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionPositiveGenerator
import Theorems.hex_d7.hex_b2.Thm_Noba2018_Periodic_Bridges_causalConvolutionFirstDerivative
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0<d) (V : ℝ → ℝ) (hV : IsScaleFunction L d V)
    (hVc : ContDiffOn ℝ 1 V (Ioi 0))
    (hVm : Measurable V)
    (ρ ρ' : ℝ → ℝ) (hρM : Measurable ρ)
    (hρ : ∀ t≥0,HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0))
    (k : ℝ) (hk : 0 ≤ k) (hρk : ∀ t≥0, 0≤ρ t+k)
    (s : ℝ) (hs : 0<s) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x,ρ u*Wbar V (x-u)
    L.GeneratorIntegrable C s ∧ discountedGenerator L d C s = ∫ u in Ioo (0:ℝ) s,ρ u := by
  let C (a : ℝ → ℝ) (x : ℝ) := ∫ u in Ioo (0:ℝ) x,a u*Wbar V (x-u)
  let a (t : ℝ) := ρ t+k
  let b (_ : ℝ) := k
  have hA : ∀ t≥0,HasDerivAt a (ρ' t) t := fun t ht => (hρ t ht).add_const k
  have hB : ∀ t≥0,HasDerivAt b 0 t := fun t _ => hasDerivAt_const t k
  have hKA := Bridges.causalScaleConvolutionPositiveGenerator L hL d hd V hV hVc
    a ρ' (hρM.add measurable_const) hρk hA hρ' s hs
  have hKB := Bridges.causalScaleConvolutionPositiveGenerator L hL d hd V hV hVc
    b (fun _=>0) measurable_const (fun _ _=>hk) hB continuousOn_const s hs
  obtain ⟨hMono,hVpos,hPrim,_⟩ := Bridges.scalePrimitiveCausal V hV.1 hV.2.1 hV.2.2.2.1
  obtain ⟨hPC,hPD,_⟩ := Bridges.scalePrimitiveDerivatives V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hP0 (t : ℝ) (ht : t≤0) : Wbar V t=0 := by
    rcases lt_or_eq_of_le ht with h|h
    · exact hPrim t h
    · subst t; simp [Wbar]
  have locInt (w w' : ℝ → ℝ) (hh : ∀ t ≥ 0,HasDerivAt w (w' t) t) (x : ℝ) :
      IntegrableOn w (Ioo (0:ℝ) x) := by
    have hh' : ContinuousOn w (Icc (0:ℝ) x) := fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
    exact (hh'.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hD (w w' : ℝ → ℝ) (hh : ∀ t≥0, HasDerivAt w (w' t) t)
      (x : ℝ) (hx : 0<x) :
      HasDerivAt (C w) (∫ u in Ioo (0:ℝ) x,w u*V (x-u)) x :=
    Bridges.causalConvolutionFirstDerivative (Wbar V) V w hPC hVm hP0 hV.1 hPD
      (x+1) x hx (by linarith) _ (Bridges.scalePrimitiveLipschitzOnIic V hMono hVpos (x+1))
      (locInt w w' hh (x+1))
  have hD2 (w w' : ℝ → ℝ) (hh : ∀ t≥0,HasDerivAt w (w' t) t)
      (hc : ContinuousOn w' (Ici 0)) : DifferentiableAt ℝ (deriv (C w)) s :=
    (Bridges.causalConvolutionSecondDerivative (C w) V w w' hV.2.2.1 hh hc (hD w w' hh) s hs).differentiableAt
  have hLinj := Bridges.discountedGeneratorLinearCombinationLocalJets L d s 1 (-1)
    (C a) (C b) hKA.1 hKB.1 (hD a ρ' hA s hs).differentiableAt
    (hD b (fun _=>0) hB s hs).differentiableAt
    (Or.inr ⟨by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact ⟨(hD a ρ' hA x hx).differentiableAt,(hD b (fun _=>0) hB x hx).differentiableAt⟩,
    hD2 a ρ' hA hρ',hD2 b (fun _=>0) hB continuousOn_const⟩)
  have hF (x : ℝ) : C ρ x = 1*C a x+(-1)*C b x := by
    have hI (w w' : ℝ → ℝ) (hh : ∀ t≥0,HasDerivAt w (w' t) t) :
        IntegrableOn (fun u=>w u*Wbar V (x-u)) (Ioo (0:ℝ) x) := by
      have hc : ContinuousOn (fun u=>w u*Wbar V (x-u)) (Icc (0:ℝ) x) := by
        apply ContinuousOn.mul
        · exact fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
        · exact (hPC.comp (continuous_const.sub continuous_id)).continuousOn
      exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    simp only [C,one_mul,neg_mul,one_mul,←sub_eq_add_neg]
    rw [←integral_sub (hI a ρ' hA) (hI b (fun _=>0) hB)]
    congr 1
    funext u
    dsimp [a,b]
    ring
  have hh : C ρ = fun z=>1*C a z+(-1)*C b z := funext hF
  change L.GeneratorIntegrable (C ρ) s ∧ discountedGenerator L d (C ρ) s = _
  rw [hh]
  refine ⟨hLinj.1, hLinj.2.trans ?_⟩
  rw [hKA.2,hKB.2,one_mul,neg_mul,one_mul,←sub_eq_add_neg,
    ←integral_sub (locInt a ρ' hA s) (locInt b (fun _=>0) hB s)]
  congr 1
  funext u
  dsimp [a,b]
  ring
