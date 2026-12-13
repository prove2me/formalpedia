-- Prove2me | solution 1 for KLP2012.Bridges.refractionValueFromKilledOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:35:15.363791+00:00
-- url     : https://prove2.me/submissions/76513552-75b0-41a1-be2a-32185e0acac1

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_23.hex_c2.Thm_RefractedLevy2010_dividends
import Theorems.hex_a7.hex_e1.Thm_KLP2012_Bridges_refractionRateOccupationBridge
import Theorems.hex_c5.hex_0f.Thm_KLP2012_Bridges_completeRefractionDriver
import Theorems.hex_ae.hex_4e.Thm_KLP2012_Bridges_regularizeRefractionSolution
import Theorems.hex_73.hex_1a.Thm_KLP2012_Bridges_refractionOccupationTransport
import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (b : ℝ) (hb : 0 ≤ b) (hpos : 0 < hFunction Wtilde W q δ φ b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U) :
  ∀ x ≥ (0 : ℝ), strategyValue X q x δ (refractionRate b δ (U x)) = refractionValue Wtilde W q δ φ b x := by
  classical
  intro x hx
  have hu := (hU x hx).1
  obtain ⟨Ω',m',Q,f,G,Y,hf,hG,hN,hFG,hPath,hΨ,hσ,hν,hd⟩ :=
    KLP2012.Bridges.completeRefractionDriver X
  letI : G.IsRightContinuous := hG
  have hYBV : Y.BoundedVariation ↔ X.BoundedVariation := by
    simp only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν]
  have hYδ : RefractedLevy2010.Standing Y δ := ⟨hδ.1,fun h=>by rw [hd];exact hδ.2 (hYBV.mp h)⟩
  have hWY : IsScaleFunction Y q W := by
    refine ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,?_⟩
    rw [hΨ]
    exact hW.2.2.2.2
  have hVY : RefractedLevy2010.IsScale (fun θ=>Y.ψ θ-δ*θ) q Wtilde := by rw [hΨ];exact hWtilde
  have hrY : RefractedLevy2010.IsRoot (fun θ=>Y.ψ θ-δ*θ) q φ := by rw [hΨ];exact hφ
  let U' (t : ℝ≥0) (ω : Ω') := U x t (f ω)
  have hU' : RefractionSolution Y δ b x U' := by
    refine ⟨?_,?_,(fun ω t=>hu.2.2.1 (f ω) t),?_⟩
    · intro t
      change Measurable[G t] (U x t ∘ f)
      exact ((hu.1 t).comp (measurable_iff_comap_le.mpr le_rfl)).mono (hFG t) le_rfl
    · exact hu.2.1.comp (measurable_fst.prodMk (hf.measurable.comp measurable_snd))
    · filter_upwards [hf.quasiMeasurePreserving.ae hu.2.2.2] with ω hω
      intro t
      change U x t (f ω)=x+Y.X t ω-δ*(∫ s in (0:ℝ)..(t:ℝ),
        if b<U x s.toNNReal (f ω) then (1:ℝ) else 0)
      rw [hPath]
      exact hω t
  obtain ⟨Z,hZ,hZe⟩ := KLP2012.Bridges.regularizeRefractionSolution Y hN δ b x U' hU'
  have hAe : ∀ᵐ ω ∂Q,∀ t : ℝ≥0,Z t ω=U x t (f ω) := hZe
  have hTransport := KLP2012.Bridges.refractionOccupationTransport f hf (U x) hu.1 hu.2.1 hu.2.2.1 Z hAe q b
  obtain ⟨hD,hP⟩ := RefractedLevy2010.dividends Y hN δ hYδ b x Z hZ q hq W Wtilde hWY hVY φ hrY hx hb
  obtain ⟨hPay,hNon⟩ := KLP2012.Bridges.refractionRateOccupationBridge X q δ b x hq hδ.1.le (U x) hu
  have hE : RefractedLevy2010.dividendFormula W Wtilde q δ b φ x =
      refractionValue Wtilde W q δ φ b x := by
    unfold RefractedLevy2010.dividendFormula refractionValue
    have hI : δ/q*(1 - RefractedLevy2010.Z Wtilde q (x-b)) =
        -δ*(∫ y in (0:ℝ)..(x-b),Wtilde y) := by
      unfold RefractedLevy2010.Z
      field_simp [hq.ne']
      ring
    simp only [hI,RefractedLevy2010.w,sub_zero,add_comm]
    rfl
  rw [← hTransport,hD] at hPay
  rw [← hE]
  exact (ENNReal.ofReal_eq_ofReal_iff hNon hP).mp hPay
