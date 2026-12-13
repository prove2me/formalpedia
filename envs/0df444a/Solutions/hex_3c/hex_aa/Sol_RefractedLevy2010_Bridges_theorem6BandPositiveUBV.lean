-- Prove2me | solution 1 for RefractedLevy2010.Bridges.theorem6BandPositiveUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:59:21.704378+00:00
-- url     : https://prove2.me/submissions/141d245d-3b68-4f7b-b3b4-473471105793

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_32.hex_2d.Thm_RefractedLevy2010_theorem1
import Theorems.hex_6c.hex_d5.Thm_RefractedLevy2010_lemma12
import Theorems.hex_70.hex_16.Thm_RefractedLevy2010_lemma21
import Theorems.hex_82.hex_67.Thm_RefractedLevy2010_prop15
import Theorems.hex_4e.hex_4a.Thm_RefractedLevy2010_Bridges_commonLawStrongApproximation
import Theorems.hex_ce.hex_a7.Thm_RefractedLevy2010_Bridges_theorem6BandFromStrongApproximation
import Theorems.hex_20.hex_f5.Thm_RefractedLevy2010_Bridges_refractedLawFromCommonDriver
import Theorems.hex_6c.hex_c8.Thm_RefractedLevy2010_Bridges_bandLawsFromPathLaw

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b < a) (hUBV : ¬ X.BoundedVariation) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x) := by
  obtain ⟨Ω',m',Q,𝒢,𝒢n,Y,Yn,hG,hGn,hC,hCn,hYUBV,hψ,hLaw,hApprox⟩ :=
    Bridges.commonLawStrongApproximation X δ hδ.1 hUBV
  letI := m'
  letI := hG
  letI := hGn
  have hYδ : Standing Y δ := ⟨hδ.1,fun H => (hYUBV H).elim⟩
  obtain ⟨Z,hZ,_⟩ := RefractedLevy2010.theorem1 Y hC δ hYδ b x
  choose Zn hZn hUnique using fun n => RefractedLevy2010.theorem1 (Yn n) (hCn n) δ (hApprox.1 n).2 b x
  obtain ⟨Z',hReg,hLim⟩ := RefractedLevy2010.lemma12 Y hC δ hYδ 𝒢n Yn hApprox b x Zn hZn
  have hA := RefractedLevy2010.lemma21 Y hC δ hYδ hYUBV 𝒢n Yn hApprox b x Zn hZn Z' hReg hLim
  have hSame := (RefractedLevy2010.prop15 Y hC δ hYδ 𝒢n Yn hApprox b x Zn hZn Z' hReg hLim (hA b)).2 Z hZ
  have hUL : UniformOnCompacts Q Zn Z := by
    intro T
    filter_upwards [hLim T,hSame] with ω hw hs
    intro ε hε
    obtain ⟨N,hN⟩ := hw ε hε
    exact ⟨N,fun n hn t ht => hs t ▸ hN n hn t ht⟩
  have hWY : IsScaleFunction Y q W := by
    refine ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,?_⟩
    intro t ht hq'
    simpa only [hψ] using hW.2.2.2.2 t ht (by simpa only [hψ] using hq')
  have hVY : IsScale (fun θ => Y.ψ θ-δ*θ) q V := by simpa only [hψ] using hV
  have hDen := Bridges.theorem6BandFromStrongApproximation Y hC δ b a x q hYδ hq hYUBV
    ha hb hba.le hx hxa 𝒢n hCn Yn hApprox Z hZ Zn hZn hUL W V hWY hVY
  have hUlaw := Bridges.refractedLawFromCommonDriver X Y δ b x hδ.1.le U Z hU hZ hLaw
  have hWlaw := (Bridges.bandLawsFromPathLaw P Q U Z hU.2.1.2.1 hZ.2.1.2.1 hUlaw
    q a 0 hq.le).2 hq
  exact ⟨hDen.1,hDen.2.1,fun B hB => (hWlaw B hB).trans (hDen.2.2 B hB)⟩
