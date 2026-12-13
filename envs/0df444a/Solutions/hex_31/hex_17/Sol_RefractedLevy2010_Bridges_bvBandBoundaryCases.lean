-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandBoundaryCases
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:07:14.8375+00:00
-- url     : https://prove2.me/submissions/7c955112-2140-4b68-9de1-be18de73ee81
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_89.hex_34.Thm_RefractedLevy2010_Bridges_bvBandOccupationShifted
import Theorems.hex_f7.hex_53.Thm_RefractedLevy2010_Bridges_bvTwoSidedUpperExit
import Theorems.hex_3a.hex_01.Thm_RefractedLevy2010_Bridges_bvAboveShiftedExit
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_f8.hex_37.Thm_RefractedLevy2010_Bridges_belowThresholdBandGeometry
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (hba : 0 ≤ b ∧ b ≤ a) (hBoundary : b = 0 ∨ b = a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x) := by
  have hno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => (hδ.1.trans (hδ.2 hBV)).not_ge h.2
  have hKm (y : ℝ) (hy : y ∈ Icc 0 a) := Bridges.refractedKernelBandShape X hno q δ b y a
    hq hδ.1.le hba.1 hy.1 hy.2 W V hW hV
  have hMeas : Measurable (bandDensity W V δ b a x) := by
    unfold bandDensity
    exact ((((hKm a ⟨ha.le,le_rfl⟩).1).const_mul _).sub (hKm x ⟨hx,hxa⟩).1).ite measurableSet_Icc measurable_const
  rcases hBoundary with hb|hb
  · subst b
    have h1 := Bridges.bvTwoSidedUpperExit X hcomplete δ 0 q a x hδ hBV hq ha hx hxa le_rfl ha.le
      W V hW hV U hU
    have h2 := Bridges.bvAboveShiftedExit X δ 0 x hδ hBV U hU q hq V hV a ha hxa
    have hR : w W V δ 0 x 0/w W V δ 0 a 0 = V x/V a := by simpa only [sub_zero,h1] using h2
    have hE : bandDensity W V δ 0 a x = baseDensity V a x := by
      funext y
      by_cases hy : 0 ≤ y ∧ y ≤ a
      · simp only [bandDensity,if_pos hy,kernel,if_pos hy.1,hR,baseDensity]
        ring
      · simp [bandDensity,baseDensity,hy]
    obtain ⟨Y,_,_,_,hψ,hd⟩ := Bridges.subtractDeterministicDrift X δ
    have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun h => by
      rw [hd] at h
      exact (sub_pos.mpr (hδ.2 hBV)).not_ge h.2
    have hVY : IsScaleFunction Y q V := by
      refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
      intro θ hθ hh
      simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using hh)
    have hD := Bridges.classicalBandDensity Y hYno q hq V hVY a ha x ⟨hx,hxa⟩
    refine ⟨hMeas,hE.symm ▸ hD.2.1,?_⟩
    intro B hB
    simpa only [sub_zero,hE] using Bridges.bvBandOccupationShifted X δ 0 q a x hδ hBV hq
      ha hx hxa V hV B hB U hU
  · subst b
    let Y := baseProcess X x
    have hg := Bridges.belowThresholdBandGeometry X δ a x (a+1) hδ.1.le hx hxa ha
      (lt_add_of_pos_right _ zero_lt_one) U hU
    have hH (ω : Ω) : upper U a ω ≤ upper U (a+1) ω := by
      apply le_iInf₂
      intro t ht
      exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,(lt_add_of_pos_right _ zero_lt_one).trans ht.2⟩)
    have hW' : ∀ t ∈ Icc 0 a, ∀ y ∈ Icc 0 a, w W V δ a t y = W (t-y) :=
      fun t ht y hy => (hKm t ht).2.2.2 y hy ht.2
    have hD : bandDensity W V δ a a x =ᵐ[volume] baseDensity W a x := by
      have hNe : ∀ᵐ y ∂volume, y ≠ a := by
        apply ae_iff.mpr
        have hh : {y : ℝ | ¬ y ≠ a} = {a} := by ext y; simp
        rw [hh]
        exact measure_singleton _
      filter_upwards [hNe] with y hy'
      by_cases hy : 0 ≤ y ∧ y ≤ a
      · have hya : ¬ a ≤ y := (lt_of_le_of_ne hy.2 hy').not_ge
        simp only [bandDensity,if_pos hy,baseDensity,kernel,if_neg hya,
          hW' _ ⟨hx,hxa⟩ 0 ⟨le_rfl,ha.le⟩,
          hW' _ ⟨ha.le,le_rfl⟩ 0 ⟨le_rfl,ha.le⟩,hW' _ ⟨ha.le,le_rfl⟩ y hy,hW' _ ⟨hx,hxa⟩ y hy,sub_zero]
        ring
      · simp [bandDensity,baseDensity,hy]
    have hBase := Bridges.classicalBandDensity X hno q hq W hW a ha x ⟨hx,hxa⟩
    refine ⟨hMeas,?_ ,?_⟩
    · filter_upwards [hD,hBase.2.1] with y hd hbase
      rwa [hd]
    · intro B hB
      have hEq : occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B =
          occupation P Y q (fun ω => min (lower Y 0 ω) (upper Y a ω)) B := by
        unfold occupation
        apply lintegral_congr_ae
        filter_upwards [hg] with ω ⟨h1,h2,h3,h4,h5⟩
        rw [← min_assoc,min_eq_left ((min_le_left _ _).trans (hH ω)),min_comm (upper U a ω)] at h4
        apply lintegral_congr
        intro t
        by_cases ht : ENNReal.ofReal t < min (lower U 0 ω) (upper U a ω)
        · have ht' : ENNReal.ofReal t < min (lower Y 0 ω) (upper Y a ω) := h4 ▸ ht
          have he : U t.toNNReal ω = Y t.toNNReal ω := h5 t.toNNReal (ht.trans_le (min_le_right _ _)).le
          by_cases hm : U t.toNNReal ω ∈ B
          · have hm' : Y t.toNNReal ω ∈ B := he ▸ hm
            exact (if_pos ⟨hm,ht⟩).trans (if_pos ⟨hm',ht'⟩).symm
          · have hm' : Y t.toNNReal ω ∉ B := fun H => hm (he.symm ▸ H)
            exact (if_neg (fun H => hm H.1)).trans (if_neg (fun H => hm' H.1)).symm
        · have ht' : ¬ ENNReal.ofReal t < min (lower Y 0 ω) (upper Y a ω) := fun H => ht (h4.symm ▸ H)
          exact (if_neg (fun H => ht H.2)).trans (if_neg (fun H => ht' H.2)).symm
      rw [hEq,hBase.2.2 B hB]
      apply lintegral_congr_ae
      have hh : bandDensity W V δ a a x =ᵐ[volume.restrict B] baseDensity W a x :=
        ae_mono Measure.restrict_le_self hD
      exact hh.mono (fun _ H => congrArg ENNReal.ofReal H.symm)
