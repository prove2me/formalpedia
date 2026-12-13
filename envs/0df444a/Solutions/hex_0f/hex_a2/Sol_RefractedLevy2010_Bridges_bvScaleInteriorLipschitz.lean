-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvScaleInteriorLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:16.679934+00:00
-- url     : https://prove2.me/submissions/a44ec1a0-b828-4721-ae9d-c7b2a94aa913

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_4f.hex_16.Thm_RefractedLevy2010_Bridges_classicalScaleRatioMonotone
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_0d.hex_71.Thm_RefractedLevy2010_Bridges_antitoneIncrementsLipschitz

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (hBV : X.BoundedVariation) (hd : 0 < X.drift) (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K W (Icc a b) := by
  have h0 := RefractedLevy2010.Bridges.bvScaleOriginExact X q hq hBV hd W hW
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < W x := by
    have H := hW.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    rw [h0] at H
    exact (inv_pos.mpr hd).trans_le H
  let g (x : ℝ) := Real.log (W x)
  have hmon : MonotoneOn g (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (hpos x hx) (hW.2.2.2.1 hx hy hxy)
  have hdec (x y h : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 ≤ h) :
      g (y+h)-g y ≤ g (x+h)-g x := by
    by_cases h0 : h = 0
    · simp [h0]
    have h' := lt_of_le_of_ne hh (Ne.symm h0)
    have hy := hx.trans hxy
    have H := RefractedLevy2010.Bridges.classicalScaleRatioMonotone X
      (fun h => hd.not_ge h.2) q hq W hW h h'
      (mem_Ici.mpr hx) (mem_Ici.mpr hy) hxy
    change W x / W (x+h) ≤ W y / W (y+h) at H
    have Hlog := Real.log_le_log (div_pos (hpos x hx) (hpos _ (add_nonneg hx hh))) H
    rw [Real.log_div (hpos x hx).ne' (hpos _ (add_nonneg hx hh)).ne',
      Real.log_div (hpos y hy).ne' (hpos _ (add_nonneg hy hh)).ne'] at Hlog
    dsimp [g]
    linarith
  let c := 2*(g b-g 0)/a
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (hmon (mem_Ici.mpr le_rfl) (mem_Ici.mpr (ha.le.trans hab)) (ha.le.trans hab)))) ha.le
  have hM : 0 ≤ W b := (hpos b (ha.le.trans hab)).le
  refine ⟨⟨W b*c,mul_nonneg hM hc⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  suffices H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist (W x) (W y) ≤ W b*c*dist x y by
    intro x hx y hy
    rcases le_total x y with h|h
    · exact H x hx y hy h
    · rw [dist_comm (W x),dist_comm x]
      exact H y hy x hx h
  intro x hx y hy hxy
  have hx0 := ha.le.trans hx.1
  have hy0 := ha.le.trans hy.1
  have hWxy := hW.2.2.2.1 (mem_Ici.mpr hx0) (mem_Ici.mpr hy0) hxy
  have hGxy := hmon (mem_Ici.mpr hx0) (mem_Ici.mpr hy0) hxy
  have hWyb := hW.2.2.2.1 (mem_Ici.mpr hy0) (mem_Ici.mpr (ha.le.trans hab)) hy.2
  have hD : g y-g x ≤ c * (y-x) := by
    have H := RefractedLevy2010.Bridges.antitoneIncrementsLipschitz g hmon hdec a b ha hab y hy x hx
    simpa only [abs_of_nonneg (sub_nonneg.mpr hGxy),abs_of_nonneg (sub_nonneg.mpr hxy),c] using H
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hpos x hx0) (hpos y hy0))
  rw [Real.log_div (hpos x hx0).ne' (hpos y hy0).ne'] at hlog
  have hB : W y-W x ≤ W y*(g y-g x) := by
    have H := mul_le_mul_of_nonneg_right hlog (hpos y hy0).le
    have hR : (W x / W y-1)*W y = W x-W y := by
      rw [sub_mul,div_mul_cancel₀ _ (hpos y hy0).ne',one_mul]
    rw [hR] at H
    dsimp [g]
    linarith [show (Real.log (W x)-Real.log (W y))*W y = -(W y*(Real.log (W y)-Real.log (W x))) by ring]
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hWxy),abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,neg_sub]
  calc
    W y-W x ≤ W y*(g y-g x) := hB
    _ ≤ W b*(g y-g x) := mul_le_mul_of_nonneg_right hWyb (sub_nonneg.mpr hGxy)
    _ ≤ W b*(c*(y-x)) := mul_le_mul_of_nonneg_left hD hM
    _ = _ := by ring
