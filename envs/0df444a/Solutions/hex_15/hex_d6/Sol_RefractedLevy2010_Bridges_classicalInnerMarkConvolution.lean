-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalInnerMarkConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.346684+00:00
-- url     : https://prove2.me/submissions/0c6e5d64-cc4e-41bd-abe7-c22f1562d258

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_65.hex_d2.Thm_RefractedLevy2010_appendix23

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 < t) :
    let U := baseProcess X 0
    let L := lower U 0
    let H := upper U t
    (∫ ω, if L ω < H ω then Real.exp (-q*(L ω).toReal)*W (m+U (L ω).toNNReal ω) else 0 ∂P) =
      (W 0/W t) * (∫ s in Ioc (0 : ℝ) t, (∫ y in Iio (-s), W (s+y+m) ∂X.ν)*W (t-s)) := by
  let U := baseProcess X 0
  let L := lower U 0
  let H := upper U t
  let f (y : ℝ) : ℝ := if y ≤ 0 then W (m+y) else 0
  have hWs (s : ℝ) : 0 ≤ W s := by
    by_cases h : 0 ≤ s
    · exact hW.2.1 s h
    · rw [hW.1 s (lt_of_not_ge h)]
  have hWm : Measurable W := by
    have hM := hW.2.2.1.measurable_piecewise continuousOn_const measurableSet_Ici
      (f := W) (g := fun _ : ℝ => (0 : ℝ))
    have hEq : (Ici (0 : ℝ)).piecewise W (fun _ => 0) = W := by
      funext x
      by_cases hx : 0 ≤ x
      · simp [hx]
      · simp [hx,hW.1 x (lt_of_not_ge hx)]
    rwa [hEq] at hM
  have hfm : Measurable f := (hWm.comp (measurable_const.add measurable_id)).ite
    measurableSet_Iic measurable_const
  have hfn (y : ℝ) : 0 ≤ f y := by dsimp [f]; split <;> first | exact hWs _ | exact le_rfl
  have hfB (y : ℝ) : f y ≤ W m := by
    by_cases hy : y ≤ 0
    · rw [show f y = W (m+y) from if_pos hy]
      by_cases h : 0 ≤ m+y
      · exact hW.2.2.2.1 (mem_Ici.mpr h) (mem_Ici.mpr hm) (by linarith)
      · rw [hW.1 _ (lt_of_not_ge h)]
        exact hWs m
    · rw [show f y = 0 from if_neg hy]
      exact hWs m
  have hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => hd.not_ge h.2
  have hApp := (appendix23 X hcomplete hX q hq W hW t ht).2.2
    0 ⟨le_rfl,ht.le⟩ f (fun _ => 1) hfm measurable_const
    (fun y => ⟨hfn y,zero_le_one⟩) ⟨max (W m) 1,fun y => ⟨
      (hfB y).trans (le_max_left _ _),le_max_right _ _⟩⟩ (Or.inl hBV)
  dsimp only at hApp
  simp only [mul_one] at hApp
  change (∫ ω, if L ω < H ω then Real.exp (-q*(L ω).toReal)*f (U (L ω).toNNReal ω) else 0 ∂P) =
    _ at hApp
  have hL (ω : Ω) (h : L ω < H ω) : U (L ω).toNNReal ω ≤ 0 := by
    exact (Bridges.finiteRuinAtBoundary U ω
      (fun s => continuousWithinAt_const.add (X.rightCont ω s)) (by simp [U,baseProcess,X.X_zero])
      (L ω).toNNReal (ENNReal.coe_toNNReal (h.trans_le le_top).ne).symm).1
  have hEq : (fun ω => if L ω < H ω then Real.exp (-q*(L ω).toReal)*f (U (L ω).toNNReal ω) else 0) =
      (fun ω => if L ω < H ω then Real.exp (-q*(L ω).toReal)*W (m+U (L ω).toNNReal ω) else 0) := by
    funext ω
    by_cases h : L ω < H ω <;> simp [h,f,hL ω]
  rw [hEq] at hApp
  change _ = _ 
  rw [hApp,setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)).symm,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change (∫ y in Iio (-s), f (s+y) ∂X.ν) * baseDensity W t 0 s =
    W 0/W t * ((∫ y in Iio (-s), W (s+y+m) ∂X.ν)*W (t-s))
  have hJ : (∫ y in Iio (-s), f (s+y) ∂X.ν) =
      ∫ y in Iio (-s), W (s+y+m) ∂X.ν := by
    apply setIntegral_congr_fun measurableSet_Iio
    intro y hy
    have hh : s+y ≤ 0 := by linarith [mem_Iio.mp hy]
    simp only [f,if_pos hh]
    rw [add_comm m (s+y)]
  rw [hJ]
  simp only [baseDensity,if_pos (show 0 ≤ s ∧ s ≤ t from ⟨hs.1.le,hs.2⟩),zero_sub,hW.1 (-s) (neg_neg_of_pos hs.1),sub_zero]
  ring
