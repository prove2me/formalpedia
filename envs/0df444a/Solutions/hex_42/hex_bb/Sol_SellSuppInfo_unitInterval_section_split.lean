-- Prove2me | solution 1 for SellSuppInfo.unitInterval_section_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:05:01.622733+00:00
-- url     : https://prove2.me/submissions/f8cfd1ab-50e7-4db3-b342-b3cd4d2ccce9

import Mathlib
open MeasureTheory Set
open scoped unitInterval
theorem solution (s : Set unitInterval) (hs : MeasurableSet s) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ volume.real s) :
    ∃ t ⊆ s, MeasurableSet t ∧ volume.real t = r := by
  let F := fun x : unitInterval => volume.real (s ∩ Iic x)
  have mono : Monotone F := fun _ _ h => measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr h))
  have diff {x y : unitInterval} (h : x ≤ y) : F y - F x ≤ (y : ℝ) - x := by
    have hsub : s ∩ Iic x ⊆ s ∩ Iic y := inter_subset_inter_right _ (Iic_subset_Iic.mpr h)
    have heq : (s ∩ Iic y) \ (s ∩ Iic x) ⊆ Ioc x y := by
      intro z hz
      exact ⟨lt_of_not_ge fun hz' => hz.2 ⟨hz.1.1,hz'⟩,hz.1.2⟩
    calc
      F y - F x = volume.real ((s ∩ Iic y) \ (s ∩ Iic x)) :=
        (measureReal_sdiff hsub (hs.inter measurableSet_Iic)).symm
      _ ≤ volume.real (Ioc x y) := measureReal_mono heq
      _ = _ := by simp [Measure.real,unitInterval.volume_Ioc,h]
  have lip : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases le_total x y with h|h
    · simpa [Real.dist_eq,Subtype.dist_eq,abs_of_nonpos (sub_nonpos.mpr (mono h)),
        abs_of_nonpos (sub_nonpos.mpr (show (x : ℝ) ≤ y from h))] using diff h
    · simpa [Real.dist_eq,Subtype.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono h)),
        abs_of_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ x from h))] using diff h
  have h0 : F 0 = 0 := by
    have hz : Iic (0 : unitInterval) = {0} := Iic_bot
    exact le_antisymm ((measureReal_mono (inter_subset_right (s := s) (t := Iic 0))).trans (by simp [hz,Measure.real])) measureReal_nonneg
  have h1 : F 1 = volume.real s := by simp [F,show Iic (1 : unitInterval) = univ from Iic_top]
  obtain ⟨x,hx⟩ := intermediate_value_univ (a := (0 : unitInterval)) (b := 1) lip.continuous
    (show r ∈ Icc (F 0) (F 1) by simpa [h0,h1] using And.intro hr hr')
  exact ⟨_,inter_subset_left,hs.inter measurableSet_Iic,hx⟩
