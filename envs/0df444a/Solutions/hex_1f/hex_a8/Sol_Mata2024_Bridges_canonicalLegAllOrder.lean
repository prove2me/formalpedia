-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegAllOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:59.488071+00:00
-- url     : https://prove2.me/submissions/82511748-7d6d-45e6-83e0-427eeb5acefb

import Theorems.hex_c5.hex_c6.Thm_Mata2024_Bridges_constantBandCashClipExact
import Theorems.hex_7d.hex_85.Thm_Mata2024_Bridges_constantBandInsideAllOrder
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (b x y : ℝ) (hb : 0 ≤ b) (hxy : x ≤ y) :
    let G (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y s.toNNReal
    let l (z : ℝ) (t : ℝ≥0) := if 0 < b then Lst (G z) b (t : ℝ)
      else (variationOnFromTo Y univ 0 t+Y t)/2+max z 0
    let r (z : ℝ) (t : ℝ≥0) := if 0 < b then Rst (G z) b (t : ℝ)
      else (variationOnFromTo Y univ 0 t-Y t)/2+max (-z) 0
    ∀ t : ℝ≥0, l x t ≤ l y t ∧ r y t ≤ r x t ∧
      x+Y t-l x t+r x t ≤ y+Y t-l y t+r y t := by
  dsimp only
  intro t
  by_cases h : 0 < b
  · simp only [if_pos h]
    let a (z : ℝ) := max 0 (min b z)
    let G (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y s.toNNReal
    have H (z : ℝ) := Mata2024.Bridges.constantBandCashClipExact Y hy0 hy b z h t
    change Lst (G x) b (t:ℝ) ≤ Lst (G y) b (t:ℝ) ∧ Rst (G y) b (t:ℝ) ≤ Rst (G x) b (t:ℝ) ∧ _ 
    rw [(H x).1,(H x).2,(H y).1,(H y).2]
    have ho := Mata2024.Bridges.constantBandInsideAllOrder Y hy0 hy b (a x) (a y) h
      (le_max_left _ _) (max_le_max_left 0 (min_le_min_left b hxy))
      (max_le hb (min_le_left _ _)) t
    have h₁ : max 0 (x-b) ≤ max 0 (y-b) := max_le_max_left _ (sub_le_sub_right hxy _)
    have h₂ : max 0 (-y) ≤ max 0 (-x) := max_le_max_left _ (neg_le_neg hxy)
    have hEq (z : ℝ) : z = a z + max 0 (z-b) - max 0 (-z) := by
      dsimp [a]
      rcases le_or_gt z 0 with hz | hz
      · rw [min_eq_right (hz.trans hb),max_eq_left hz,max_eq_left (sub_nonpos.mpr (hz.trans hb)),
          max_eq_right (neg_nonneg.mpr hz)]
        ring
      · rcases le_or_gt z b with hz' | hz'
        · rw [min_eq_right hz',max_eq_right hz.le,max_eq_left (sub_nonpos.mpr hz'),
            max_eq_left (neg_nonpos.mpr hz.le)]
          ring
        · rw [min_eq_left hz'.le,max_eq_right hb,max_eq_right (sub_nonneg.mpr hz'.le),
            max_eq_left (neg_nonpos.mpr hz.le)]
          ring
    exact ⟨add_le_add ho.1 h₁,add_le_add ho.2.1 h₂,by linarith [ho.2.2,hEq x,hEq y]⟩
  · simp only [if_neg h]
    refine ⟨add_le_add le_rfl (max_le_max_right 0 hxy),add_le_add le_rfl (max_le_max_right 0 (neg_le_neg hxy)),?_⟩
    have hEq (z : ℝ) : z-max z 0+max (-z) 0 = 0 := by
      rcases le_or_gt z 0 with hz | hz
      · rw [max_eq_right hz,max_eq_left (neg_nonneg.mpr hz)]
        ring
      · rw [max_eq_left hz.le,max_eq_right (neg_nonpos.mpr hz.le)]
        ring
    linarith [hEq x,hEq y]
