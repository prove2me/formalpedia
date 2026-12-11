-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegCashLeftPrefixAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:45.109585+00:00
-- url     : https://prove2.me/submissions/2f8af568-c02f-47db-af76-c35561a1b590

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_84.hex_d2.Thm_Mata2024_Bridges_canonicalLegCashPrefix
import Theorems.hex_e0.hex_d3.Thm_Mata2024_Bridges_legCashLeftLimitAgreement
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (b x : ℝ) (hb : 0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ)
    (d : ℝ≥0) (hd : 0 < d) (h : ∀ s < d,Y s = Z s) :
    let C₁ (W : ℝ≥0 → ℝ) (t : ℝ≥0) :=
      if 0 < b then Lst (fun s => if s < 0 then 0 else x+W s.toNNReal) b (t : ℝ)
      else (variationOnFromTo W univ 0 t+W t)/2+max x 0
    let C₂ (W : ℝ≥0 → ℝ) (t : ℝ≥0) :=
      if 0 < b then Rst (fun s => if s < 0 then 0 else x+W s.toNNReal) b (t : ℝ)
      else (variationOnFromTo W univ 0 t-W t)/2+max (-x) 0
    let q (j : ℕ) := (((d : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal)
    (limUnder atTop (fun j => C₁ Z (q j)) = leftLim (fun s : ℝ => C₁ Y s.toNNReal) (d : ℝ)) ∧
    (limUnder atTop (fun j => C₂ Z (q j)) = leftLim (fun s : ℝ => C₂ Y s.toNNReal) (d : ℝ)) := by
  dsimp only
  let C₁ (W : ℝ≥0 → ℝ) (t : ℝ≥0) :=
    if 0 < b then Lst (fun s => if s < 0 then 0 else x+W s.toNNReal) b (t : ℝ)
    else (variationOnFromTo W univ 0 t+W t)/2+max x 0
  let C₂ (W : ℝ≥0 → ℝ) (t : ℝ≥0) :=
    if 0 < b then Rst (fun s => if s < 0 then 0 else x+W s.toNNReal) b (t : ℝ)
    else (variationOnFromTo W univ 0 t-W t)/2+max (-x) 0
  obtain ⟨A,B,_,_,hAB,_⟩ := Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy b x hb
  have hc (s : ℝ≥0) (hs : s < d) : C₁ Y s = C₁ Z s ∧ C₂ Y s = C₂ Z s :=
    Mata2024.Bridges.canonicalLegCashPrefix Y Z x b s (fun u hu => h u (hu.trans_lt hs))
  have hC₁ (s : ℝ) (hs : 0 ≤ s) : C₁ Y s.toNNReal = A s := by
    have H := (hAB s.toNNReal).1.symm
    rw [Real.coe_toNNReal _ hs] at H
    exact H
  have hC₂ (s : ℝ) (hs : 0 ≤ s) : C₂ Y s.toNNReal = B s := by
    have H := (hAB s.toNNReal).2.symm
    rw [Real.coe_toNNReal _ hs] at H
    exact H
  refine ⟨Mata2024.Bridges.legCashLeftLimitAgreement A (fun s => C₁ Y s.toNNReal) (C₁ Z) d hd hC₁ ?_,
    Mata2024.Bridges.legCashLeftLimitAgreement B (fun s => C₂ Y s.toNNReal) (C₂ Z) d hd hC₂ ?_⟩
  · intro s hs
    exact (hc s hs).1.symm.trans (hAB s).1.symm
  · intro s hs
    exact (hc s hs).2.symm.trans (hAB s).2.symm
