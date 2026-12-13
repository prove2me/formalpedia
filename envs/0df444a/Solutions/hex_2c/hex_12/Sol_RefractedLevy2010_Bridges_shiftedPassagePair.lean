-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedPassagePair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.460366+00:00
-- url     : https://prove2.me/submissions/7bcbc1b9-9d35-4b00-990e-df199fe1524a

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
import Theorems.hex_18.hex_7d.Thm_RefractedLevy2010_Bridges_shiftedEntranceClock

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b : ℝ) (τ : ℝ≥0)
    (hu : (τ : ℝ≥0∞) ≤ upper U a ω) (hl : (τ : ℝ≥0∞) ≤ lower U b ω) :
    upper U a ω = (τ : ℝ≥0∞) + upper (fun s => U (τ+s)) a ω ∧
      lower U b ω = (τ : ℝ≥0∞) + lower (fun s => U (τ+s)) b ω := by
  have hr : ContinuousWithinAt (fun s : ℝ≥0 => U (τ+s) ω) (Ici 0) 0 := by
    have hi := (hR (τ+0)).comp (f := fun s : ℝ≥0 => τ+s)
      (continuous_const.add continuous_id).continuousWithinAt
      (fun _ hs => add_le_add_right (mem_Ici.mp hs) τ)
    simpa only [Function.comp_def] using hi
  have hmain (A : Set ℝ) (hA : IsOpen A)
      (ht : (τ : ℝ≥0∞) ≤ ⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ U t ω ∈ A), (t : ℝ≥0∞)) :
      (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ U t ω ∈ A), (t : ℝ≥0∞)) =
      (τ : ℝ≥0∞) + ⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ U (τ+t) ω ∈ A), (t : ℝ≥0∞) := by
    have h1 := Bridges.inclusiveEntranceClock (fun t => U t ω) A hA (hR 0)
    have h2 := Bridges.inclusiveEntranceClock (fun t => U (τ+t) ω) A hA hr
    rw [h1] at ht
    rw [h1,h2]
    apply Bridges.shiftedEntranceClock (fun t => U t ω) A τ
    intro s hs hm
    have H := ht.trans ((iInf_le _ s).trans (iInf_le _ hm))
    exact hs.not_ge (ENNReal.coe_le_coe.mp H)
  exact ⟨hmain (Ioi a) isOpen_Ioi hu,hmain (Iio b) isOpen_Iio hl⟩
