-- Prove2me | solution 1 for Kyprianou.Ch09.sourceAffineMinusProcessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:47:47.491707+00:00
-- url     : https://prove2.me/submissions/0a657a1a-1595-4905-a5c6-12c60f9f96d6

import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- The exact affine transformation used to recover the drift-removed subordinator. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : LevyFoundations.IsLevyProcess X P) (d : ℝ) :
    LevyFoundations.IsLevyProcess (fun t w => d * (t : ℝ) - X t w) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t w => d * (t : ℝ) - X t w
  have hdiff (s t : ℝ≥0) :
        (fun w => Y t w - Y s w) =
        (fun w => d * ((t : ℝ) - (s : ℝ)) - (X t w - X s w)) := by
    funext w
    dsimp [Y]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w
    have h : X 0 w = 0 := congrFun hX.start_zero w
    simp [Y, h]
  · intro n t ht
    have he := hX.indep_increments n t ht
    let G : Fin n → ℝ → ℝ := fun i z => d * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) - z
    have hm (i : Fin n) : Measurable (G i) := measurable_const.sub measurable_id
    have hc := he.comp G hm
    convert hc using 1
    funext i w
    exact congrFun (hdiff (t i.castSucc) (t i.succ)) w
  · intro s h
    have hs := hX.stationary_increments s h
    have hc := hs.comp (show Measurable (fun z : ℝ => d * (h : ℝ) - z)
      from measurable_const.sub measurable_id)
    have h1 :
        LevyFoundations.increment Y s (s + h) =
        (fun z : ℝ => d * (h : ℝ) - z) ∘ LevyFoundations.increment X s (s + h) := by
      change (fun w => Y (s + h) w - Y s w) = _
      rw [hdiff]
      simp [LevyFoundations.increment, Function.comp_def, NNReal.coe_add]
    have h0 :
        LevyFoundations.increment Y 0 h =
        (fun z : ℝ => d * (h : ℝ) - z) ∘ LevyFoundations.increment X 0 h := by
      change (fun w => Y h w - Y 0 w) = _
      rw [hdiff]
      simp [LevyFoundations.increment, Function.comp_def]
    rwa [h1, h0]
  · filter_upwards [hX.cadlag_ae] with w hw
    intro t
    obtain ⟨hR, l, hL⟩ := hw t
    have hC : Continuous (fun s : ℝ≥0 => d * (s : ℝ)) :=
      continuous_const.mul NNReal.continuous_coe
    exact ⟨hC.continuousWithinAt.sub hR, d * (t : ℝ) - l,
      (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hL⟩
