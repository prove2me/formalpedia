-- Prove2me | solution 1 for Mata2024.Bridges.jointCadlagVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:37.386944+00:00
-- url     : https://prove2.me/submissions/2c09a508-b7c4-44b3-9d3d-268df0c41f47

import Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
import Theorems.hex_08.hex_fa.Thm_Mata2024_Bridges_dyadicPathVariationFormula
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hC : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (fun p : ℝ≥0×Ω => eVariationOn (fun s => X s p.2) (Icc 0 p.1)) := by
  let T := ℝ≥0×Ω
  let F (k i : ℕ) (p : T) := X (min p.1 ((i : ℝ≥0)/(2 : ℝ≥0)^k)) p.2
  let C (k : ℕ) (p : T) := Nat.ceil ((p.1 : ℝ)*(2 : ℝ)^k)
  let V (k : ℕ) (p : T) := ∑ i ∈ Finset.range (C k p), edist (F k i p) (F k (i+1) p)
  have hJ := Mata2024.Bridges.rightContinuousJointEvaluation X hX hC
  have hmF (k i : ℕ) : Measurable (F k i) :=
    hJ.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  have hmC (k : ℕ) : Measurable (C k) :=
    Nat.measurable_ceil.comp ((measurable_coe_nnreal_real.comp measurable_fst).mul_const _)
  have hmV (k : ℕ) : Measurable (V k) := by
    let B (z : ℕ×T) := ∑ i ∈ Finset.range z.1, edist (F k i z.2) (F k (i+1) z.2)
    have hB : Measurable B := by
      apply measurable_from_prod_countable_right
      intro n
      change Measurable (fun p : T => ∑ i ∈ Finset.range n, edist (F k i p) (F k (i+1) p))
      exact Finset.measurable_sum _ fun i _ => (hmF k i).edist (hmF k (i+1))
    change Measurable (B ∘ (fun p : T => (C k p,p)))
    exact hB.comp ((hmC k).prodMk measurable_id)
  have he (p : T) : (⨆ k, V k p) = eVariationOn (fun s => X s p.2) (Icc 0 p.1) :=
    Mata2024.Bridges.dyadicPathVariationFormula p.1 (fun s => X s p.2) (hC p.2)
  simpa only [he] using Measurable.iSup hmV
