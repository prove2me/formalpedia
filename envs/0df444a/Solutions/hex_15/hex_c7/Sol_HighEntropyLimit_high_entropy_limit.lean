-- Prove2me | solution 1 for HighEntropyLimit.high_entropy_limit
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:24.85133+00:00
-- url     : https://prove2.me/submissions/8548526e-7ac5-4e5d-a32e-9dcfe3befa25

import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_12.hex_66.Def_HighEntropyLimit_Setup

open HighEntropyLimit Filter Topology

/-- Entropy covers the entire nonnegative ray. The Gaussian class is the
    singleton zero and the distance is the discrete metric. -/
private noncomputable def discreteSetup : Setup where
  DensityOp := ℝ
  entropy := fun x => |x|
  Gamma := fun _ => 0
  IsGaussianMixture := fun x => x = 0
  D := fun x y => if x = y then 0 else 1
  entropy_nonneg := abs_nonneg
  entropy_surjective := fun i hi => ⟨i, abs_of_nonneg hi⟩
  gaussian_exists := ⟨0, rfl⟩
  D_nonneg := by intro x y; split <;> norm_num
  D_bounded := by exact ⟨1, by intro x y; split <;> norm_num⟩

private theorem best (x : ℝ) :
    BD discreteSetup x = if x = 0 then 0 else 1 := by
  change sInf {d : ℝ | ∃ y : ℝ, y = 0 ∧ d = (if x = y then (0 : ℝ) else 1)} = _
  simp

private theorem worst (i : ℝ) (hi : 0 ≤ i) :
    WD discreteSetup i = if i = 0 then 0 else 1 := by
  have hf : {b : ℝ | ∃ x : ℝ, |x| = i ∧ b = BD discreteSetup x} =
      {if i = 0 then (0 : ℝ) else 1} := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [best, ← hx]
      simp
    · intro hb
      refine ⟨i, abs_of_nonneg hi, ?_⟩
      rw [best]
      exact hb
  change sSup {b : ℝ | ∃ x : ℝ, |x| = i ∧ b = BD discreteSetup x} = _
  rw [hf, csSup_singleton]

theorem solution : ¬ (∀ S : Setup, Tendsto (WD S) atTop (𝓝 0)) := by
  intro h
  have h1 : Tendsto (WD discreteSetup) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with i hi
    rw [worst i hi.le, if_neg hi.ne']
  exact zero_ne_one (tendsto_nhds_unique (h discreteSetup) h1)
