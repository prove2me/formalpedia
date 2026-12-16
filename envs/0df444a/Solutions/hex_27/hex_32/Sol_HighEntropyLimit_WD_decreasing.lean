-- Prove2me | solution 1 for HighEntropyLimit.WD_decreasing
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:36:42.862841+00:00
-- url     : https://prove2.me/submissions/5e49726d-9d98-45fb-9f82-3710d6caafe5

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

theorem solution : ¬ (∀ S : Setup, Antitone (WD S)) := by
  intro h
  have hle : WD discreteSetup 1 ≤ WD discreteSetup 0 :=
    h discreteSetup (zero_le_one : (0 : ℝ) ≤ 1)
  rw [worst 1 zero_le_one, worst 0 le_rfl] at hle
  norm_num at hle
