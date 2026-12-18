-- Prove2me | solution 1 for CoupledMinMaxHardness.Red.linVI_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:40:02.992259+00:00
-- url     : https://prove2.me/submissions/188ad3e7-e0a7-4fbe-a3e0-8b39d6e9dd01

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point

set_option autoImplicit false

open scoped Matrix

open CoupledMinMaxHardness in
theorem solution {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    ∃ z ∈ cube d, ∀ z' ∈ cube d, 0 ≤ dot (D *ᵥ z + c) (z' - z) := by
  set f : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun z i => max 0 (min 1 (z i - (D *ᵥ z + c) i)) with hf
  have hcont : Continuous f := by
    have hg : Continuous fun z : Fin d → ℝ => z - (D *ᵥ z + c) :=
      continuous_id.sub ((Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const)
    refine continuous_pi fun i => ?_
    exact continuous_const.max (continuous_const.min ((continuous_apply i).comp hg))
  have hmaps : Set.MapsTo f (cube d) (cube d) := by
    intro z _
    refine ⟨fun i => le_max_left _ _, fun i => ?_⟩
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨z, hz, hfz⟩ := AGT.brouwer_fixed_point (convex_Icc (0 : Fin d → ℝ) 1)
    isCompact_Icc ⟨0, le_refl _, zero_le_one⟩ f hcont.continuousOn hmaps
  refine ⟨z, hz, fun z' hz' => ?_⟩
  unfold dot
  refine Finset.sum_nonneg fun i _ => ?_
  have hfix : max 0 (min 1 (z i - (D *ᵥ z + c) i)) = z i := congrFun hfz i
  have t0 : 0 ≤ z' i := hz'.1 i
  have t1 : z' i ≤ 1 := hz'.2 i
  simp only [Pi.sub_apply]
  set g := (D *ᵥ z + c) i
  set w := z i - g with hw
  by_cases hz0 : z i = 0
  · -- then min 1 w ≤ 0, hence w ≤ 0, i.e. g ≥ 0
    have hm : min 1 w ≤ 0 := by rw [← hz0, ← hfix]; exact le_max_right _ _
    have hw0 : w ≤ 0 := by
      rcases min_cases 1 w with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hm <;> linarith
    rw [hz0]; nlinarith
  by_cases hz1 : z i = 1
  · have hm : 1 ≤ min 1 w := by
      have : max 0 (min 1 w) = min 1 w := by
        rcases max_cases 0 (min 1 w) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1] at hfix; exact absurd hfix.symm hz0
        · exact h1
      rw [← this, hfix, hz1]
    have hw1 : 1 ≤ w := hm.trans (min_le_right _ _)
    rw [hz1]; nlinarith
  · -- interior: z i = w, so g = 0
    have : max 0 (min 1 w) = w := by
      rcases max_cases 0 (min 1 w) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hfix; exact absurd hfix.symm hz0
      · rcases min_cases 1 w with ⟨h2, _⟩ | ⟨h2, _⟩
        · rw [h1, h2] at hfix; exact absurd hfix.symm hz1
        · rw [h1, h2]
    have hg : g = 0 := by linarith
    rw [hg]; simp
