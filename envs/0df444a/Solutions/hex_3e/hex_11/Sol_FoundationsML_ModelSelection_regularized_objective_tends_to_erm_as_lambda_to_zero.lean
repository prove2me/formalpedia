-- Prove2me | solution 1 for FoundationsML.ModelSelection.regularized_objective_tends_to_erm_as_lambda_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:32.227141+00:00
-- url     : https://prove2.me/submissions/2fc536aa-22c6-450a-bc39-2a6d3d0d60ac

import Mathlib

open Filter Topology

theorem solution {α : Type} [Nonempty α] (F R : α → ℝ) (hF : BddBelow (Set.range F))
    (hR : ∀ h, 0 ≤ R h) :
    Tendsto (fun lam : ℝ => ⨅ h, (F h + lam * R h)) (𝓝[≥] 0) (𝓝 (⨅ h, F h)) ∧
    ∀ hl : ℝ → α, (∀ lam : ℝ, 0 < lam → ∀ g, F (hl lam) + lam * R (hl lam) ≤ F g + lam * R g) →
      Tendsto (fun lam : ℝ => F (hl lam)) (𝓝[>] 0) (𝓝 (⨅ h, F h)) := by
  set L := ⨅ h, F h with hL
  have hFL : ∀ h, L ≤ F h := fun h => ciInf_le hF h
  have hbdd : ∀ lam : ℝ, 0 ≤ lam → BddBelow (Set.range fun h => F h + lam * R h) := by
    intro lam hlam
    refine ⟨L, ?_⟩
    rintro _ ⟨h, rfl⟩
    have := hFL h
    have := mul_nonneg hlam (hR h)
    simp only; linarith
  have hlow : ∀ lam : ℝ, 0 ≤ lam → L ≤ ⨅ h, (F h + lam * R h) := by
    intro lam hlam
    refine le_ciInf fun h => ?_
    have := hFL h
    have := mul_nonneg hlam (hR h)
    linarith
  have part1 : Tendsto (fun lam : ℝ => ⨅ h, (F h + lam * R h)) (𝓝[≥] 0) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact lt_of_lt_of_le ha (hlow lam hlam)
    · obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt hb
      have hc : Tendsto (fun lam : ℝ => F h + lam * R h) (𝓝[≥] 0) (𝓝 (F h)) := by
        have : Continuous (fun lam : ℝ => F h + lam * R h) := by fun_prop
        have h2 := this.tendsto 0
        simp only [zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds hh)] with lam hlam hlt
      exact lt_of_le_of_lt (ciInf_le (hbdd lam hlam) h) hlt
  refine ⟨part1, ?_⟩
  intro hl hmin
  have part1' := part1.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds part1' ?_ ?_
  · exact Eventually.of_forall fun lam => hFL (hl lam)
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    refine le_ciInf fun g => ?_
    have := hmin lam hlam g
    have := mul_nonneg (le_of_lt hlam) (hR (hl lam))
    linarith
