-- Prove2me | solution 1 for GabayMercier.DualAlgorithm.theorem_2_1_saddle_props
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:14.426802+00:00
-- url     : https://prove2.me/submissions/020a3153-457d-4cbb-82c6-ecdf8f0b8106

import Mathlib
import Definitions.hex_a0.hex_84.Def_InertialFB_IFB_ConvexAnalysis
import Definitions.hex_98.hex_26.Def_GabayMercier_DualAlgorithm_Model

open Filter Topology InertialFB.IFB GabayMercier.DualAlgorithm

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem solution (A : V →L[ℝ] Y) (f₁ : Y → ℝ) (f₂ : Y → EReal)
    (b : StrongDual ℝ V) (hf₂ : IsProperFn f₂) (vs : V) (ys ls : Y)
    (hsp : IsSaddlePoint (lagrangian A f₁ f₂ b) vs ys ls) :
    IsSolution A f₁ f₂ b vs ∧ ys = A vs ∧
      IsSubgradient (fun y => (f₁ y : EReal) + f₂ y) (A vs) ls ∧
      ∀ w : V, inner ℝ ls (A w) = b w := by
  obtain ⟨hmax, hmin⟩ := hsp
  unfold lagrangian at hmax hmin
  -- Comparison with a point of the effective domain makes cancellation legitimate.
  have hs : f₂ ys ≠ ⊤ := by
    obtain ⟨z, hz⟩ := hf₂.2
    have h := lt_of_le_of_lt (hmin vs z) (EReal.add_lt_top (EReal.coe_ne_top _) hz)
    exact (EReal.add_ne_top_iff_ne_top_right (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp h.ne
  have hcast := EReal.coe_toReal hs (hf₂.1 ys)
  have heq : ys = A vs := by
    have h := hmax (ls + (A vs - ys))
    rw [← hcast, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_left] at h
    by_contra hne
    have hp := real_inner_self_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    linarith only [h, hp]
  subst ys
  simp only [sub_self, inner_zero_right, add_zero] at hmin
  refine ⟨⟨EReal.add_ne_top (EReal.coe_ne_top _) hs, ?_⟩, rfl,
    ⟨EReal.add_ne_top (EReal.coe_ne_top _) hs, ?_⟩, ?_⟩
  · intro w
    simpa only [objective, sub_self, inner_zero_right, add_zero] using hmin w (A w)
  · intro z
    dsimp only
    by_cases hz : f₂ z = ⊤
    · simp [hz]
    have h := hmin vs z
    rw [← hcast, ← EReal.coe_toReal hz (hf₂.1 z)] at h ⊢
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right] at h ⊢
    linarith only [h]
  · intro w
    have hp := hmin (vs + w) (A vs)
    have hm := hmin (vs - w) (A vs)
    rw [← hcast] at hp hm
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, map_add, map_sub,
      inner_sub_right, inner_add_right] at hp hm
    linarith only [hp, hm]
