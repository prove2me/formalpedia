-- Prove2me | solution 1 for Erdos910.Rudin.Plane.eq_of_mem_interior_link
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:34:03.920652+00:00
-- url     : https://prove2.me/submissions/e1cf16f3-07c0-48d7-902c-42f1cba4d35f

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart
import Theorems.hex_65.hex_c5.Thm_Erdos910_Rudin_Chains_Emb_not_mem_interior_image

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {k l l' : ℕ} (hl : l < (stage k).L) (hl' : l' < (stage k).L)
    {z : E} (hz : z ∈ interior ((Q.Γ k).link l)) (hz' : z ∈ (Q.Γ k).link l') : l' = l := by
  by_contra hne
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := interior_subset hz
  obtain ⟨⟨x', y'⟩, hxy', he⟩ := hz'
  have := (stage k).emb.inj (slink_subset_rect hl' hxy') (slink_subset_rect hl hxy) he
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have hL : ((l : ℝ) + 1 ≤ (stage k).L) := by exact_mod_cast hl
  have hL' : ((l' : ℝ) + 1 ≤ (stage k).L) := by exact_mod_cast hl'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hxy
  obtain ⟨⟨h1', h2'⟩, -⟩ := hxy'
  apply Emb.not_mem_interior_image (stage k).emb (slink_subset_rect hl)
    (slink_subset_rect hl ⟨⟨h1, h2⟩, h3, h4⟩) ?_ hz
  intro ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  rcases lt_or_gt_of_ne hne with h | h
  · -- `l' < l`: the point is on the left edge of link `l`
    have h' : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
    have hx : x' = l := le_antisymm (by linarith) h1
    have hl1 : (1 : ℝ) ≤ l := by linarith [(Nat.cast_nonneg l' : (0 : ℝ) ≤ l')]
    refine ⟨(x' - δ, y'), ⟨⟨by linarith, by linarith⟩, h3, h4⟩, fun hm => ?_, ?_⟩
    · linarith [hm.1.1]
    · rw [Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact max_lt hδε hε
  · -- `l < l'`: the point is on the right edge of link `l`
    have h' : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
    have hx : x' = l + 1 := le_antisymm h2 (by linarith)
    refine ⟨(x' + δ, y'), ⟨⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)], by linarith⟩,
      h3, h4⟩, fun hm => ?_, ?_⟩
    · linarith [hm.1.2]
    · rw [Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos hδ]
      exact max_lt hδε hε
