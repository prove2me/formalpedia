-- Prove2me | solution 1 for frontier_UIIic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:50.23116+00:00
-- url     : https://prove2.me/submissions/e521996c-dfef-48c7-a17b-8b0edd78ed3a

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks

set_option autoImplicit true
open Set Topology
noncomputable section
theorem _root_.solution {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    frontier {y : UnitInterval | (y : ℝ) ≤ c} = {y : UnitInterval | (y : ℝ) = c} := by
  have hclosed : IsClosed {y : UnitInterval | (y : ℝ) ≤ c} :=
    isClosed_Iic.preimage continuous_subtype_val
  have hint : interior {y : UnitInterval | (y : ℝ) ≤ c}
      = {y : UnitInterval | (y : ℝ) < c} := by
    refine Subset.antisymm ?_ (interior_maximal (fun y (hy : (y : ℝ) < c) => hy.le)
      (isOpen_Iio.preimage continuous_subtype_val))
    intro y hy
    show (y : ℝ) < c
    by_contra hlt
    have hymem : y ∈ {y : UnitInterval | (y : ℝ) ≤ c} := interior_subset hy
    have hyc : (y : ℝ) = c := le_antisymm hymem (not_lt.mp hlt)
    have hS : {y : UnitInterval | (y : ℝ) ≤ c} ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    rw [nhds_subtype] at hS
    obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp hS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    set δ := min (ε/2) ((1 - c)/2) with hδdef
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ1 : c + δ ≤ 1 := by
      have h := min_le_right (ε/2) ((1 - c)/2)
      have : δ ≤ (1 - c)/2 := h
      linarith
    have hmem : c + δ ∈ UnitInterval := ⟨by linarith, hδ1⟩
    have hballmem : c + δ ∈ Metric.ball (y : ℝ) ε := by
      rw [Metric.mem_ball, hyc, Real.dist_eq,
        show c + δ - c = δ from by ring, abs_of_pos hδ0]
      exact hδε
    have hin : (⟨c + δ, hmem⟩ : UnitInterval) ∈ Subtype.val ⁻¹' V := hball hballmem
    have hle : c + δ ≤ c := hVsub hin
    linarith
  rw [hclosed.frontier_eq, hint]
  ext y
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
