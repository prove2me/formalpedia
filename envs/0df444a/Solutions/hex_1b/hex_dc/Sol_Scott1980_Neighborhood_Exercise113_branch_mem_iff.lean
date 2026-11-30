-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise113.branch_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:49:36.545161+00:00
-- url     : https://prove2.me/submissions/65291793-61fa-4ce2-a64e-82b0b0f0a12f

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
import Theorems.hex_08.hex_a6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iUnion
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise113
theorem _root_.solution (p : ℕ → Bool) {σ : Str} :
    (branch p).mem (cone σ) ↔ ∃ n, σ <+: prefixSeq p n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (B.mem_iUnion (branchSeq p) (branchSeq_mono p)).mp h
    exact ⟨n, cone_subset_cone.mp hn.2⟩
  · rintro ⟨n, hn⟩
    exact (B.mem_iUnion (branchSeq p) (branchSeq_mono p)).mpr
      ⟨n, memB_cone σ, cone_subset_cone.mpr hn⟩
end Scott1980.Neighborhood.Exercise113
