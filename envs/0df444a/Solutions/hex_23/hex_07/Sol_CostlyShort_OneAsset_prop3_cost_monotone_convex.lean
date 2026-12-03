-- Prove2me | solution 1 for CostlyShort.OneAsset.prop3_cost_monotone_convex
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:30.708151+00:00
-- url     : https://prove2.me/submissions/4d1ac841-4019-4b4c-8e9c-ea6bd32eea4e

import Mathlib
import Definitions.hex_d7.hex_72.Def_CostlyShort_OneAsset_Setting
import Theorems.hex_2f.hex_d9.Thm_CostlyShort_OneAsset_proposition3_one_asset

set_option autoImplicit false
open CostlyShort.OneAsset

theorem solution (σ s : ℝ) (hσ : 0 < σ) (hs0 : 0 < s) (hs1 : s < 1) :
    MonotoneOn (fun δ => costOne σ δ s) (Set.Ici 0) ∧
    StrictMonoOn (fun δ => costOne σ δ s) (Set.Ioi (σ ^ 2 / s)) ∧
    ConvexOn ℝ (Set.Ici 0) (fun δ => costOne σ δ s) := by
  have h := CostlyShort.OneAsset.proposition3_one_asset σ s hσ hs0 hs1
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms solution
