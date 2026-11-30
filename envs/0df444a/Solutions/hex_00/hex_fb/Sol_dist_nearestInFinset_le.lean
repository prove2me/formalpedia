-- Prove2me | solution 1 for dist_nearestInFinset_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:43.359917+00:00
-- url     : https://prove2.me/submissions/b72fff55-34a7-4461-9738-12c16b6feb3c

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution (t : Finset A) (ht : t.Nonempty) (x : A) (y : A) (hy : y ∈ t) :
    dist x (nearestInFinset t ht x) ≤ dist x y := by
  unfold nearestInFinset
  have hspec := Classical.choose_spec (Finset.exists_mem_eq_inf' ht (fun y => dist x y))
  rw [← hspec.2]
  exact Finset.inf'_le _ hy
