-- Prove2me | solution 1 for dist_projectToNet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:04:13.918889+00:00
-- url     : https://prove2.me/submissions/edb17b65-e71b-4211-b09f-080ea33ad375

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_22.hex_7e.Thm_dist_nearestInFinset_of_isENet

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) {x : A} (hx : x ∈ s) :
    dist x (projectToNet dn k ht x) ≤ dyadicScale D k :=
  dist_nearestInFinset_of_isENet (dn.isNet k) ht hx
