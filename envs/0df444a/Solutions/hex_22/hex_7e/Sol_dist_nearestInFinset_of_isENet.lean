-- Prove2me | solution 1 for dist_nearestInFinset_of_isENet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:38.359756+00:00
-- url     : https://prove2.me/submissions/16836869-cfa7-4c08-bd97-cbe0fda7fd5b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_a1.hex_fc.Thm_exists_near_in_net
import Theorems.hex_00.hex_fb.Thm_dist_nearestInFinset_le

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) (ht : t.Nonempty)
    {x : A} (hx : x ∈ s) :
    dist x (nearestInFinset t ht x) ≤ eps := by
  obtain ⟨y, hy_mem, hy_dist⟩ := exists_near_in_net hnet hx
  calc dist x (nearestInFinset t ht x)
    _ ≤ dist x y := dist_nearestInFinset_le t ht x y hy_mem
    _ ≤ eps := hy_dist
