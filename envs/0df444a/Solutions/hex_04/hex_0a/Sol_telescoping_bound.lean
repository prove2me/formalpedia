-- Prove2me | solution 1 for telescoping_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:32.90426+00:00
-- url     : https://prove2.me/submissions/ef9f78db-0e25-48e4-b494-17cf5e7aef1d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {D : ℝ} (k : ℕ)
    {x y_k : A} (hy_k_near : dist x y_k ≤ dyadicScale D k)
    {y_k1 : A} (hy_k1_near : dist x y_k1 ≤ dyadicScale D (k + 1)) :
    dist y_k y_k1 ≤ dyadicScale D k + dyadicScale D (k + 1) := by
  calc dist y_k y_k1 ≤ dist y_k x + dist x y_k1 := dist_triangle _ _ _
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) := by
        apply add_le_add
        · rw [dist_comm]; exact hy_k_near
        · exact hy_k1_near
