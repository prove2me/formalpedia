-- Prove2me | solution 1 for P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_gt_c94353ff5c73
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:03:57.079219+00:00
-- url     : https://prove2.me/submissions/1efc8487-126e-4e2f-a08c-3de719384aae

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Mathlib.Tactic


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) (k : Fin (p + q + 2)) (hk : p < k.val) :
    frontFace p q ≫ SimplexCategory.δ k = frontFace p (q + 1)  := by
  apply SimplexCategory.Hom.ext
  ext i
  have hi : i.val < p+1 := i.isLt
  have hk' := k.isLt
  show ((k.succAbove (⟨i.val, by omega⟩ : Fin (p+q+1)) : Fin (p+q+2)) : ℕ) = i.val
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · rw [Fin.lt_def]
    have := i.isLt
    simp only [Fin.val_castSucc]
    omega



