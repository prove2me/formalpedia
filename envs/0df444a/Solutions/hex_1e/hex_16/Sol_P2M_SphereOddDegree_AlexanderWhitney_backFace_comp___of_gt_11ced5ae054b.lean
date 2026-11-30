-- Prove2me | solution 1 for P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_gt_11ced5ae054b
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:04:09.670393+00:00
-- url     : https://prove2.me/submissions/3e59aaa7-3b4e-4b07-882e-d4b41592a010

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Mathlib.Tactic


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) (k : Fin (p + q + 2)) (hk : p < k.val) :
    backFace p q ≫ SimplexCategory.δ k
      = SimplexCategory.δ (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))
          ≫ backFace p (q + 1)  := by
  apply SimplexCategory.Hom.ext
  ext i
  have hi : i.val < q+1 := i.isLt
  have hk' := k.isLt
  show ((k.succAbove (⟨i.val + p, by omega⟩ : Fin (p+q+1)) : Fin (p+q+2)) : ℕ) =
    (((⟨k.val - p, by omega⟩ : Fin (q+2)).succAbove i : Fin (q+2)) : ℕ) + p
  by_cases h : i.val + p < k.val
  · rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt]
    · rfl
    · rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
    · rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
  · rw [Fin.succAbove_of_le_castSucc, Fin.succAbove_of_le_castSucc]
    · simp only [Fin.val_succ]; omega
    · rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega
    · rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega



