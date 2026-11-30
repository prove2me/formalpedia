-- Prove2me | solution 1 for Formalism.MainNotions.N.RepresentationBoundsCohomology.diag_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:43.099278+00:00
-- url     : https://prove2.me/submissions/265cd713-0611-40f7-ae0c-bdf5037e5783

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
import Theorems.hex_ea.hex_bc.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_blkG_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open Matrix Polynomial Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {r t : ℕ} {A : Type} [CommRing A]
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
theorem _root_.solution (M : Matrix (Fin (r + t)) (Fin (r + t)) A)
    (hM : ∀ a b, blkG r t a ≠ blkG r t b → M a b = 0) :
    (Matrix.diagonal fun a => if blkG r t a = 0 then (0 : A) else 1) * M *
        (Matrix.diagonal fun a => if blkG r t a = 0 then (0 : A) else 1) =
      Matrix.diagonal fun a => if blkG r t a = 0 then 0 else M a a := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    split_ifs <;> simp_all
  · rw [if_neg hab]
    by_cases ha : blkG r t a = 0
    · simp [ha]
    · by_cases hb : blkG r t b = 0
      · simp [hb]
      · have hne : blkG r t a ≠ blkG r t b := fun h => hab (blkG_inj h ha)
        simp [hM a b hne]
end Formalism.MainNotions.N.RepresentationBoundsCohomology
