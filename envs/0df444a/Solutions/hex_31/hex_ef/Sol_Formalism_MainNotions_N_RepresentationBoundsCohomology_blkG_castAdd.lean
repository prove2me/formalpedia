-- Prove2me | solution 1 for Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:21:33.66474+00:00
-- url     : https://prove2.me/submissions/58e89ebe-7995-4541-ab16-2480b7ddde63

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq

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
variable (r t : ℕ)
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
theorem _root_.solution (a : Fin r) : blkG r t (Fin.castAdd t a) = 0 := by
  rw [blkG, dif_pos (by simp)]
end Formalism.MainNotions.N.RepresentationBoundsCohomology
