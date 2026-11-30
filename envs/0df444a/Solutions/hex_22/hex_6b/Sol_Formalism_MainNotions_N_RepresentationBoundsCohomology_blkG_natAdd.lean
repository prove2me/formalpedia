-- Prove2me | solution 1 for Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:26:54.851463+00:00
-- url     : https://prove2.me/submissions/ce3d5251-e60e-4d20-bcef-33f2d493abc3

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
theorem _root_.solution (c : Fin t) : blkG r t (Fin.natAdd r c) = c.succ := by
  rw [blkG, dif_neg (by simp only [Fin.coe_natAdd]; omega)]
  ext
  simp
end Formalism.MainNotions.N.RepresentationBoundsCohomology
