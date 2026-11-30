-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.idxSigR_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:21.06815+00:00
-- url     : https://prove2.me/submissions/ca0c27bb-4fdb-4419-a502-d76e898a23cf

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Theorems.hex_2c.hex_12.Thm_Formalism_MainNotions_Inhab_idxRowLoc_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (R : Ranks) (g : Fin 2 → ℕ) (hg : ∀ i, (g i).Prime) : 0 < idxSigR R g := by
  have := fun i => NeZero.mk (hg i).ne_zero
  have h0 := idxRowLoc_pos (g 0) R.k R.m
  have h1 := idxRowLoc_pos (g 1) R.k R.m
  unfold idxSigR
  positivity
end Formalism.MainNotions.Inhab
