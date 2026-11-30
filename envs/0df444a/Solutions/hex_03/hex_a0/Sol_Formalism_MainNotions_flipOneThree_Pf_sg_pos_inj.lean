-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sg_pos_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:30:46.656052+00:00
-- url     : https://prove2.me/submissions/d84a3bf4-81a9-4773-9dfe-1687530ca0d9

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Theorems.hex_4f.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_dists_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Function.Injective (segPos TT j) := by
  intro i i' h
  have e1 := (sg_pos_spec TT j i).2.2.1
  have e2 := (sg_pos_spec TT j i').2.2.1
  rw [h] at e1
  exact sg_dists_inj TT j (e1.symm.trans e2)
end Formalism.MainNotions.flipOneThree.Pf
