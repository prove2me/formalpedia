-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pos_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:05:21.800952+00:00
-- url     : https://prove2.me/submissions/92963c64-904f-43f7-acea-151dc506675b

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_ef.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_posAdd_cdist
import Theorems.hex_89.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_get_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    segPos TT j i ∈ TT ∧ ¬ Even (segPos TT j i).val := by
  obtain ⟨s, hs, hd⟩ := get_spec TT j i
  unfold segPos
  rw [← hd, posAdd_cdist]
  exact ⟨hs.1, hs.2.1⟩
end Formalism.MainNotions.ColumnSystems.Pf
