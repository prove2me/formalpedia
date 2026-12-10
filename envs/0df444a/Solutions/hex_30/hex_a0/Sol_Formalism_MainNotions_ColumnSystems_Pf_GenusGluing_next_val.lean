-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.next_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:48:08.827663+00:00
-- url     : https://prove2.me/submissions/ef426492-3cc0-48bd-8b65-cfc3b44b2a3d

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Theorems.hex_ef.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_posAdd_cdist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution : ((segStart X.TT j).val + segG X.TT j) % X.n' = (segNext X.TT j).val := by
  have e := congrArg Fin.val (posAdd_cdist (segStart X.TT j) (segNext X.TT j))
  have e' : ((segStart X.TT j).val + cdist (segStart X.TT j) (segNext X.TT j)) % X.n' = (segNext X.TT j).val := e
  unfold segG
  split_ifs with h
  · rw [h, Nat.add_zero] at e'
    rw [Nat.add_mod_right]; exact e'
  · exact e'
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
