-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.topOdd_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:32.503038+00:00
-- url     : https://prove2.me/submissions/0b6acc6e-eced-4a8c-a08f-8410641e9cc4

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Theorems.hex_6e.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_strictMono
import Theorems.hex_62.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_spec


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
theorem _root_.solution (i i' : Fin (segS X.TT j)) (h : topOdd X j i = topOdd X j i') : i = i' := by
  have h1 : segPos X.TT j i = segPos X.TT j i' := congrArg Subtype.val h
  have a1 := (pos_spec X.TT j i).2
  have a2 := (pos_spec X.TT j i').2
  rw [h1, a2] at a1
  exact (dist_strictMono X.TT j).injective a1.symm
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
