-- Prove2me | solution 1 for GlobalTheory.SumSize.Model.not_lossLe_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:35:12.627594+00:00
-- url     : https://prove2.me/submissions/cd38d724-8280-4885-87d1-f1fe73933cf8

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_90.hex_bb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NotLossLeOne
import Theorems.hex_7c.hex_62.Thm_GlobalTheory_SumSize_Model_lossLe_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.DivisionValues (vw lw)
open GlobalTheory GlobalTheory.SumSize GlobalTheory.SumSize.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SumSize.Model
theorem _root_.solution (w : PlL D) : ¬ LossLe w 1 (-1) := by
  rw [← map_one D.what₂.embLL, lossLe_iff w one_ne_zero, vw, FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
  norm_num
end GlobalTheory.SumSize.Model
