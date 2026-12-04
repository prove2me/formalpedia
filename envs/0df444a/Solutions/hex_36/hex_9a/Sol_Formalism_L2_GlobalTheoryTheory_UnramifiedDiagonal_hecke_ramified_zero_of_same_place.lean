-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.hecke_ramified_zero_of_same_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:11:10.145645+00:00
-- url     : https://prove2.me/submissions/05609896-f8e9-4a63-8123-3d09bf7885d6

import Definitions.hex_18.hex_14.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_TrpDia
import Definitions.hex_4a.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_UpMatch
import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Theorems.hex_05.hex_6b.Thm_CrossDiaZero_dnMatchAll_holds
import Theorems.hex_01.hex_56.Thm_CrossDiaZero_upMatch
import Theorems.hex_8d.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_hecke_ramified_zero_of_matchings
import Theorems.hex_dc.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_diamond_same_place_of_matchings
import Theorems.hex_fa.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_trpDia0_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
theorem _root_.solution (T : Forms0 D u) (hU : UpDiaSame0F T) (hD : DnDiaSame0F T) (hE : EDiaSame0F T)
    (h6 : DUFormulaLevelZero D u) : HeckeRamifiedLevelZero D u :=
  hecke_ramified_zero_of_matchings T (CrossDiaZero.upMatch T) (CrossDiaZero.dnMatchAll_holds D u T) (diamond_same_place_of_matchings T hU hD)
    (trpDia0_of T hU hE) h6
end Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
