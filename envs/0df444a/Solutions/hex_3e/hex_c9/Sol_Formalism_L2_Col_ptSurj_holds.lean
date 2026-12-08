-- Prove2me | solution 1 for Formalism.L2.Col.ptSurj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:44:54.378929+00:00
-- url     : https://prove2.me/submissions/961d1a04-ce49-44ca-a54a-2da692f587e8

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_3f.hex_42.Def_Formalism_LocalToGlobal_Columns_TiedPtSurj
import Theorems.hex_f2.hex_b9.Thm_Formalism_L2_Col_colDecoPtSurj
import Theorems.hex_0e.hex_01.Thm_Formalism_L2_Col_unimodGenus_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution (d : ColDat) : PtSurj d := fun u i =>
  colDecoPtSurj d.sp.cm d.hPr u (d.R.N i) (unimodGenus_holds d.sp.cm (d.R.N i))
end Formalism.L2.Col
