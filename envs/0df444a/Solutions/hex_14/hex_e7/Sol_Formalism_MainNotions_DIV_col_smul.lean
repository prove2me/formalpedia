-- Prove2me | solution 1 for Formalism.MainNotions.DIV.col_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:00.46428+00:00
-- url     : https://prove2.me/submissions/96e0eae8-98f0-4f11-bd91-465f9b7ea204

import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_ee.hex_4e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_PerCol
import Theorems.hex_1c.hex_77.Thm_Formalism_MainNotions_DIV_chainOpM_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
namespace Formalism.MainNotions.DIV
theorem _root_.solution {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc)
    (c : ℂ) (f : C.cls 0 → C.Y 0 → ℂ) : C.col (c • f) = c • C.col f := chainOpM_smul C.wt C.Kmap R.m c f
end Formalism.MainNotions.DIV
