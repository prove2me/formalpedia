-- Prove2me | solution 1 for Formalism.L2.DIV.restRowsFiniteGroupCard_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:33:30.048388+00:00
-- url     : https://prove2.me/submissions/05d02435-f207-4193-95e8-251850863716

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows
namespace Formalism.L2.DIV
theorem _root_.solution (D : Formalism.BasicNotions.D7) : 0 < D.what₂.restRowsFiniteGroupCard := D.what₂.restRowsFiniteGroupCard_pos
end Formalism.L2.DIV
