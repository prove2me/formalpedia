-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.tD_hasRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:41.589569+00:00
-- url     : https://prove2.me/submissions/98c88c6c-eaae-4b7f-8b73-219a938084a4

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_2a.hex_35.Thm_Formalism_L2_DIV_Test_tB_hasRes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
namespace Formalism.L2.DIV.Test3
theorem _root_.solution : tD.HasRes3 p1 x1 := ⟨tB_hasRes, fun _ => rfl⟩
end Formalism.L2.DIV.Test3
