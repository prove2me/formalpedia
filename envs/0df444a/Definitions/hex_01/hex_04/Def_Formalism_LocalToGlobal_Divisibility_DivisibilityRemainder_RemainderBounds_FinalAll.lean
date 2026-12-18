-- Prove2me | Definitions.hex_01.hex_04.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RemainderBounds_FinalAll
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RemainderBounds_FinalAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:17:49.040944+00:00
-- url     : https://prove2.me/theorems/0104074a-8074-5a13-a9d2-8aff7008cf4e
-- title:
--   Final All
-- statement:
--   Definitions and structural lemmas for Final All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/RemainderBounds/FinalAll.lean

import Definitions.hex_09.hex_dd.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RemainderBounds_RemainingBoundFinal
import Definitions.hex_ef.hex_e6.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_FunTop
import Definitions.hex_d8.hex_71.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_RationalFamilyRemainingClosed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.Pk Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx Formalism.L2.Top3 Formalism.L2.Top4 Formalism.L2.RowDataTransport Formalism.L2.DIV.Arith4S
namespace Formalism.L2.DIV.RestAll
end Formalism.L2.DIV.RestAll
end


