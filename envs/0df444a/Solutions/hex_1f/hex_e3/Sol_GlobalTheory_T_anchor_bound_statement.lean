-- Prove2me | solution 1 for GlobalTheory.T.anchor_bound_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:08:14.383468+00:00
-- url     : https://prove2.me/submissions/f4a73ae3-1c40-415e-9c4f-91162244efc8

import Mathlib
import Definitions.hex_1b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnchorBoundStatement
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_67.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnchorBoundStatementStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_cd.hex_78.Thm_GlobalTheory_CovTop_anchor_holds
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Anchor := by
  first | exact @GlobalTheory.CovTop.anchor_holds | exact GlobalTheory.CovTop.anchor_holds | (intros; apply GlobalTheory.CovTop.anchor_holds <;> assumption)
end _root_.GlobalTheory.T
