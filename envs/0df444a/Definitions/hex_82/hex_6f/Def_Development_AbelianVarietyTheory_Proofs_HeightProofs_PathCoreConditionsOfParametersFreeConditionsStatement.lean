-- Prove2me | Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PathCoreConditionsOfParametersFreeConditionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_PathCoreConditionsOfParametersFreeConditionsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:38:09.077475+00:00
-- url     : https://prove2.me/theorems/826fa1c4-e44a-5b43-8843-394a25b32a66
-- title:
--   Path Core Conditions Of Parameters Free Conditions Statement
-- statement:
--   Definitions and structural lemmas for Path Core Conditions Of Parameters Free Conditions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PathCoreConditionsOfParametersFreeConditionsStatement.lean

import Mathlib
import Definitions.hex_14.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PathCoreConditionsOfSizeFreeConditions
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar


