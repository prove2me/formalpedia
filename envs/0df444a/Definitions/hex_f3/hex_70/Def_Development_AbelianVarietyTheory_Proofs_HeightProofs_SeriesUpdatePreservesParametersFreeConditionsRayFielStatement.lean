-- Prove2me | Definitions.hex_f3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParametersFreeConditionsRayFielStatement
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParametersFreeConditionsRayFielStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:45:01.552052+00:00
-- url     : https://prove2.me/theorems/f370600d-6567-54d4-a3d7-f0fcb5ec51d4
-- title:
--   Series Update Preserves Parameters Free Conditions Ray Fiel Statement
-- statement:
--   Definitions and structural lemmas for Series Update Preserves Parameters Free Conditions Ray Fiel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SeriesUpdatePreservesParametersFreeConditionsRayFielStatement.lean

import Mathlib
import Definitions.hex_29.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParamFreeConditionsRayField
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


