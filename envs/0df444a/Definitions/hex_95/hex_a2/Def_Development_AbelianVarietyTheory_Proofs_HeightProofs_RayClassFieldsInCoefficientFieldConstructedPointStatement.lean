-- Prove2me | Definitions.hex_95.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RayClassFieldsInCoefficientFieldConstructedPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_RayClassFieldsInCoefficientFieldConstructedPointStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T22:06:00.90513+00:00
-- url     : https://prove2.me/theorems/95a2e631-ed63-594e-83ef-0932c9d187ed
-- title:
--   Ray Class Fields In Coefficient Field Constructed Point Statement
-- statement:
--   Definitions and structural lemmas for Ray Class Fields In Coefficient Field Constructed Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RayClassFieldsInCoefficientFieldConstructedPointStatement.lean

import Mathlib
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RayClassFieldsInCoefficientFieldConstructedPoint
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


