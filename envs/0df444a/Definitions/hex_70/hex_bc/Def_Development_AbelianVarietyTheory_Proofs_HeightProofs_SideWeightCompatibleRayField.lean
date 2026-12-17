-- Prove2me | Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightCompatibleRayField
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightCompatibleRayField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:30.507497+00:00
-- url     : https://prove2.me/theorems/70bc7673-cb75-5c28-93c0-03494cf66129
-- title:
--   Side Weight Compatible Ray Field
-- statement:
--   Definitions and structural lemmas for Side Weight Compatible Ray Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SideWeightCompatibleRayField.lean

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WPtFrame
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoreFrameCompatibleConstructedPointStatement
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightPsiChoiceTameStatement
import Definitions.hex_ed.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightExportLevelStatement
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


