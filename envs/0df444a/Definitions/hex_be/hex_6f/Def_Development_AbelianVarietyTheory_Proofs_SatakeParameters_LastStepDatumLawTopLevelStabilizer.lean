-- Prove2me | Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawTopLevelStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawTopLevelStabilizer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:50:06.276971+00:00
-- url     : https://prove2.me/theorems/be6fd7e0-f4eb-51b5-bcbc-5189ed2e1f06
-- title:
--   Last Step Datum Law Top Level Stabilizer
-- statement:
--   Definitions and structural lemmas for Last Step Datum Law Top Level Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumLawTopLevelStabilizer.lean

import Mathlib
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d8.hex_eb.Def_Formalism_LocalToGlobal_Columns_XtSumSingle
import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_40.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiTop
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_78.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceMStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker NumberField IsDedekindDomain Classical
noncomputable section
namespace GlobalTheory.StabTopLaw
end GlobalTheory.StabTopLaw


