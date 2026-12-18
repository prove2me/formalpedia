-- Prove2me | Definitions.hex_f3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceGoodChartsEveryStage
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceGoodChartsEveryStage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:21.022423+00:00
-- url     : https://prove2.me/theorems/f315b7d3-1f04-574b-9188-b48d4b895221
-- title:
--   True Column Choice Good Charts Every Stage
-- statement:
--   Definitions and structural lemmas for True Column Choice Good Charts Every Stage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnChoiceGoodChartsEveryStage.lean

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_42.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnsGoodChartsMiddleStepsStatement
import Definitions.hex_e4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceStepZeroChartsGoodStatement
import Definitions.hex_7e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodChartLastStepAllTuplesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwU.AtTrue
end GlobalTheory.TwU.AtTrue


