-- Prove2me | Definitions.hex_3c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnsGoodChartsMiddleSteps
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnsGoodChartsMiddleSteps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:07.517339+00:00
-- url     : https://prove2.me/theorems/3c7c5289-d033-5281-9522-6e5ae893ee02
-- title:
--   True Columns Good Charts Middle Steps
-- statement:
--   Definitions and structural lemmas for True Columns Good Charts Middle Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnsGoodChartsMiddleSteps.lean

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_42.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsRebasedOneOffLevelPrimeKilledStatement
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainMiddleStageChartsJoinedMemberStatement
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


