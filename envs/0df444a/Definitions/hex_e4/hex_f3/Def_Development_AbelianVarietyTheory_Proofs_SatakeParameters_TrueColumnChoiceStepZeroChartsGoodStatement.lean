-- Prove2me | Definitions.hex_e4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceStepZeroChartsGoodStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceStepZeroChartsGoodStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:23:01.804218+00:00
-- url     : https://prove2.me/theorems/e4f358f0-e1cb-5784-b4b9-48ea4aa9c70d
-- title:
--   True Column Choice Step Zero Charts Good Statement
-- statement:
--   Definitions and structural lemmas for True Column Choice Step Zero Charts Good Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnChoiceStepZeroChartsGoodStatement.lean

import Mathlib
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceStepZeroChartsGood
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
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


