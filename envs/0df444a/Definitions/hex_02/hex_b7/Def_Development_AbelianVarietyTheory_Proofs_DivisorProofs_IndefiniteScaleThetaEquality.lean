-- Prove2me | Definitions.hex_02.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaEquality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaEquality
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T20:50:42.135504+00:00
-- url     : https://prove2.me/theorems/02b7935a-4715-59c3-9217-1b62cec5cb54
-- title:
--   Indefinite Scale Theta Equality
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Equality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaEquality.lean

import Mathlib
import Definitions.hex_9b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinersAndLiftsExistAtChoicesStatement
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JEvExistsAndJEvBar
import Definitions.hex_a9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeoAct
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FireAtRealisation
end GlobalTheory.FireAtRealisation


