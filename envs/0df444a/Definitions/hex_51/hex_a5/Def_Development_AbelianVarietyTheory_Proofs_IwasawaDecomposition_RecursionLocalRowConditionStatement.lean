-- Prove2me | Definitions.hex_51.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RecursionLocalRowConditionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RecursionLocalRowConditionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:10:36.749007+00:00
-- url     : https://prove2.me/theorems/51a57f2d-025b-5c01-9bfb-0497ab0e4d6b
-- title:
--   Recursion Local Row Condition Statement
-- statement:
--   Definitions and structural lemmas for Recursion Local Row Condition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RecursionLocalRowConditionStatement.lean

import Mathlib
import Definitions.hex_98.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RecursionLocalRowCondition
import Definitions.hex_97.hex_11.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.R3


