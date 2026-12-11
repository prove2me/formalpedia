-- Prove2me | Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEstimateStatementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEstimateStatementStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T21:32:32.405756+00:00
-- url     : https://prove2.me/theorems/2a86560a-8a4d-54f7-a896-e6e07d2684e9
-- title:
--   Rational Estimate Statement Statement
-- statement:
--   Definitions and structural lemmas for Rational Estimate Statement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalEstimateStatementStatement.lean

import Mathlib
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEstimateStatement
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn


