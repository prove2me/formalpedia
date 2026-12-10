-- Prove2me | Definitions.hex_21.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPartStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T06:32:14.130103+00:00
-- url     : https://prove2.me/theorems/21332314-46d4-5174-b178-5270e381395a
-- title:
--   On Clauses With Error Of Split Part Statement
-- statement:
--   Definitions and structural lemmas for On Clauses With Error Of Split Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnClausesWithErrorOfSplitPartStatement.lean

import Mathlib
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPart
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


