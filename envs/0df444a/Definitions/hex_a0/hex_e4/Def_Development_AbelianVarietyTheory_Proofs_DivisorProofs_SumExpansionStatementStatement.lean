-- Prove2me | Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExpansionStatementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExpansionStatementStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T08:34:11.874743+00:00
-- url     : https://prove2.me/theorems/a0e4c3b0-889b-513e-a9db-995005bf50a0
-- title:
--   Sum Expansion Statement Statement
-- statement:
--   Definitions and structural lemmas for Sum Expansion Statement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumExpansionStatementStatement.lean

import Mathlib
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExpansionStatement
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds


