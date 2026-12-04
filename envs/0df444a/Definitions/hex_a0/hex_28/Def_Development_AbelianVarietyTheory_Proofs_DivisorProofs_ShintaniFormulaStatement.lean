-- Prove2me | Definitions.hex_a0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormulaStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:47.014665+00:00
-- url     : https://prove2.me/theorems/a028cdb1-8d22-5224-bd0d-d19786f77675
-- title:
--   Shintani Formula Statement
-- statement:
--   Definitions and structural lemmas for Shintani Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniFormulaStatement.lean

import Mathlib
import Definitions.hex_cc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormula
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open scoped Classical


