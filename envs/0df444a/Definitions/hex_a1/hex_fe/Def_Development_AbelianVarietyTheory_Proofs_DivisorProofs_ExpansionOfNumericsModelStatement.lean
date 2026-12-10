-- Prove2me | Definitions.hex_a1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOfNumericsModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOfNumericsModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:45:07.26951+00:00
-- url     : https://prove2.me/theorems/a1fe4033-065c-50f6-9f99-898f0a6cdbce
-- title:
--   Expansion Of Numerics Model Statement
-- statement:
--   Definitions and structural lemmas for Expansion Of Numerics Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionOfNumericsModelStatement.lean

import Mathlib
import Definitions.hex_ad.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOfNumericsModel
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


