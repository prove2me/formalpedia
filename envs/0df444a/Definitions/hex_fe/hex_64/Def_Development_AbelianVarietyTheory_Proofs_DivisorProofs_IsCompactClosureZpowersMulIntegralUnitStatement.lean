-- Prove2me | Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersMulIntegralUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersMulIntegralUnitStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:01:36.303076+00:00
-- url     : https://prove2.me/theorems/fe643231-882b-5fa7-b624-7008c8652edd
-- title:
--   Is Compact Closure Zpowers Mul Integral Unit Statement
-- statement:
--   Definitions and structural lemmas for Is Compact Closure Zpowers Mul Integral Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactClosureZpowersMulIntegralUnitStatement.lean

import Mathlib
import Definitions.hex_cb.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersMulIntegralUnit
import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical


