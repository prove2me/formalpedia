-- Prove2me | Definitions.hex_db.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMinpolyCoeffZeroPowNumberField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMinpolyCoeffZeroPowNumberField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:35:28.232296+00:00
-- url     : https://prove2.me/theorems/db30679c-bed4-521b-8f4a-75eea855ec63
-- title:
--   Abs Norm Minpoly Coeff Zero Pow Number Field
-- statement:
--   Definitions and structural lemmas for Abs Norm Minpoly Coeff Zero Pow Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMinpolyCoeffZeroPowNumberField.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
namespace GlobalTheory.NormTower
open IntermediateField
end GlobalTheory.NormTower


