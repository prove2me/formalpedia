-- Prove2me | Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:59.541062+00:00
-- url     : https://prove2.me/theorems/aa0c64ce-e72e-549a-a982-87aa14b8132c
-- title:
--   Exists Numerator Ideal Of Anti Invariant Divisor
-- statement:
--   Definitions and structural lemmas for Exists Numerator Ideal Of Anti Invariant Divisor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumeratorIdealOfAntiInvariantDivisor.lean

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
namespace GlobalTheory.NumeratorIdeal
section general
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K]
  [IsFractionRing R K]
end general
end GlobalTheory.NumeratorIdeal


