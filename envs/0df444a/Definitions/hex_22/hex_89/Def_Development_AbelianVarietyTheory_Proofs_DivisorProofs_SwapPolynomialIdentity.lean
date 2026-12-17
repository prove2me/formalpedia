-- Prove2me | Definitions.hex_22.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:41:05.276818+00:00
-- url     : https://prove2.me/theorems/2289f499-cc15-5c81-8da6-23cf57ff88e2
-- title:
--   Swap Polynomial Identity
-- statement:
--   Definitions and structural lemmas for Swap Polynomial Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
namespace GlobalTheory.BlockPoint.SwapPolar
variable {κ : Type} [Fintype κ]
end GlobalTheory.BlockPoint.SwapPolar
namespace GlobalTheory.BlockPoint
open GlobalTheory.CovTest GlobalTheory.ArInt
end GlobalTheory.BlockPoint


