-- Prove2me | Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NnnormMinpolyCoeffFinitePlaceLePow
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NnnormMinpolyCoeffFinitePlaceLePow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:29.907199+00:00
-- url     : https://prove2.me/theorems/0e99661e-ff38-5f39-99b0-04930166f77c
-- title:
--   Nnnorm Minpoly Coeff Finite Place Le Pow
-- statement:
--   Definitions and structural lemmas for Nnnorm Minpoly Coeff Finite Place Le Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NnnormMinpolyCoeffFinitePlaceLePow.lean

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open Classical
namespace GlobalTheory.CoefHeight
open Polynomial
end GlobalTheory.CoefHeight


