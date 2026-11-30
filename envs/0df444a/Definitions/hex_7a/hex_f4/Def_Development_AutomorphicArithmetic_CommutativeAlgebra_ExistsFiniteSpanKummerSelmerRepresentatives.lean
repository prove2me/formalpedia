-- Prove2me | Definitions.hex_7a.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSpanKummerSelmerRepresentatives
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSpanKummerSelmerRepresentatives
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:15.28893+00:00
-- url     : https://prove2.me/theorems/7af43703-bc77-59cc-83d6-69ac76cd8e24
-- title:
--   Exists Finite Span Kummer Selmer Representatives
-- statement:
--   Definitions and structural lemmas for Exists Finite Span Kummer Selmer Representatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiniteSpanKummerSelmerRepresentatives.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct


