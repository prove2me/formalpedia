-- Prove2me | Definitions.hex_26.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfCharts
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfCharts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:12:15.598033+00:00
-- url     : https://prove2.me/theorems/26de2c1e-ce26-577b-8cfa-cd125ee742d8
-- title:
--   Finite Kummer Selmer Of Charts
-- statement:
--   Definitions and structural lemmas for Finite Kummer Selmer Of Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOfCharts.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_7a.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSpanKummerSelmerRepresentatives
import Definitions.hex_4f.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NoethSp
import Definitions.hex_f9.hex_2d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOnPrimeStratum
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


