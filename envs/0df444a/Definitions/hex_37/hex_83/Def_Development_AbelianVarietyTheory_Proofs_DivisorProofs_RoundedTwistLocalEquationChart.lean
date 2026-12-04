-- Prove2me | Definitions.hex_37.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:23.617817+00:00
-- url     : https://prove2.me/theorems/37834967-1738-5589-9df3-ce22c13e802c
-- title:
--   Rounded Twist Local Equation Chart
-- statement:
--   Definitions and structural lemmas for Rounded Twist Local Equation Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RoundEqn
open GlobalTheory.Cartier.CartierDiv
variable {X : Scheme.{0}} [IsIntegral X]
end GlobalTheory.RoundEqn


