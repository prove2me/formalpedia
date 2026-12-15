-- Prove2me | Definitions.hex_c7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCompletionSupIdealSmulEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCompletionSupIdealSmulEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:45:33.848684+00:00
-- url     : https://prove2.me/theorems/c728e62b-ec05-588f-8e46-8a23b4aaa3e6
-- title:
--   Lagrangian Completion Sup Ideal Smul Eq
-- statement:
--   Definitions and structural lemmas for Lagrangian Completion Sup Ideal Smul Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCompletionSupIdealSmulEq.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
universe u
namespace GlobalTheory
open Submodule
end GlobalTheory


