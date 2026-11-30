-- Prove2me | Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:03:29.124642+00:00
-- url     : https://prove2.me/theorems/656d72f9-df0e-5e3a-8db1-5c024c2cb1eb
-- title:
--   Dual Weyl Extremal Reproducing Norm Sq One
-- statement:
--   Definitions and structural lemmas for Dual Weyl Extremal Reproducing Norm Sq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOne.lean

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace
namespace GlobalTheory.DualWeyl.Repro
variable {N : ℕ} {la : Fin N → ℕ}
end GlobalTheory.DualWeyl.Repro


