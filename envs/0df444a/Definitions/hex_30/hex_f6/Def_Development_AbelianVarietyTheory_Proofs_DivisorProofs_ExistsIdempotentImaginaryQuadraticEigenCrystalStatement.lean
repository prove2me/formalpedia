-- Prove2me | Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentImaginaryQuadraticEigenCrystalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentImaginaryQuadraticEigenCrystalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:55.893143+00:00
-- url     : https://prove2.me/theorems/30f65a1a-b025-5b4c-998c-2878b7c9288d
-- title:
--   Exists Idempotent Imaginary Quadratic Eigen Crystal Statement
-- statement:
--   Definitions and structural lemmas for Exists Idempotent Imaginary Quadratic Eigen Crystal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentImaginaryQuadraticEigenCrystalStatement.lean

import Mathlib
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentImaginaryQuadraticEigenCrystal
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


