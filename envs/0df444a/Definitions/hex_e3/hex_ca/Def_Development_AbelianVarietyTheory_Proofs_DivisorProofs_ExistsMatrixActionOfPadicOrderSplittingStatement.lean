-- Prove2me | Definitions.hex_e3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixActionOfPadicOrderSplittingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixActionOfPadicOrderSplittingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:53:27.368474+00:00
-- url     : https://prove2.me/theorems/e3ca2b4a-a40b-5942-8263-811f037fad57
-- title:
--   Exists Matrix Action Of Padic Order Splitting Statement
-- statement:
--   Definitions and structural lemmas for Exists Matrix Action Of Padic Order Splitting Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixActionOfPadicOrderSplittingStatement.lean

import Mathlib
import Definitions.hex_06.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixActionOfPadicOrderSplitting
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
open IsLocalRing
universe u


