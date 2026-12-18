-- Prove2me | Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystalReductionSquareZeroArtinianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystalReductionSquareZeroArtinianStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:22:37.865044+00:00
-- url     : https://prove2.me/theorems/65faf8c2-47d3-5117-b960-5bdbf8197991
-- title:
--   Exists Crystal Reduction Square Zero Artinian Statement
-- statement:
--   Definitions and structural lemmas for Exists Crystal Reduction Square Zero Artinian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCrystalReductionSquareZeroArtinianStatement.lean

import Mathlib
import Definitions.hex_1a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystalReductionSquareZeroArtinian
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


