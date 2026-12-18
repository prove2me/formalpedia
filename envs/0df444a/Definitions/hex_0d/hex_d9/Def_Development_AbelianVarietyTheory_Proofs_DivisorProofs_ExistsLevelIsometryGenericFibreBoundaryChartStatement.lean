-- Prove2me | Definitions.hex_0d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryGenericFibreBoundaryChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryGenericFibreBoundaryChartStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:11:18.394307+00:00
-- url     : https://prove2.me/theorems/0dd9d07b-da3f-5ee1-a6b1-43310d49d1f4
-- title:
--   Exists Level Isometry Generic Fibre Boundary Chart Statement
-- statement:
--   Definitions and structural lemmas for Exists Level Isometry Generic Fibre Boundary Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelIsometryGenericFibreBoundaryChartStatement.lean

import Mathlib
import Definitions.hex_5d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryGenericFibreBoundaryChart
import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LowDat GlobalTheory.LowFilt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


