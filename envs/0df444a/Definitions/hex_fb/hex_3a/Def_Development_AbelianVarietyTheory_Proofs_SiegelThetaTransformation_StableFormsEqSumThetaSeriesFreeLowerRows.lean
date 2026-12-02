-- Prove2me | Definitions.hex_fb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StableFormsEqSumThetaSeriesFreeLowerRows
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StableFormsEqSumThetaSeriesFreeLowerRows
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:35:02.674679+00:00
-- url     : https://prove2.me/theorems/fb3a1e77-8821-5aaf-a804-8b6e32aae74a
-- title:
--   Stable Forms Eq Sum Theta Series Free Lower Rows
-- statement:
--   Definitions and structural lemmas for Stable Forms Eq Sum Theta Series Free Lower Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StableFormsEqSumThetaSeriesFreeLowerRows.lean

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_1e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelThetaSpan
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_82.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesLowerRowsZeroEqFreeLowerRowsStatement
import Definitions.hex_c1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_VacuumMultiplierUnitaryCocycleStatement
import Definitions.hex_50.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFormExtendToAllLatticesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict


