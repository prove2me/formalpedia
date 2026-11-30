-- Prove2me | Definitions.hex_37.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:04:05.047077+00:00
-- url     : https://prove2.me/theorems/376fc095-7e4b-57c1-a146-7789d95a806e
-- title:
--   Det Hermitian Form At Frame Period Coords Of Unit Frame Statement
-- statement:
--   Definitions and structural lemmas for Det Hermitian Form At Frame Period Coords Of Unit Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement.lean

import Mathlib
import Definitions.hex_5b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrame
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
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


