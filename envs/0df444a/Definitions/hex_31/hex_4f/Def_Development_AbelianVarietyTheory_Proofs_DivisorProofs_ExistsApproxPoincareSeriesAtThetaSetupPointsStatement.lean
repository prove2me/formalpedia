-- Prove2me | Definitions.hex_31.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxPoincareSeriesAtThetaSetupPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxPoincareSeriesAtThetaSetupPointsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T04:16:59.085324+00:00
-- url     : https://prove2.me/theorems/314f8eab-94f5-55f5-8832-c22c8cdd5e24
-- title:
--   Exists Approx Poincare Series At Theta Setup Points Statement
-- statement:
--   Definitions and structural lemmas for Exists Approx Poincare Series At Theta Setup Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxPoincareSeriesAtThetaSetupPointsStatement.lean

import Mathlib
import Definitions.hex_52.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxPoincareSeriesAtThetaSetupPoints
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc


