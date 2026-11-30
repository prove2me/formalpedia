-- Prove2me | Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangentStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:32:54.439647+00:00
-- url     : https://prove2.me/theorems/66801611-10ae-5632-b384-50184a79ddd4
-- title:
--   Fderiv Torus Coordinate Ratio Eq Zero Of Tangent Statement
-- statement:
--   Definitions and structural lemmas for Fderiv Torus Coordinate Ratio Eq Zero Of Tangent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FderivTorusCoordinateRatioEqZeroOfTangentStatement.lean

import Mathlib
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangent
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries


