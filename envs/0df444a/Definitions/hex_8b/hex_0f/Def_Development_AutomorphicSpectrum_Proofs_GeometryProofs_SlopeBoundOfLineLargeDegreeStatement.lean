-- Prove2me | Definitions.hex_8b.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLineLargeDegreeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLineLargeDegreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:58.381888+00:00
-- url     : https://prove2.me/theorems/8b0fa5ec-8306-5e0c-8834-f6f1b01bbb5e
-- title:
--   Slope Bound Of Line Large Degree Statement
-- statement:
--   Definitions and structural lemmas for Slope Bound Of Line Large Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SlopeBoundOfLineLargeDegreeStatement.lean

import Mathlib
import Definitions.hex_80.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLineLargeDegree
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl


