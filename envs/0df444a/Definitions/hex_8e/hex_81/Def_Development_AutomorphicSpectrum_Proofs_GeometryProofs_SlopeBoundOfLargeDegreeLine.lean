-- Prove2me | Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLargeDegreeLine
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLargeDegreeLine
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:30:38.672239+00:00
-- url     : https://prove2.me/theorems/8e814201-b0dd-5a4b-9da9-cfdf974c6120
-- title:
--   Slope Bound Of Large Degree Line
-- statement:
--   Definitions and structural lemmas for Slope Bound Of Large Degree Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SlopeBoundOfLargeDegreeLine.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_24.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineOfKeyDegreeStatement
import Definitions.hex_e0.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ShortVectorOfSubmodule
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.TopSlope
open GroundTheory.Heights₂.Heights.ComplexAt
end GlobalTheory.CompanionTheory.Ar.Sl.TopSlope
namespace GlobalTheory.CompanionTheory.Ar.Sl.TopSlope
end GlobalTheory.CompanionTheory.Ar.Sl.TopSlope


