-- Prove2me | Definitions.hex_da.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeRightStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeRightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:26:03.851156+00:00
-- url     : https://prove2.me/theorems/da2b8313-93e3-5158-b6e1-26c0d1d0a0be
-- title:
--   Cusp Volume Right Statement
-- statement:
--   Definitions and structural lemmas for Cusp Volume Right Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspVolumeRightStatement.lean

import Mathlib
import Definitions.hex_b7.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeRight
import Mathlib
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory


