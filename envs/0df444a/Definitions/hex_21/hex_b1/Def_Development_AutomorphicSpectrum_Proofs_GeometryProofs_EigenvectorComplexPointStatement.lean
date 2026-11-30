-- Prove2me | Definitions.hex_21.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPointStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPointStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:51.826361+00:00
-- url     : https://prove2.me/theorems/21b1d58e-c74e-5221-9dd4-930f9f4a4b41
-- title:
--   Eigenvector Complex Point Statement
-- statement:
--   Definitions and structural lemmas for Eigenvector Complex Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenvectorComplexPointStatement.lean

import Mathlib
import Definitions.hex_5f.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPoint
import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric


