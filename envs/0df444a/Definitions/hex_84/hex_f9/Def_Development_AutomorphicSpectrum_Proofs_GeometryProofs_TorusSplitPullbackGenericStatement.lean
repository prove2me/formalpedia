-- Prove2me | Definitions.hex_84.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGenericStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGenericStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:44:56.307731+00:00
-- url     : https://prove2.me/theorems/84f9902f-71fc-5ecc-976c-cc24a781ed35
-- title:
--   Torus Split Pullback Generic Statement
-- statement:
--   Definitions and structural lemmas for Torus Split Pullback Generic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusSplitPullbackGenericStatement.lean

import Mathlib
import Definitions.hex_6c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGeneric
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj


