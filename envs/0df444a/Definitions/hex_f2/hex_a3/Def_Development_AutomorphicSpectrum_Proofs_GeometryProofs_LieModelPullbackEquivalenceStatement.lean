-- Prove2me | Definitions.hex_f2.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalenceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalenceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:53:10.709658+00:00
-- url     : https://prove2.me/theorems/f2a34469-66d6-5b6f-9a8f-0f54e8f5e25c
-- title:
--   Lie Model Pullback Equivalence Statement
-- statement:
--   Definitions and structural lemmas for Lie Model Pullback Equivalence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelPullbackEquivalenceStatement.lean

import Mathlib
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


