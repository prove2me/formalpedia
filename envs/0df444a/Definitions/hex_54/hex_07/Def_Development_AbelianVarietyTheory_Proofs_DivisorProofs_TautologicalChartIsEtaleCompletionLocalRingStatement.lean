-- Prove2me | Definitions.hex_54.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartIsEtaleCompletionLocalRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartIsEtaleCompletionLocalRingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:05:32.351497+00:00
-- url     : https://prove2.me/theorems/5407326b-11e3-5295-9b78-0504cb802e20
-- title:
--   Tautological Chart Is Etale Completion Local Ring Statement
-- statement:
--   Definitions and structural lemmas for Tautological Chart Is Etale Completion Local Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalChartIsEtaleCompletionLocalRingStatement.lean

import Mathlib
import Definitions.hex_14.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartIsEtaleCompletionLocalRing
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


