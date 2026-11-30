-- Prove2me | Definitions.hex_c3.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:29:18.537007+00:00
-- url     : https://prove2.me/theorems/c36d77fe-ed7b-4957-822a-1c24de01eae5
-- title:
--   Kills Over Of Adic Completion Statement
-- statement:
--   Definitions and structural lemmas for Kills Over Of Adic Completion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KillsOverOfAdicCompletionStatement.lean

import Mathlib
import Definitions.hex_73.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletion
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


