-- Prove2me | Definitions.hex_c5.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsHTAtIff
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsHTAtIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:12:12.096482+00:00
-- url     : https://prove2.me/theorems/c54f26a1-c7d8-5d0a-96e7-282a29e6dd0a
-- title:
--   Is HTAt Iff
-- statement:
--   Definitions and structural lemmas for Is HTAt Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsHTAtIff.lean

import Mathlib
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkLoc
import Definitions.hex_57.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.HtLink
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.BT hiding genPt
open GlobalTheory.CompanionTheory.Ar.HTTie
end GlobalTheory.CompanionTheory.HtLink


