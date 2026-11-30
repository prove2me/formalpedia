-- Prove2me | Definitions.hex_ca.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:30.759345+00:00
-- url     : https://prove2.me/theorems/ca851102-c374-4cb7-88e7-7a3793a9121b
-- title:
--   Lie Model Is Base Change
-- statement:
--   Definitions and structural lemmas for Lie Model Is Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelIsBaseChange.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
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
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


