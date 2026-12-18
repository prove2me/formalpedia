-- Prove2me | Definitions.hex_f8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFormallySmoothSquareZeroLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFormallySmoothSquareZeroLift
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:54:01.120702+00:00
-- url     : https://prove2.me/theorems/f8543f60-4a55-552e-904f-82ec89ed4111
-- title:
--   Harris Taylor Formally Smooth Square Zero Lift
-- statement:
--   Definitions and structural lemmas for Harris Taylor Formally Smooth Square Zero Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorFormallySmoothSquareZeroLift.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_68.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsLiftSquareZeroArtinianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT


