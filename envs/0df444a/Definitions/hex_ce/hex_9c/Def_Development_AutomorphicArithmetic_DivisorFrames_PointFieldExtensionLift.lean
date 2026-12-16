-- Prove2me | Definitions.hex_ce.hex_9c.Def_Development_AutomorphicArithmetic_DivisorFrames_PointFieldExtensionLift
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PointFieldExtensionLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:26:56.314764+00:00
-- url     : https://prove2.me/theorems/ce9cd336-0c7a-542a-a3ec-cae46e058a02
-- title:
--   Point Field Extension Lift
-- statement:
--   Definitions and structural lemmas for Point Field Extension Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PointFieldExtensionLift.lean

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad


