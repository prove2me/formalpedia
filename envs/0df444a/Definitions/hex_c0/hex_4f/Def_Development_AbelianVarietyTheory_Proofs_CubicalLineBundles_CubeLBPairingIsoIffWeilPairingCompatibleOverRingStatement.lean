-- Prove2me | Definitions.hex_c0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:07:29.307773+00:00
-- url     : https://prove2.me/theorems/c04f524f-31c1-59e2-bfab-0071f6777241
-- title:
--   Cube LBPairing Iso Iff Weil Pairing Compatible Over Ring Statement
-- statement:
--   Definitions and structural lemmas for Cube LBPairing Iso Iff Weil Pairing Compatible Over Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement.lean

import Mathlib
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM


