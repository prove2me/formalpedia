-- Prove2me | Definitions.hex_10.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:35:34.873883+00:00
-- url     : https://prove2.me/theorems/1021eaed-8bcc-5e6b-8bb6-e033cfe7550f
-- title:
--   Weil Pairing Complex Value Unique
-- statement:
--   Definitions and structural lemmas for Weil Pairing Complex Value Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingComplexValueUnique.lean

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
namespace GlobalTheory.WeilComplexUnique
end GlobalTheory.WeilComplexUnique


