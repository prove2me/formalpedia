-- Prove2me | Definitions.hex_f7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonempty
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:12:08.062963+00:00
-- url     : https://prove2.me/theorems/f74252e5-6b66-500b-831d-4518d794d6d9
-- title:
--   Harris Taylor Integral Model Nonempty
-- statement:
--   Definitions and structural lemmas for Harris Taylor Integral Model Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorIntegralModelNonempty.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiProjectiveHarrisTaylorFamilyStatement
import Definitions.hex_d8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionStatement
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
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


