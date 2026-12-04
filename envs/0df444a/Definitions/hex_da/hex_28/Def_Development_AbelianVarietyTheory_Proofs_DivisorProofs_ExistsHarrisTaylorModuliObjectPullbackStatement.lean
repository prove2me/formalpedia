-- Prove2me | Definitions.hex_da.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullbackStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:02:40.548684+00:00
-- url     : https://prove2.me/theorems/da2895c3-7bfb-5188-878e-0ef90a540157
-- title:
--   Exists Harris Taylor Moduli Object Pullback Statement
-- statement:
--   Definitions and structural lemmas for Exists Harris Taylor Moduli Object Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarrisTaylorModuliObjectPullbackStatement.lean

import Mathlib
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullback
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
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
open GlobalTheory.UPel.HT


