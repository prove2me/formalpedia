-- Prove2me | Definitions.hex_5f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomConjOfTraceEqHarrisTaylorOrder
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomConjOfTraceEqHarrisTaylorOrder
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:03.20366+00:00
-- url     : https://prove2.me/theorems/5f5e50c6-64b8-56e7-aab9-b7e7a527d5c6
-- title:
--   Ring Hom Conj Of Trace Eq Harris Taylor Order
-- statement:
--   Definitions and structural lemmas for Ring Hom Conj Of Trace Eq Harris Taylor Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomConjOfTraceEqHarrisTaylorOrder.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_2c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOrderPiMatrixEmbeddingsStatement
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendsAlgHomOfSpanOfFinrankEqStatement
import Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugateStatement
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
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


