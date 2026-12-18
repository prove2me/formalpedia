-- Prove2me | Definitions.hex_ee.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothModelNearClosedFibreEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothModelNearClosedFibreEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:56:12.778006+00:00
-- url     : https://prove2.me/theorems/ee77ccd2-299e-5341-b904-c1bd06efaa65
-- title:
--   Exists Smooth Model Near Closed Fibre Embedding
-- statement:
--   Definitions and structural lemmas for Exists Smooth Model Near Closed Fibre Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothModelNearClosedFibreEmbedding.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomainStatement
import Definitions.hex_a5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProperStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChartProductAtClosedPointClosedFibreStatement
import Definitions.hex_4b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackRestrictISupOfForallRestrictStatement
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothISupOpensCompOfForallSmoothStatement
import Definitions.hex_7d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFieldPointsClosedFibreSameProjectiveImageStatement
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedPointsClosedFibreMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


