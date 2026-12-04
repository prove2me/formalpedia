-- Prove2me | Definitions.hex_d2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegLeSuccOfEmbeddingRatFunc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegLeSuccOfEmbeddingRatFunc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:28:42.116719+00:00
-- url     : https://prove2.me/theorems/d204a1f3-b0cb-5dba-a8ab-b38b7fdcd429
-- title:
--   Trdeg Le Succ Of Embedding Rat Func
-- statement:
--   Definitions and structural lemmas for Trdeg Le Succ Of Embedding Rat Func, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegLeSuccOfEmbeddingRatFunc.lean

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical


