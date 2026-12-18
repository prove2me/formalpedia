-- Prove2me | Definitions.hex_8f.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexModelPointsOfGenericFiberEmbedding
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexModelPointsOfGenericFiberEmbedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T04:45:36.912075+00:00
-- url     : https://prove2.me/theorems/8fadeacd-a326-5726-b3e0-cc496c3f389e
-- title:
--   Complex Model Points Of Generic Fiber Embedding
-- statement:
--   Definitions and structural lemmas for Complex Model Points Of Generic Fiber Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ComplexModelPointsOfGenericFiberEmbedding.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibre
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Gen


