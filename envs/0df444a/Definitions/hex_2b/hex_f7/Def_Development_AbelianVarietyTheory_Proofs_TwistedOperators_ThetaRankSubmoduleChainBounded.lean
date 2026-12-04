-- Prove2me | Definitions.hex_2b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRankSubmoduleChainBounded
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRankSubmoduleChainBounded
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:45:45.838303+00:00
-- url     : https://prove2.me/theorems/2bf702ba-b0d5-5df1-b187-3021cc9b0415
-- title:
--   Theta Rank Submodule Chain Bounded
-- statement:
--   Definitions and structural lemmas for Theta Rank Submodule Chain Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRankSubmoduleChainBounded.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_fa.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank GlobalTheory.SmGL
namespace GlobalTheory.ThetaGLLayer
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
end GlobalTheory.ThetaGLLayer
namespace GlobalTheory.ThetaGLLayer
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
end GlobalTheory.ThetaGLLayer


