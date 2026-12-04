-- Prove2me | Definitions.hex_0c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankBoxFunctionStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankBoxFunctionStable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T21:03:12.292227+00:00
-- url     : https://prove2.me/theorems/0c5f9182-7c11-5674-bcd7-f2b582c3a847
-- title:
--   Low Rank Box Function Stable
-- statement:
--   Definitions and structural lemmas for Low Rank Box Function Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowRankBoxFunctionStable.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientIntegralRowReductionStatement
import Definitions.hex_5a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRankNormalFormStatement
import Definitions.hex_61.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseNormalizationStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionTwistedCoinvariantRankStatement
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.RankCoinv.Nbhd
section
variable {k : Type} [Field k] {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ] (v : Valuation k Γ)
variable {X Y W : Type} [Fintype Y]
end
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.RankCoinv.Nbhd
namespace GlobalTheory.RankCoinv.Nbhd
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
end GlobalTheory.RankCoinv.Nbhd


