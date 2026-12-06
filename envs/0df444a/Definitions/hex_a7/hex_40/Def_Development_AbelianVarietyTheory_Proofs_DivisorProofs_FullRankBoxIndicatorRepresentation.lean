-- Prove2me | Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:11:40.784199+00:00
-- url     : https://prove2.me/theorems/a740ed34-5cf6-5e17-a17b-49b2e0094115
-- title:
--   Full Rank Box Indicator Representation
-- statement:
--   Definitions and structural lemmas for Full Rank Box Indicator Representation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecomposition
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
namespace GlobalTheory.RankChart.Extend
open ValuativeRel GlobalTheory.LocMod.Inhab
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {R T D : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
end GlobalTheory.RankChart.Extend
namespace GlobalTheory.RankChart.Extend
open ValuativeRel GlobalTheory.LocMod.Inhab
end GlobalTheory.RankChart.Extend


