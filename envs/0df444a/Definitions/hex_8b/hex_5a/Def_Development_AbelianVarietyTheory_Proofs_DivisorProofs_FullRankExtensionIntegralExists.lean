-- Prove2me | Definitions.hex_8b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankExtensionIntegralExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankExtensionIntegralExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:20:36.916237+00:00
-- url     : https://prove2.me/theorems/8b5a90bb-6a63-5ff8-8b55-2f469b94da80
-- title:
--   Full Rank Extension Integral Exists
-- statement:
--   Definitions and structural lemmas for Full Rank Extension Integral Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRankGe
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_4b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBicharPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
open scoped Topology
noncomputable section
namespace GlobalTheory.FullRankCoinv
variable {k : Type} [Field k]
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.FullRankCoinv
namespace GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.FullRankCoinv


