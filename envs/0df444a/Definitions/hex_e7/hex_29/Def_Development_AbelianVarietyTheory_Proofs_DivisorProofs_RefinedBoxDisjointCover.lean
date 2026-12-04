-- Prove2me | Definitions.hex_e7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:58:21.304118+00:00
-- url     : https://prove2.me/theorems/e729d147-e144-5c2e-b21f-b38de80d9920
-- title:
--   Refined Box Disjoint Cover
-- statement:
--   Definitions and structural lemmas for Refined Box Disjoint Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCover.lean

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
namespace GlobalTheory.NormalCore
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.NormalCore


