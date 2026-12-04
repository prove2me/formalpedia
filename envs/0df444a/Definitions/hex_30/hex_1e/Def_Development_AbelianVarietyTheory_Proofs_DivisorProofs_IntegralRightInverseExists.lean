-- Prove2me | Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:22:43.892721+00:00
-- url     : https://prove2.me/theorems/301e2941-8179-5fb2-a506-dd6ae464073f
-- title:
--   Integral Right Inverse Exists
-- statement:
--   Definitions and structural lemmas for Integral Right Inverse Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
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
namespace GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def Bdd {A B : Type} (c : ValueGroupWithZero k) (X : Matrix A B k) : Prop := ∀ i j, valuation k (X i j) ≤ c
end GlobalTheory.NormalCore.Normalize


