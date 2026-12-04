-- Prove2me | Definitions.hex_a6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:22:45.748321+00:00
-- url     : https://prove2.me/theorems/a6504d87-8076-5923-a73d-72c570e4308f
-- title:
--   Unipotent Box Moved By Gl
-- statement:
--   Definitions and structural lemmas for Unipotent Box Moved By Gl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
namespace GlobalTheory.NormalCore.ColumnMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def rowMat {d : ℕ} (j₀ : Fin d) (b : Fin d → k) : Matrix (Fin d) (Fin d) k :=
  Matrix.of fun j' j => if j' = j₀ then b j else 0
end GlobalTheory.NormalCore.ColumnMove


