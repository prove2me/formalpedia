-- Prove2me | solution 1 for GlobalTheory.ScaleBoxPre.val_unit_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:02:48.377487+00:00
-- url     : https://prove2.me/submissions/4b701e90-eca5-4a68-8aa0-e205c011c4c5

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransform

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
open GlobalTheory GlobalTheory.ScaleBoxPre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ScaleBoxPre
theorem _root_.solution (ϖ : kˣ) (m : ℕ) : valuation k ((ϖ ^ m : kˣ) : k) = valuation k (ϖ : k) ^ m := by
  rw [Units.val_pow_eq_pow_val, map_pow]
end GlobalTheory.ScaleBoxPre
