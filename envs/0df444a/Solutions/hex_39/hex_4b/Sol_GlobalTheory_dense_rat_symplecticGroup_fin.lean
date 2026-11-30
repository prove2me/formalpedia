-- Prove2me | solution 1 for GlobalTheory.dense_rat_symplecticGroup_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:24.474157+00:00
-- url     : https://prove2.me/submissions/4869d81d-bc9e-4d14-8a44-ddc90ef0d812

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Theorems.hex_82.hex_a1.Thm_GlobalTheory_dense_rat_symplecticGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ g : ℕ, Dense {γ : Matrix.symplecticGroup (Fin g) ℝ |
    ∀ i j, ∃ q : ℚ, (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j = q} :=
  fun _ => dense_rat_symplecticGroup
end GlobalTheory
