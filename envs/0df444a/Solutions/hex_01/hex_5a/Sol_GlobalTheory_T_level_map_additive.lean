-- Prove2me | solution 1 for GlobalTheory.T.level_map_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:28:26.743244+00:00
-- url     : https://prove2.me/submissions/d7fe4611-bf8e-41e4-8fd7-9b42b799f173

import Mathlib
import Definitions.hex_38.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapAdditive
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_d5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapAdditiveStatement
import Theorems.hex_fa.hex_6f.Thm_GlobalTheory_SUCong_levMap_mul_of_goodRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → 1 ≤ k → ∀ (g h : GL n A), g ∈ congSU S σ H ϖ k → h ∈ congSU S σ H ϖ k → levMap S ϖ k ((g * h : GL n A) : Matrix n n A) = levMap S ϖ k (g : Matrix n n A) + levMap S ϖ k (h : Matrix n n A) := by
  first | exact @GlobalTheory.SUCong.levMap_mul_of_goodRing | exact GlobalTheory.SUCong.levMap_mul_of_goodRing | (intros; apply GlobalTheory.SUCong.levMap_mul_of_goodRing <;> assumption)
end _root_.GlobalTheory.T
