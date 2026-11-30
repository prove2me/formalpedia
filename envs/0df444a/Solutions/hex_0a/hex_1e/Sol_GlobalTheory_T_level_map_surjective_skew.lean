-- Prove2me | solution 1 for GlobalTheory.T.level_map_surjective_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:08.100288+00:00
-- url     : https://prove2.me/submissions/3b76a0fd-3e88-4636-b39e-1ab6a8f6307f

import Mathlib
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkewStatement
import Theorems.hex_ca.hex_d4.Thm_GlobalTheory_SUCong_levSurj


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
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → 1 ≤ k → ∀ Y : Matrix n n (Res S ϖ), Y ∈ skewTr S σ H ϖ → ∃ g ∈ congSU S σ H ϖ k, levMap S ϖ k (g : Matrix n n A) = Y := by
  first | exact @GlobalTheory.SUCong.levSurj | exact GlobalTheory.SUCong.levSurj | (intros; apply GlobalTheory.SUCong.levSurj <;> assumption)
end _root_.GlobalTheory.T
