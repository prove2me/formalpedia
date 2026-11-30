-- Prove2me | solution 1 for GlobalTheory.SUCong.LevMem.intM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:13:52.974602+00:00
-- url     : https://prove2.me/submissions/1afd3e17-819e-4f8f-9c6c-2527b626813d

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevMem
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.SUCong.LevMem
theorem _root_.solution (S : Subring A) {M N : Matrix n n A} (hM : ∀ i j, M i j ∈ S)
    (hN : ∀ i j, N i j ∈ S) : ∀ i j, (M * N) i j ∈ S := fun i j => by
  rw [mul_apply]; exact Subring.sum_mem _ fun l _ => mul_mem (hM i l) (hN l j)
end GlobalTheory.SUCong.LevMem
