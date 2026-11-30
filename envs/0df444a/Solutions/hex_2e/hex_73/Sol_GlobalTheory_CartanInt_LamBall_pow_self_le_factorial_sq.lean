-- Prove2me | solution 1 for GlobalTheory.CartanInt.LamBall.pow_self_le_factorial_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:42:11.387126+00:00
-- url     : https://prove2.me/submissions/dc56098a-c1ad-43ee-b749-bb1a5426b144

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.LamBall
open Formalism.BasicNotions Matrix MeasureTheory
namespace GlobalTheory.CartanInt.LamBall
theorem _root_.solution (n : ℕ) : n ^ n ≤ n.factorial ^ 2 := by
  have h1 : ∏ k ∈ Finset.range n, (k + 1) = n.factorial := Finset.prod_range_add_one_eq_factorial n
  have h2 : ∏ k ∈ Finset.range n, (n - k) = n.factorial := by
    calc ∏ k ∈ Finset.range n, (n - k) = ∏ k ∈ Finset.range n, ((n - 1 - k) + 1) :=
          Finset.prod_congr rfl fun k hk => by have := Finset.mem_range.1 hk; omega
      _ = ∏ k ∈ Finset.range n, (k + 1) := Finset.prod_range_reflect (fun k => k + 1) n
      _ = n.factorial := h1
  calc n ^ n = ∏ _k ∈ Finset.range n, n := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range n, ((k + 1) * (n - k)) := by
        apply Finset.prod_le_prod'
        intro k hk
        have hk := Finset.mem_range.1 hk
        obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
        have hn : n = k + m + 1 := by omega
        rw [hm, hn]
        nlinarith
    _ = n.factorial ^ 2 := by rw [Finset.prod_mul_distrib, h1, h2, sq]
end GlobalTheory.CartanInt.LamBall
