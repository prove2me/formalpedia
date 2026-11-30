-- Prove2me | solution 1 for GlobalTheory.realDotC_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:55.703816+00:00
-- url     : https://prove2.me/submissions/0f8a7eaf-c180-4ad6-9ae8-eac6a429c527

import Mathlib
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution {g : ℕ} (u : Fin g → ℂ) (h : realDotC u u = 0) : u = 0 := by
  unfold realDotC at h
  have hn : ∀ k ∈ Finset.univ, 0 ≤ (u k).re * (u k).re + (u k).im * (u k).im :=
    fun k _ => by nlinarith [sq_nonneg (u k).re, sq_nonneg (u k).im]
  rw [Finset.sum_eq_zero_iff_of_nonneg hn] at h
  funext k
  have hk := h k (Finset.mem_univ _)
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (u k).re, sq_nonneg (u k).im]
end GlobalTheory
