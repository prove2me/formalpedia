-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspDecay.exists_bound_of_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:03.703028+00:00
-- url     : https://prove2.me/submissions/1d11e364-ce67-4c9f-8dff-d5b1a9d6b4a0

import Mathlib
import Definitions.hex_76.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBoundOfIsBigO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Asymptotics CongruenceSubgroup ModularFormClass
open scoped Real MatrixGroups Modular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspDecay
namespace GlobalTheory.CompanionTheory.CuspDecay
theorem _root_.solution {a : ℕ → ℂ} {e : ℝ}
    (h : a =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ e := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hC
  refine ⟨|C| + ∑ m ∈ Finset.range n₀, ‖a m‖ / (m : ℝ) ^ e, fun n hn ↦ ?_⟩
  have hpos : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos (by exact_mod_cast hn) e
  have hS : ∀ m ∈ Finset.range n₀, 0 ≤ ‖a m‖ / (m : ℝ) ^ e := fun m _ ↦
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg m) e)
  have hS0 := Finset.sum_nonneg hS
  rcases lt_or_ge n n₀ with h1 | h1
  · have h2 := Finset.single_le_sum hS (Finset.mem_range.mpr h1)
    have h3 : ‖a n‖ = ‖a n‖ / (n : ℝ) ^ e * (n : ℝ) ^ e := by field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hpos.le
  · have h2 := hn₀ n h1
    rw [Real.norm_of_nonneg hpos.le] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    linarith [le_abs_self C]
end GlobalTheory.CompanionTheory.CuspDecay
