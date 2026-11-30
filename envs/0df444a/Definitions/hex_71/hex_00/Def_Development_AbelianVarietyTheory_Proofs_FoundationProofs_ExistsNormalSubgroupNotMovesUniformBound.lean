-- Prove2me | Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:04:28.70804+00:00
-- url     : https://prove2.me/theorems/71006698-e945-5d87-b1b6-4452f97c2cd6
-- title:
--   Exists Normal Subgroup Not Moves Uniform Bound
-- statement:
--   Definitions and structural lemmas for Exists Normal Subgroup Not Moves Uniform Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBound.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
namespace GlobalTheory.AlmostEt
variable {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]
theorem not_moves_top_iff (v : Valuation L ℝ≥0) (σ : G) :
    ¬ Moves v ⊤ σ ↔ ∃ r : ℝ≥0, r < 1 ∧ ∀ x : L, v x ≤ 1 → v (σ • x - x) ≤ r := by
  unfold Moves
  push_neg
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun x hx => h x (Subfield.mem_top x) hx⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun x _ hx => h x hx⟩
def smallSubgroup (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x) : Subgroup G where
  carrier := {σ | ¬ Moves v ⊤ σ}
  one_mem' := by
    show ¬ Moves v ⊤ (1 : G)
    rw [not_moves_top_iff]
    exact ⟨0, zero_lt_one, fun x _ => by simp⟩
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_setOf_eq, not_moves_top_iff] at hσ hτ ⊢
    obtain ⟨r, hr, h1⟩ := hσ
    obtain ⟨s, hs, h2⟩ := hτ
    refine ⟨max r s, max_lt hr hs, fun x hx => ?_⟩
    have hτx : v (τ • x) ≤ 1 := by rw [hv]; exact hx
    have e : (σ * τ) • x - x = (σ • (τ • x) - τ • x) + (τ • x - x) := by
      rw [mul_smul]; ring
    rw [e]
    exact (v.map_add _ _).trans (max_le_max (h1 _ hτx) (h2 _ hx))
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_setOf_eq, not_moves_top_iff] at hσ ⊢
    obtain ⟨r, hr, h1⟩ := hσ
    refine ⟨r, hr, fun x hx => ?_⟩
    have hy : v (σ⁻¹ • x) ≤ 1 := by rw [hv]; exact hx
    have e : σ⁻¹ • x - x = -(σ • (σ⁻¹ • x) - σ⁻¹ • x) := by
      rw [smul_inv_smul]; ring
    rw [e, Valuation.map_neg]
    exact h1 _ hy
end GlobalTheory.AlmostEt


