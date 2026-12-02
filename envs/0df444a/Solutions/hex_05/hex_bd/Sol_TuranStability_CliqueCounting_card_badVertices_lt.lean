-- Prove2me | solution 1 for TuranStability.CliqueCounting.card_badVertices_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:46:52.921205+00:00
-- url     : https://prove2.me/submissions/56b77f7a-7428-438d-896e-34c294bca743

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution {η d : ℝ} (hd : 0 < d) {S T : Finset α} (hT : η * #T ≤ #T)
    (h : ∀ A ⊆ S, η * #S ≤ #A → η * #T ≤ #T → d ≤ G.edgeDensity A T) :
    (#{x ∈ S | (#{y ∈ T | G.Adj x y} : ℝ) < d * #T} : ℝ) < η * #S := by
  classical
  by_contra! hle
  set B := {x ∈ S | (#{y ∈ T | G.Adj x y} : ℝ) < d * #T} with hB
  have h1 := h B (filter_subset _ _) hle hT
  rw [edgeDensity_def] at h1
  push_cast at h1
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · rw [hBe] at h1; simp at h1; linarith
  have hlt : (#(G.interedges B T) : ℝ) < #B * #T * d := by
    refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
      card_biUnion_le).trans_lt ?_
    simp_rw [Nat.cast_sum, card_map]
    calc ∑ x ∈ B, (#{y ∈ T | G.Adj x y} : ℝ) < ∑ x ∈ B, d * #T :=
          sum_lt_sum_of_nonempty hBne fun x hx => (mem_filter.1 hx).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hTpos : (0 : ℝ) < #T := by
    rcases Nat.eq_zero_or_pos #T with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (Nat.cast_nonneg _))
    · exact_mod_cast h0
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hBne.card_pos
  rw [le_div_iff₀ (by positivity)] at h1
  linarith
end CliqueCounting
