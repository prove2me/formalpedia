-- Prove2me | Definitions.hex_fe.hex_85.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FA
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_FA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:31:11.503081+00:00
-- url     : https://prove2.me/theorems/fe859284-b142-41a7-9c9f-d0d3d5ef4c53
-- title:
--   ENUM library FA: half-list sums as windowed dot products
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source. It shows that a sum over a window $[t_0,t_0+t_l)$ of the padded instance is a sum over $\{0,\dots,t_l-1\}$, and that the subset sum encoded by a ternary code $t_c$ on one block and a binary code $b_c$ on a disjoint block is the dot product of the instance with the corresponding coefficient vector $h$. These identities link the RAM key computation to the half-list sums of the source.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_7a.hex_a5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_C

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem sum_window (n t0 tl : ℕ) (h : t0 + tl ≤ n) (F : ℕ → ℤ) :
    ∑ i ∈ Finset.range n, (if t0 ≤ i ∧ i < t0 + tl then F (i - t0) else 0) =
      ∑ j ∈ Finset.range tl, F j := by
  rw [← Finset.sum_filter]
  have : (Finset.range n).filter (fun i => t0 ≤ i ∧ i < t0 + tl) = Finset.Ico t0 (t0 + tl) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp

theorem dot_hvec {n : ℕ} (t0 tl b0 bl tc bc : ℕ) (Z : Fin n → ℤ) (hdis : t0 + tl ≤ b0 ∨ b0 + bl ≤ t0)
    (h1 : t0 + tl ≤ n) (h2 : b0 + bl ≤ n) :
    dot (hvec n t0 tl b0 bl tc bc) Z =
      (∑ j ∈ Finset.range tl, val (dig 3 tc j) * zf Z (t0 + j)) +
        ∑ j ∈ Finset.range bl, val (dig 2 bc j) * zf Z (b0 + j) := by
  unfold dot hvec
  have hz : ∀ i : Fin n, Z i = zf Z i.val := fun i => by simp [zf]
  simp only [hz]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if t0 ≤ i ∧ i < t0 + tl then val (dig 3 tc (i - t0))
      else if b0 ≤ i ∧ i < b0 + bl then val (dig 2 bc (i - b0)) else 0) * zf Z i) n]
  · rw [← sum_window n t0 tl h1 (fun j => val (dig 3 tc j) * zf Z (t0 + j)),
      ← sum_window n b0 bl h2 (fun j => val (dig 2 bc j) * zf Z (b0 + j)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hT : t0 ≤ i ∧ i < t0 + tl
    · have hB : ¬ (b0 ≤ i ∧ i < b0 + bl) := by omega
      rw [if_pos hT, if_pos hT, if_neg hB, add_zero, show t0 + (i - t0) = i by omega]
    · rw [if_neg hT, if_neg hT, zero_add]
      by_cases hB : b0 ≤ i ∧ i < b0 + bl
      · rw [if_pos hB, if_pos hB, show b0 + (i - b0) = i by omega]
      · rw [if_neg hB, if_neg hB, zero_mul]

end VM
end SubsetSumPartialMatch.SubsetSum


