-- Prove2me | solution 1 for Cycbp.PP_of_inSig
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:04:09.381196+00:00
-- url     : https://prove2.me/submissions/7d7b2801-cd07-42d4-a110-a9939a2a603e

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_3f.hex_1d.Thm_Cycbp_S2_of_group
import Theorems.hex_63.hex_88.Thm_Cycbp_block_sum
import Theorems.hex_fc.hex_09.Thm_Cycbp_block_small
import Theorems.hex_cd.hex_b7.Thm_Cycbp_distribute

namespace Cycbp

open SimpleGraph

/-- `a(k−2) + c·k < b²` when `a + c ≤ b − 1`. -/
theorem group_lt {k a c : ℕ} (hk5 : 5 ≤ k) (hac : a + c ≤ k - 2) :
    a * (k - 2) + c * k < (k - 1) ^ 2 := by
  have h3 : a * (k - 2) + c * k ≤ (k - 2) * k := by
    calc a * (k - 2) + c * k ≤ a * k + c * k := by
          have := Nat.mul_le_mul_left a (show k - 2 ≤ k by omega); omega
      _ = (a + c) * k := by ring
      _ ≤ (k - 2) * k := Nat.mul_le_mul_right _ hac
  have h4 : (k - 2) * k < (k - 1) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    nlinarith
  omega

end Cycbp

open Cycbp
open SimpleGraph

/-- **Theorem "paths, every round", sufficiency.** -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by
  set T := (k - 1) ^ (i - 2) with hT
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbi : (k - 1) ^ i = (k - 1) ^ 2 * T := by rw [hT, ← pow_add]; congr 1; omega
  by_cases hsmall : y.val - x.val ≤ 2 * (k - 1) * T
  · exact block_small hk5 hodd hn i hi x y hxy hsmall
  -- the deficit X = b^i − d = α(k−2) + βk, in ℕ
  obtain ⟨α, β, hαβ⟩ := hX
  obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
  have hX : (k - 1) ^ i = d + (α * (k - 2) + β * k) := by
    have : (((k - 1) ^ i : ℕ) : ℤ) = ((d + (α * (k - 2) + β * k) : ℕ) : ℤ) := by
      push_cast [hk1, hk2, hdd, show x.val ≤ y.val by omega]
      linarith
    exact_mod_cast this
  -- α + β ≤ T(b − 1): (α+β)(k−2) ≤ X < T·b·(b−2) < T(b−1)²
  have h3 : 2 * (k - 1) * T < d := by omega
  have hcount : α + β ≤ T * (k - 2) := by
    by_contra hc
    push Not at hc
    rw [hbi] at hX
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    simp only [show j + 5 - 2 = j + 3 by omega, show j + 5 - 1 = j + 4 by omega] at hX hc h3
    have h1 : T * (j + 3) * (j + 3) < (α + β) * (j + 3) := Nat.mul_lt_mul_of_pos_right hc (by omega)
    have h2 : (α + β) * (j + 3) ≤ α * (j + 3) + β * (j + 5) := by nlinarith
    nlinarith
  obtain ⟨a, c, hac, hsa, hsc⟩ := distribute (k - 2) T α β hcount
  have hgl := fun j (hj : j < T) => group_lt hk5 (a := a j) (c := c j) (hac j hj)
  refine block_sum hk5 hodd hn i hi x y (fun j => (k - 1) ^ 2 - (a j * (k - 2) + c j * k))
    (fun j hj => S2_of_group hk5 (hac j hj) (by have := hgl j hj; omega)) ?_
  -- the T elements sum to T·b² − X = d
  have hsum : ∑ j ∈ Finset.range T, ((k - 1) ^ 2 - (a j * (k - 2) + c j * k)) +
      (α * (k - 2) + β * k) = T * (k - 1) ^ 2 := by
    rw [← hsa, ← hsc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j hj => by
        have := hgl j (Finset.mem_range.mp hj)
        show (k - 1) ^ 2 - (a j * (k - 2) + c j * k) + (a j * (k - 2) + c j * k) = (k - 1) ^ 2
        omega), Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hbi, mul_comm] at hX
  rw [← hT]
  omega
