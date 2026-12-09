-- Prove2me | solution 1 for Cycbp.EvPath.PP_of_inSig_e
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:44:38.832287+00:00
-- url     : https://prove2.me/submissions/be4a3bb8-f994-4ef6-a0fb-376624bff558

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_cd.hex_b7.Thm_Cycbp_distribute
import Theorems.hex_1f.hex_b6.Thm_Cycbp_EvPath_block_sum_e
import Theorems.hex_6e.hex_91.Thm_Cycbp_EvPath_block_small_e

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem S2_of_group_e {k e a c : ℕ} (hk : 4 ≤ k) (hac : a + c ≤ k - 2)
    (he : e + a * (k - 2) + c * k = (k - 1) ^ 2) : S2 k e := by
  refine ⟨k - 1 - a - c, a, c, by omega, ?_, ?_⟩
  · have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
    have hs : ((k - 1 - a - c : ℕ) : ℤ) = (k : ℤ) - 1 - a - c := by
      omega
    have he' : (e : ℤ) + a * ((k : ℤ) - 2) + c * k = ((k : ℤ) - 1) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) he
      push_cast [hk2, hk1] at this
      linarith
    zify [show a + c ≤ k - 1 by omega, show a ≤ k - 1 by omega, show 1 ≤ k by omega] at hs ⊢
    rw [hs]
    linear_combination he'
  · by_contra h0
    have h0' : e = 0 := by omega
    subst h0'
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

theorem group_lt_e {k a c : ℕ} (hk : 4 ≤ k) (hac : a + c ≤ k - 2) :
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

theorem b_odd {k : ℕ} (hk : 4 ≤ k) (heven : Even k) (j : ℕ) : (k - 1) ^ j % 2 = 1 := by
  have h : Odd (k - 1) := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r - 1, by omega⟩
  exact Nat.odd_iff.mp (h.pow)

end EvPath

end Cycbp

namespace Cycbp.EvPath
end Cycbp.EvPath
open Cycbp Cycbp.EvPath
open SimpleGraph

/-- The even analogue of `PP_of_inSig`, for `i ≥ 2`. -/
theorem solution {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by
  set T := (k - 1) ^ (i - 2) with hT
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbi : (k - 1) ^ i = (k - 1) ^ 2 * T := by rw [hT, ← pow_add]; congr 1; omega
  obtain ⟨α, β, hαβ⟩ := hX
  obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
  have hX : (k - 1) ^ i = d + (α * (k - 2) + β * k) := by
    have : (((k - 1) ^ i : ℕ) : ℤ) = ((d + (α * (k - 2) + β * k) : ℕ) : ℤ) := by
      push_cast [hk1, hk2, hdd, show x.val ≤ y.val by omega]
      linarith
    exact_mod_cast this
  have hXeven : (α * (k - 2) + β * k) % 2 = 0 := by
    have h2 : Even (k - 2) := by obtain ⟨r, hr⟩ := heven; exact ⟨r - 1, by omega⟩
    exact Nat.even_iff.mp ((h2.mul_left α).add (heven.mul_left β))
  have hpodd := b_odd hk heven i
  have hdodd : d % 2 = 1 := by omega
  by_cases hsmall : y.val - x.val ≤ (2 * (k - 1) + 1) * T
  · exact block_small_e hk heven hn i hi x y hxy (by omega) hsmall
  have h3 : 2 * (k - 1) * T < d := by
    have : 2 * (k - 1) * T ≤ (2 * (k - 1) + 1) * T := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcount : α + β ≤ T * (k - 2) := by
    by_contra hc
    push Not at hc
    rw [hbi] at hX
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    simp only [show j + 4 - 2 = j + 2 by omega, show j + 4 - 1 = j + 3 by omega] at hX hc h3
    have h1 : T * (j + 2) * (j + 2) < (α + β) * (j + 2) :=
      Nat.mul_lt_mul_of_pos_right hc (by omega)
    have h2 : (α + β) * (j + 2) ≤ α * (j + 2) + β * (j + 4) := by nlinarith
    nlinarith
  obtain ⟨a, c, hac, hsa, hsc⟩ := distribute (k - 2) T α β hcount
  have hgl := fun j (hj : j < T) => group_lt_e hk (a := a j) (c := c j) (hac j hj)
  refine block_sum_e hk hn i hi x y (fun j => (k - 1) ^ 2 - (a j * (k - 2) + c j * k))
    (fun j hj => S2_of_group_e hk (hac j hj) (by have := hgl j hj; omega)) ?_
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
