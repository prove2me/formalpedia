-- Prove2me | solution 1 for ChoresWMMS.d_le_L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:55:53.461072+00:00
-- url     : https://prove2.me/submissions/ec7ad897-995d-4a2d-816c-6506b1e49e0a

import Theorems.hex_2c.hex_7e.Thm_ChoresWMMS_claim_1

namespace ChoresWMMS
namespace DL

open Finset

theorem groupWeight_nonneg {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (q : ℕ) :
    0 ≤ groupWeight I q := by
  unfold groupWeight
  split_ifs with h
  · have hmem := Finset.orderEmbOfFin_mem (weightValues I) rfl
      ⟨numGroups I - q, by have := h.1; have := h.2; simp only [numGroups] at *; omega⟩
    unfold weightValues at hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
    unfold weightValues
    rw [← ha]; exact (hv.1 a).le
  · exact le_refl 0

end DL
end ChoresWMMS

open ChoresWMMS ChoresWMMS.DL Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) :
    (∀ a : Fin n, (lastAbove I a (groupWeight I r) : ℝ) ≤ threshold I r) ∧
    ∀ del : ℕ → Fin n, (lastExpensive I del r : ℝ) ≤ threshold I r := by
  have hv : I.Valid := hI.1
  have hL0 : 0 ≤ threshold I r := by
    unfold threshold
    apply div_nonneg _ (groupWeight_nonneg I hv r)
    apply Finset.sum_nonneg
    intro j _
    unfold groupTotal
    exact mul_nonneg (Nat.cast_nonneg _) (groupWeight_nonneg I hv j)
  have key : ∀ a : Fin n, (lastAbove I a (groupWeight I r) : ℝ) ≤ threshold I r := by
    intro a
    unfold lastAbove
    set F := univ.filter fun e : Fin m => groupWeight I r < I.v a e
    rcases F.eq_empty_or_nonempty with hF | hF
    · rw [hF, Finset.sup_empty]; simpa using hL0
    · obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup F hF (fun e => e.val + 1)
      rw [hsup]
      simp only [F, mem_filter, mem_univ, true_and] at he
      by_contra hc
      push Not at hc
      have := claim_1 I hI a e r hr1 hrk hc
      linarith
  exact ⟨key, fun del => key (del r)⟩
