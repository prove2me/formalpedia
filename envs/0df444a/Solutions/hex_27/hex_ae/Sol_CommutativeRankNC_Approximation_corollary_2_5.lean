-- Prove2me | solution 1 for CommutativeRankNC.Approximation.corollary_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:09.270146+00:00
-- url     : https://prove2.me/submissions/2906ac34-cfbb-49ad-b1d9-82057f46a6f0

import Theorems.hex_45.hex_97.Thm_CommutativeRankNC_Approximation_Aux_corollary_2_5_circuit
import Theorems.hex_c7.hex_de.Thm_CommutativeRankNC_Approximation_Aux_SIG_signWeight_unbiased
namespace CommutativeRankNC.Approximation
theorem c25_card_lt (m : ℕ) (hm : 2 ≤ m) : fieldCard m < 2 * m := by
  unfold fieldCard fieldDegree
  rw [max_eq_right hm]
  have h1 : 1 ≤ Nat.clog 2 m := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) hm)
  have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < m by omega)
  have h3 : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
    rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h1).symm
  omega
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (t : ℕ) (ht : 0 < t) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, 2 ≤ m →
        (signSupport m t).card ≤ fieldCard m ^ t ∧
        fieldCard m ^ t < (2*m) ^ t ∧
        TWiseUnbiased t (signWeight m t) ∧
        booleanEval (F m) (List.replicate m true) = signTableCode m t := by
  obtain ⟨F, hF, hc⟩ := Aux.corollary_2_5_circuit t
  refine ⟨F, hF, fun m hm => ⟨?_, ?_, Aux.SIG_signWeight_unbiased m t ht, hc m⟩⟩
  · unfold signSupport
    refine le_trans (List.toFinset_card_le _) ?_
    simp [signList, seedCard]
  · exact Nat.pow_lt_pow_left (c25_card_lt m hm) (by omega)
