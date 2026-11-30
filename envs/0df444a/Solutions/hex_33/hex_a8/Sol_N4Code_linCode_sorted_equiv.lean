-- Prove2me | solution 1 for N4Code.linCode_sorted_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:49.220283+00:00
-- url     : https://prove2.me/submissions/95082698-f534-452b-a754-e491a0706700

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_55.hex_be.Thm_N4Code_linCode_swap23_equiv
import Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    ∃ A B C : ℕ, ∃ hsumABC : A + B + C = n,
      C ≤ B ∧ B ≤ A ∧
      Equivalent (linCode a b c hsum) (linCode A B C hsumABC) ∧
        max A (max B C) - min A (min B C) = max a (max b c) - min a (min b c) := by
  have hcases : (c ≤ b ∧ b ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (b ≤ c ∧ c ≤ a) ∨
      (b ≤ a ∧ a ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (a ≤ b ∧ b ≤ c) := by omega
  rcases hcases with h1 | h1 | h1 | h1 | h1 | h1
  · refine ⟨a, b, c, hsum, h1.1, h1.2, ?_, ?_⟩
    · exact equivalent_refl (linCode a b c hsum)
    · have hca : c ≤ a := by omega
      simp [h1.1, h1.2, hca]
  · -- (a,b,c) → sorted (b,a,c)
    have hsum_acb : a + c + b = n := by omega
    have hsum_bca : b + c + a = n := by omega
    have hsum_bac : b + a + c = n := by omega
    refine ⟨b, a, c, hsum_bac, h1.1, h1.2, ?_, ?_⟩
    · have e0 : Equivalent (linCode a b c hsum) (linCode a c b hsum_acb) :=
        linCode_swap23_equiv hsum hsum_acb
      have e1 : Equivalent (linCode a c b hsum_acb) (linCode b c a hsum_bca) :=
        linCode_swap13_equiv hsum_acb hsum_bca
      have e2 : Equivalent (linCode b c a hsum_bca) (linCode b a c hsum_bac) :=
        linCode_swap23_equiv hsum_bca hsum_bac
      exact equivalent_trans (equivalent_trans e0 e1) e2
    · have hbc : c ≤ b := by omega
      simp [h1.1, h1.2, hbc]
  · -- (a,b,c) → sorted (a,c,b)
    have hsum_acb : a + c + b = n := by omega
    refine ⟨a, c, b, hsum_acb, h1.1, h1.2, ?_, ?_⟩
    · exact linCode_swap23_equiv hsum hsum_acb
    · have hba : b ≤ a := by omega
      simp [h1.1, h1.2, hba]
  · -- (a,b,c) → sorted (c,a,b)
    have hsum_cba : c + b + a = n := by omega
    have hsum_cab : c + a + b = n := by omega
    refine ⟨c, a, b, hsum_cab, h1.1, h1.2, ?_, ?_⟩
    · have e0 : Equivalent (linCode a b c hsum) (linCode c b a hsum_cba) :=
        linCode_swap13_equiv hsum hsum_cba
      have e1 : Equivalent (linCode c b a hsum_cba) (linCode c a b hsum_cab) :=
        linCode_swap23_equiv hsum_cba hsum_cab
      exact equivalent_trans e0 e1
    · have hbc : b ≤ c := by omega
      simp [h1.1, h1.2, hbc]
  · -- (a,b,c) → sorted (b,c,a)
    have hsum_acb : a + c + b = n := by omega
    have hsum_bca : b + c + a = n := by omega
    refine ⟨b, c, a, hsum_bca, h1.1, h1.2, ?_, ?_⟩
    · have e0 : Equivalent (linCode a b c hsum) (linCode a c b hsum_acb) :=
        linCode_swap23_equiv hsum hsum_acb
      have e1 : Equivalent (linCode a c b hsum_acb) (linCode b c a hsum_bca) :=
        linCode_swap13_equiv hsum_acb hsum_bca
      exact equivalent_trans e0 e1
    · have hab : a ≤ b := by omega
      simp [h1.1, h1.2, hab]
  · -- (a,b,c) → sorted (c,b,a)
    have hsum_cba : c + b + a = n := by omega
    refine ⟨c, b, a, hsum_cba, h1.1, h1.2, ?_, ?_⟩
    · exact linCode_swap13_equiv hsum hsum_cba
    · have hac : a ≤ c := by omega
      simp [h1.1, h1.2, hac]
end N4Code
