-- Prove2me | solution 1 for N4Code.classI_descend_to_count1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:13:18.966726+00:00
-- url     : https://prove2.me/submissions/1e217673-ceb9-431c-86b4-596b62e74c27

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_a6.hex_44.Thm_N4Code_classI_descend_one
import Theorems.hex_9e.hex_c8.Thm_N4Code_universalBetter_refl
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 → ∀ t : Fin n, C t = col1 →
      UniversalBetter (replaceColumn C t (argminType C)) C)
    {C : Code n} (h : ClassI C) :
    ∃ Ck : Code n, ClassI Ck ∧ count Ck 1 = 1 ∧ UniversalBetter Ck C := by
  have hind : ∀ m : ℕ, ∀ C : Code n, ClassI C → count C 1 = m →
      ∃ Ck : Code n, ClassI Ck ∧ count Ck 1 = 1 ∧ UniversalBetter Ck C := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih C hC hm
    by_cases h1 : count C 1 = 1
    · exact ⟨C, hC, h1, universalBetter_refl C⟩
    · have hge3 : 3 ≤ count C 1 := by
        rcases hC.1 with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · have : count C 1 = 1 := by rw [hk, hk0]; norm_num
          omega
        · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
          omega
      rcases classI_descend_one hn hcond hC hge3 with ⟨C2, hC2, hc2, hb2⟩
      have hlt : count C2 1 < m := by
        rw [hc2]
        omega
      rcases ih (count C2 1) hlt C2 hC2 rfl with ⟨Ck, hCk, h1k, hbk⟩
      exact ⟨Ck, hCk, h1k, universalBetter_trans hbk hb2⟩
  exact hind (count C 1) C h rfl
end N4Code
