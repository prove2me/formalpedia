-- Prove2me | solution 1 for SubtractionSolitonCore.phase3_redundant_c_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:53:52.39594+00:00
-- url     : https://prove2.me/submissions/819f25f1-435a-418a-9f87-b87ebe71cc8d

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_06.hex_8a.Thm_SubtractionSolitonCore_mex3_redundant_option
import Theorems.hex_0c.hex_ad.Thm_SubtractionSolitonCore_mex3_shadow_invariant
import Theorems.hex_1a.hex_92.Thm_SubtractionSolitonCore_sg2Even_add_mul
import Theorems.hex_71.hex_02.Thm_SubtractionSolitonCore_sg2Even_step

open SubtractionSolitonCore

theorem solution (k c : Nat) (hk : 1 ≤ k) (hc_gt : 2 * k < c)
    (hc_mod : c % (2 * k + 1) = 1 ∨ c % (2 * k + 1) = 2 * k) :
    ∀ n : Nat, sg3 (2 * k) c n = sg2Even k n := by
  have hb1 : 1 ≤ 2 * k := by omega
  have hc1 : 1 ≤ c := by omega
  have hall : ∀ N m : Nat, m ≤ N → sg3 (2 * k) c m = sg2Even k m := by
    intro N
    induction N with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      have h0ne : (0 : Nat) ≠ 2 * k := by omega
      unfold sg3 sg2Even
      simp [h0ne]
    | succ N ih =>
      intro m hm
      by_cases hle : m ≤ N
      · exact ih m hle
      · have hmeq : m = N + 1 := by omega
        subst hmeq
        unfold sg3
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        have hn1 : 1 ≤ N + 1 := by omega
        have hih1 : sg3 (2 * k) c (N + 1 - 1) = sg2Even k (N + 1 - 1) := ih (N + 1 - 1) (by omega)
        rw [hih1]
        have h2eq : (if 1 ≤ 2 * k ∧ 2 * k ≤ N + 1 then sg3 (2 * k) c (N + 1 - 2 * k) else 99) =
                    (if 2 * k ≤ N + 1 then sg2Even k (N + 1 - 2 * k) else 99) := by
          by_cases hbn : 2 * k ≤ N + 1
          · simp only [hb1, hbn, and_self, ite_true]
            exact ih (N + 1 - 2 * k) (by omega)
          · simp only [hbn, and_false, ite_false]
        rw [h2eq]
        by_cases hcn : c ≤ N + 1
        · have hc_both : 1 ≤ c ∧ c ≤ N + 1 := ⟨hc1, hcn⟩
          simp only [hc_both, and_self, ite_true]
          have hih3 : sg3 (2 * k) c (N + 1 - c) = sg2Even k (N + 1 - c) := ih (N + 1 - c) (by omega)
          rw [hih3]
          have hbn : 2 * k ≤ N + 1 := by omega
          simp only [hbn, ite_true]
          have hred : sg2Even k (N + 1 - c) = sg2Even k (N + 1 - 1) ∨
                      sg2Even k (N + 1 - c) = sg2Even k (N + 1 - 2 * k) := by
            have hdiv : c = (c / (2 * k + 1)) * (2 * k + 1) + c % (2 * k + 1) := by
              have := (Nat.div_add_mod c (2 * k + 1)).symm
              rw [Nat.mul_comm] at this
              exact this
            rcases hc_mod with hm1 | hm2k
            · left
              have heq : (N + 1 - c) + (c / (2 * k + 1)) * (2 * k + 1) = N + 1 - 1 := by omega
              rw [← sg2Even_add_mul k (N + 1 - c) (c / (2 * k + 1)), heq]
            · right
              have heq : (N + 1 - c) + (c / (2 * k + 1)) * (2 * k + 1) = N + 1 - 2 * k := by omega
              rw [← sg2Even_add_mul k (N + 1 - c) (c / (2 * k + 1)), heq]
          rw [mex3_redundant_option _ _ _ hred]
          have hst := sg2Even_step k (N + 1) hk hn1
          simp only [hbn, ite_true] at hst
          exact hst.symm
        · have hnc_both : ¬(1 ≤ c ∧ c ≤ N + 1) := fun h => hcn h.2
          simp only [hnc_both, ite_false]
          have hle2 : ∀ x y, mex2 x y ≤ 2 := by
            intro x y
            unfold mex2
            split
            · omega
            · split
              · omega
              · omega
          have hne99 : (99 : Nat) ≠ mex2 (sg2Even k (N + 1 - 1))
              (if 2 * k ≤ N + 1 then sg2Even k (N + 1 - 2 * k) else 99) := by
            have := hle2 (sg2Even k (N + 1 - 1)) (if 2 * k ≤ N + 1 then sg2Even k (N + 1 - 2 * k) else 99)
            omega
          rw [mex3_shadow_invariant _ _ 99 hne99]
          exact (sg2Even_step k (N + 1) hk hn1).symm
  intro n
  exact hall n n (Nat.le_refl n)
