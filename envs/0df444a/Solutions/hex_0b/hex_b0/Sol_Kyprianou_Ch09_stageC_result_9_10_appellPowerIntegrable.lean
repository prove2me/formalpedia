-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_appellPowerIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:38.536956+00:00
-- url     : https://prove2.me/submissions/6069e073-483c-4fb1-a848-8ea0f2b77440

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_9e.hex_45.Thm_Kyprianou_Ch09_stageC_result_9_10_monic

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ),
    Kyprianou.Ch09.B1.AppellPolynomialFamily P Y n Q →
    ∀ j : ℕ, 1 ≤ j → j ≤ n →
      Integrable (fun ω => (Y ω) ^ j) P := by
  intro Ω _ P _ Y n Q hQ
  have hpower : ∀ j : ℕ, j ≤ n → Integrable (fun ω => (Y ω) ^ j) P := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst j
        simpa only [pow_zero] using (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P)
      have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hm := Kyprianou.Ch09.stageC_result_9_10_monic j Q hQ.1
        (fun k hk => hQ.2.1 k (lt_of_lt_of_le hk hj)) hjpos
      have hcoeff : (Q j).coeff j = 1 := by
        simpa only [hm.2.1] using hm.1.coeff_natDegree
      have hlow : Integrable
          (fun ω => ∑ i ∈ Finset.range j, (Q j).coeff i * (Y ω) ^ i) P := by
        apply integrable_finsetSum
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        exact (ih i hij (le_trans (Nat.le_of_lt hij) hj)).const_mul ((Q j).coeff i)
      have heq : (fun ω => (Y ω) ^ j) =
          (fun ω => (Q j).eval (Y ω) -
            ∑ i ∈ Finset.range j, (Q j).coeff i * (Y ω) ^ i) := by
        funext ω
        rw [Polynomial.eval_eq_sum_range, hm.2.1, Finset.sum_range_succ, hcoeff, one_mul]
        ring
      rw [heq]
      exact (hQ.2.2 j hjpos hj).1.sub hlow
  intro j _ hj
  exact hpower j hj
