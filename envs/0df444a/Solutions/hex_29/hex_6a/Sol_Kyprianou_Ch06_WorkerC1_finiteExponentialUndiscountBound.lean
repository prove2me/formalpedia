-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.finiteExponentialUndiscountBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:28:17.773689+00:00
-- url     : https://prove2.me/submissions/c3e8a718-48a0-4698-ac76-8944bd3f889a

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
open scoped NNReal BigOperators
set_option autoImplicit false
theorem solution
    (U : Finset NNReal) (a : NNReal → Real) (b : NNReal) (e : Real)
    (he : 0 ≤ e) (hb : ∀ u ∈ U, u ≤ b)
    (h : ∀ t : NNReal, |∑ u ∈ U.filter (fun u => u ≤ t), a u| ≤ e) :
    |∑ u ∈ U, Real.exp (u : Real) * a u| ≤ 2 * Real.exp (b : Real) * e := by
  classical
  let W (S : Finset NNReal) := ∑ u ∈ S, Real.exp (u : Real) * a u
  let A (S : Finset NNReal) := ∑ u ∈ S, a u
  have hStrong (S : Finset NNReal) : ∀ (b : NNReal), (∀ u ∈ S, u ≤ b) →
      (∀ t : NNReal, |A (S.filter (fun u => u ≤ t))| ≤ e) →
      |W S - Real.exp (b : Real)*A S| ≤ e*(Real.exp (b : Real)-1) := by
    induction S using Finset.induction_on_max with
    | empty =>
      intro b _ _
      simp [W,A]
      exact mul_nonneg he (sub_nonneg.mpr (Real.one_le_exp (NNReal.zero_le_coe)))
    | insert u S hmax ih =>
      intro b hb hp
      have hu : u ≤ b := hb u (Finset.mem_insert_self _ _)
      have hun : u ∉ S := fun hm => (lt_irrefl u) (hmax u hm)
      have hOld (t : NNReal) : |A (S.filter (fun v => v ≤ t))| ≤ e := by
        by_cases ht : t < u
        · have hh := hp t
          simpa [Finset.filter_insert,not_le_of_gt ht] using hh
        · have hs : S.filter (fun v => v ≤ t) = S :=
            Finset.filter_eq_self.mpr fun v hv => (hmax v hv).le.trans (le_of_not_gt ht)
          rw [hs]
          by_cases hs0 : S.Nonempty
          · let m := S.max' hs0
            have hm : m ∈ S := Finset.max'_mem S hs0
            have hM : S.filter (fun v => v ≤ m) = S :=
              Finset.filter_eq_self.mpr fun v hv => Finset.le_max' S v hv
            have hh := hp m
            simpa [Finset.filter_insert,not_le_of_gt (hmax m hm),hM] using hh
          · have hsE := Finset.not_nonempty_iff_eq_empty.mp hs0
            simpa [hsE,A] using he
      have hI := ih u (fun v hv => (hmax v hv).le) hOld
      have hTotal : |A (insert u S)| ≤ e := by
        have hF : (insert u S).filter (fun v => v ≤ b) = insert u S := Finset.filter_eq_self.mpr hb
        simpa [hF] using hp b
      have hW : W (insert u S) = Real.exp (u : Real)*a u+W S := by
        simp [W,Finset.sum_insert hun]
      have hA : A (insert u S) = a u+A S := by simp [A,Finset.sum_insert hun]
      have heq : W (insert u S) - Real.exp (b : Real)*A (insert u S) =
          W S-Real.exp (u : Real)*A S +
          (Real.exp (u : Real)-Real.exp (b : Real))*A (insert u S) := by
        rw [hW,hA]
        ring
      have hexp : Real.exp (u : Real) ≤ Real.exp (b : Real) :=
        Real.exp_le_exp.mpr (by exact_mod_cast hu)
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hexp),neg_sub]
      have hh := mul_le_mul_of_nonneg_left hTotal (sub_nonneg.mpr hexp)
      linarith
  have hS := hStrong U b hb h
  have hTotal : |A U| ≤ e := by
    simpa [Finset.filter_eq_self.mpr hb] using h b
  have heq : W U = (W U-Real.exp (b : Real)*A U)+Real.exp (b : Real)*A U := by ring
  change |W U| ≤ _
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left hTotal (Real.exp_pos (b : Real)).le
  nlinarith
