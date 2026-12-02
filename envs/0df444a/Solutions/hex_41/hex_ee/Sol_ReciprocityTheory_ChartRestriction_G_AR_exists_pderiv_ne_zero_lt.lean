-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.exists_pderiv_ne_zero_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:17.885504+00:00
-- url     : https://prove2.me/submissions/f9fe0674-b1dc-4657-b317-9ba262f3a8ad

import Definitions.hex_b5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_DiffIndepStatement
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR
open MvPolynomial
namespace ReciprocityTheory.ChartRestriction.G.AR
theorem _root_.solution {K : Type*} [Field K] [CharZero K] {D : ℕ}
    (P : MvPolynomial (Fin D) K) (hP : 0 < P.totalDegree) :
    ∃ i, pderiv i P ≠ 0 ∧ (pderiv i P).totalDegree < P.totalDegree := by
  have coeff_pderiv_eq_coeff_add_single_lemma {K : Type _} [Field K] {D : ℕ} (i : Fin D)
      (n : Fin D →₀ ℕ) (P : MvPolynomial (Fin D) K) :
      MvPolynomial.coeff n (MvPolynomial.pderiv i P) =
        MvPolynomial.coeff (n + Finsupp.single i 1) P * ((n i : K) + 1) := by
    refine MvPolynomial.induction_on' P ?_ ?_
    · intro s a
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h : s = n + Finsupp.single i 1
      · subst h
        simp
      · rw [if_neg h, zero_mul]
        split_ifs with h'
        · have hs : s i = 0 := by
            by_contra hs
            apply h
            rw [← h', tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs))]
          simp [hs]
        · rfl
    · intro p q hp hq
      simp only [map_add, MvPolynomial.coeff_add, hp, hq, add_mul]
  classical
  obtain ⟨m, hm, hmdeg⟩ : ∃ m ∈ P.support, 0 < m.sum (fun _ e => e) := by
    by_contra h
    push Not at h
    have h2 : P.totalDegree ≤ 0 := by
      unfold MvPolynomial.totalDegree
      exact Finset.sup_le h
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hmdeg
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
  have hi' : m i ≠ 0 := by simpa using hi
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi')
  have hnm : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h3 := congrArg (MvPolynomial.coeff (m - Finsupp.single i 1)) h0
    rw [coeff_pderiv_eq_coeff_add_single_lemma, hnm, MvPolynomial.coeff_zero] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exact (MvPolynomial.mem_support_iff.mp hm) h
    · exact (Nat.cast_add_one_ne_zero _) h
  · have key : ∀ n ∈ (pderiv i P).support, (n.sum fun _ e => e) + 1 ≤ P.totalDegree := by
      intro n hn
      have hc : MvPolynomial.coeff (n + Finsupp.single i 1) P ≠ 0 := by
        intro h
        apply MvPolynomial.mem_support_iff.mp hn
        rw [coeff_pderiv_eq_coeff_add_single_lemma, h, zero_mul]
      have hdeg : ((n + Finsupp.single i 1).sum fun _ e => e) = (n.sum fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      have h4 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
      rw [hdeg] at h4
      exact h4
    obtain ⟨N, hN⟩ : ∃ N, P.totalDegree = N := ⟨_, rfl⟩
    rw [hN] at key hP ⊢
    have hb : (pderiv i P).totalDegree ≤ N - 1 := by
      unfold MvPolynomial.totalDegree
      exact Finset.sup_le fun n hn => by have := key n hn; omega
    omega
end ReciprocityTheory.ChartRestriction.G.AR
