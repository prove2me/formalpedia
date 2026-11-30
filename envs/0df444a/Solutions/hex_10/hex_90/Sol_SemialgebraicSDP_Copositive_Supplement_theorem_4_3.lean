-- Prove2me | solution 1 for SemialgebraicSDP.Copositive.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:34.646065+00:00
-- url     : https://prove2.me/submissions/bce4f399-7c5d-4dcf-85d9-ae8a5fbf592c

import Mathlib


/-- All four equivalent clauses of Theorem 4.3 (pp. 302–303), over ℂ. -/
theorem solution {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ) :
    List.TFAE [
      {x : Fin n → ℂ | ∀ i, MvPolynomial.eval x (f i) = 0} = ∅,
      (1 : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range f),
      Ideal.span (Set.range f) = ⊤,
      ∃ g : Fin s → MvPolynomial (Fin n) ℂ, ∑ i, f i * g i = 1] := by
        have h24 : (1 : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range f) ↔
            ∃ g : Fin s → MvPolynomial (Fin n) ℂ, ∑ i, f i * g i = 1 := by
          rw [Ideal.mem_span_range_iff_exists_fun]
          constructor
          · rintro ⟨c, hc⟩
            exact ⟨c, by rw [← hc]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩
          · rintro ⟨c, hc⟩
            exact ⟨c, by rw [← hc]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩
        have h41 : (∃ g : Fin s → MvPolynomial (Fin n) ℂ, ∑ i, f i * g i = 1) →
            {x : Fin n → ℂ | ∀ i, MvPolynomial.eval x (f i) = 0} = ∅ := by
          rintro ⟨g, hg⟩
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hx
          have := congrArg (MvPolynomial.eval x) hg
          simp [map_sum, hx] at this
        have h12 : {x : Fin n → ℂ | ∀ i, MvPolynomial.eval x (f i) = 0} = ∅ →
            (1 : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range f) := by
          intro h
          have hz : MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range f)) = ∅ := by
            ext x
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hx
            have : x ∈ {x : Fin n → ℂ | ∀ i, MvPolynomial.eval x (f i) = 0} := by
              intro i
              have := hx (f i) (Ideal.subset_span ⟨i, rfl⟩)
              simpa [MvPolynomial.coe_aeval_eq_eval] using this
            rw [h] at this
            exact this
          have := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span (Set.range f))
          rw [hz, MvPolynomial.vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
          rw [this]; exact Submodule.mem_top
        tfae_have 1 → 2 := h12
        tfae_have 2 ↔ 3 := (Ideal.eq_top_iff_one _).symm
        tfae_have 2 ↔ 4 := h24
        tfae_have 4 → 1 := h41
        tfae_finish
