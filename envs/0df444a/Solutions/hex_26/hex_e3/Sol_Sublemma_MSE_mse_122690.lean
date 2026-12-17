-- Prove2me | solution 1 for Sublemma.MSE.mse_122690
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:47.207748+00:00
-- url     : https://prove2.me/submissions/4689765a-0c68-4442-8226-d73892afdf63

import Mathlib
import Definitions.hex_34.hex_82.Def_Sublemma_Rem_mse_122690

set_option autoImplicit false

open Problem

/-!
# mse-122690: certificates for the symmetric difference and its complement

A certificate `(u, v, a, b)` accepted by `combine` forces `a = [L x]` and `b = [M x]` (the verifier
`A a` only accepts witnesses for the true answer, and likewise for `B b`), and `combine` then checks
`answer = a xor b`, which is exactly the displayed condition. Conversely, the witnesses for the true
values of `L x` and `M x` form such a certificate, and its length bound is the sum of the two bounds.
-/

-- Problem: Math.SE 122690 (NP ∩ co-NP is closed under symmetric difference)
-- Credit: @SulkBash

open Problem

theorem solution : ∀ (L M : Bits → Prop) (P Q : Polynomial ℕ) (A B : Bool → Bits → Bits → Bool) (a₁ : verifies L P (A true)) (a₀ : verifies (fun x => ¬ L x) P (A false)) (b₁ : verifies M Q (B true)) (b₀ : verifies (fun x => ¬ M x) Q (B false)),
    ∀ (x : Bits) (answer : Bool),
      (if answer then (L x ∧ ¬ M x) ∨ (M x ∧ ¬ L x) else
        ¬ ((L x ∧ ¬ M x) ∨ (M x ∧ ¬ L x))) ↔
      ∃ u v : Bits, ∃ a b : Bool,
        u.length ≤ P.eval x.length ∧ v.length ≤ Q.eval x.length ∧
        u.length+v.length+2 ≤ (P+Q+Polynomial.C 2).eval x.length ∧
        combine A B answer x u v a b = true := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  classical
  have evalPQ : (P + Q + Polynomial.C 2).eval x.length = P.eval x.length + Q.eval x.length + 2 := by
    simp
  constructor
  · intro h
    have wA : ∃ u : Bits, u.length ≤ P.eval x.length ∧ A (decide (L x)) x u = true := by
      by_cases hL : L x
      · simpa [hL] using (a₁ x).mp hL
      · simpa [hL] using (a₀ x).mp hL
    have wB : ∃ v : Bits, v.length ≤ Q.eval x.length ∧ B (decide (M x)) x v = true := by
      by_cases hM : M x
      · simpa [hM] using (b₁ x).mp hM
      · simpa [hM] using (b₀ x).mp hM
    obtain ⟨u, hu, hAu⟩ := wA
    obtain ⟨v, hv, hBv⟩ := wB
    refine ⟨u, v, decide (L x), decide (M x), hu, hv, by rw [evalPQ]; omega, ?_⟩
    simp only [combine, hAu, hBv, Bool.and_true]
    by_cases hL : L x <;> by_cases hM : M x <;> cases answer <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, -, hc⟩
    simp only [combine, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hab, hA⟩, hB⟩ := hc
    have La : (a = true → L x) ∧ (a = false → ¬ L x) := by
      constructor
      · rintro rfl; exact (a₁ x).mpr ⟨u, hu, hA⟩
      · rintro rfl; exact (a₀ x).mpr ⟨u, hu, hA⟩
    have Mb : (b = true → M x) ∧ (b = false → ¬ M x) := by
      constructor
      · rintro rfl; exact (b₁ x).mpr ⟨v, hv, hB⟩
      · rintro rfl; exact (b₀ x).mpr ⟨v, hv, hB⟩
    subst hab
    cases a <;> cases b <;> simp_all
