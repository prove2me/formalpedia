-- Prove2me | solution 1 for AHU.ArithLB.lemma_12_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:18:25.085628+00:00
-- url     : https://prove2.me/submissions/8e039503-c2d5-4d96-8eca-271837b027ae

import Mathlib

open MvPolynomial

/-- **Lemma 12.3** (Aho–Hopcroft–Ullman 1974, p. 443). Let `M` be a one-to-one mapping from the
`n`-dimensional space `Cⁿ = Fⁿ` of coefficients onto the `r`-dimensional space `D^r = F^r` of
parameters. If each component of `M⁻¹(d)` is a polynomial function of the components of `d`,
then `r ≥ n`. -/
theorem solution {F : Type*} [Field F] {n r : ℕ} (M : (Fin n → F) ≃ (Fin r → F))
    (hpoly : ∃ P : Fin n → MvPolynomial (Fin r) F, ∀ (d : Fin r → F) (i : Fin n),
      M.symm d i = eval d (P i)) :
    n ≤ r := by
  obtain ⟨P, hP⟩ := hpoly
  by_contra hlt
  push_neg at hlt
  have hdep : ∃ g : MvPolynomial (Fin n) F, g ≠ 0 ∧ aeval P g = 0 := by
    by_contra hcon
    push_neg at hcon
    have hai : AlgebraicIndependent F P := by
      rw [algebraicIndependent_iff]
      intro g hg
      by_contra hne
      exact hcon g hne hg
    have h1 := hai.lift_cardinalMk_le_trdeg
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Fintype.card_fin,
      Cardinal.lift_natCast, Nat.cast_le] at h1
    omega
  obtain ⟨g, hg0, hg⟩ := hdep
  rcases finite_or_infinite F with hF | hF
  · have := Fintype.ofFinite F
    have hc := Fintype.card_congr M
    simp only [Fintype.card_fun, Fintype.card_fin] at hc
    have h2 : 1 < Fintype.card F := Fintype.one_lt_card
    have := Nat.pow_right_injective h2 hc
    omega
  · apply hg0
    apply MvPolynomial.funext
    intro x
    obtain ⟨d, rfl⟩ := M.symm.surjective x
    have key : ∀ q : MvPolynomial (Fin n) F, eval d (aeval P q) = eval (fun i => eval d (P i)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
    have hx : M.symm d = fun i => eval d (P i) := funext fun i => hP d i
    rw [hx, ← key g, hg]
    simp

