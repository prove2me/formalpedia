-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a363410
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:05.848165+00:00
-- url     : https://prove2.me/submissions/89532484-451d-45bc-9e88-2f6371dc3ffa

import Mathlib
import Definitions.hex_9a.hex_d2.Def_Sublemma_Rem_oeis_a363410

set_option autoImplicit false

open Problem

/-!
# OEIS A363410: every prime divides a(n) for some n >= 1

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Write t = sqrt(-2), so t^2 = -2, and P(n) = Product_{k=1..n} (1 + k*t) = R(n) + B(n)*t with integers
R, B (R(n+1) = R(n) - 2(n+1)B(n), B(n+1) = B(n) + (n+1)R(n)); then a(n) = B(n). For an odd prime p
take n = p-1. Reindexing k -> p-k gives P(p-1) = Product (1 + (p-k)*t), and 1 + (p-k)*t is
congruent to 1 - k*t modulo p, so P(p-1) and conj(P(p-1)) agree in Z[t]/(p). Hence p divides the
t-coefficient 2*B(p-1) of their difference, and so B(p-1). (Equivalently: pair the factors k and
p-k, whose product is 1 - 2k(p-k) + p*t.) For p = 2: (1+t)(1+2t)(1+3t) = -21 - 6t, so a(3) = -6.
-/

open Problem

namespace OMA.A363410Proof

def P (n : ℕ) : Zsqrtd (-2) :=
  ∏ k ∈ Finset.Icc 1 n, (⟨1, k⟩ : Zsqrtd (-2))

lemma complex_root :
    ((Real.sqrt 2 : ℂ) * Complex.I) * ((Real.sqrt 2 : ℂ) * Complex.I) =
      ((-2 : ℤ) : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
        (Complex.I * Complex.I) := by ring
    _ = _ := by rw [hs, Complex.I_mul_I]; norm_num

lemma a_eq_im (n : ℕ) : a n = ((P n).im : ℝ) := by
  let φ : Zsqrtd (-2) →+* ℂ :=
    Zsqrtd.lift ⟨(Real.sqrt 2 : ℂ) * Complex.I, complex_root⟩
  have hprod : φ (P n) =
      ∏ k ∈ Finset.Icc 1 n, (1 + (k : ℂ) * (Real.sqrt 2 : ℂ) * Complex.I) := by
    simp only [P, map_prod]
    apply Finset.prod_congr rfl
    intro k hk
    simp [φ, Zsqrtd.lift, mul_assoc]
  have him : (φ (P n)).im = ((P n).im : ℝ) * Real.sqrt 2 := by
    simp [φ, Zsqrtd.lift]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  unfold a
  rw [← hprod, him, mul_div_cancel_right₀ _ hs]

lemma prime_dvd_im (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    (p : ℤ) ∣ (P (p - 1)).im := by
  have h : ((p : ℤ) : Zsqrtd (-2)) ∣ P (p - 1) - star (P (p - 1)) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have h k (h : k ∈ Finset.Icc 1 (p - 1)) : p - k ∈ Finset.Icc 1 (p - 1) ∧ p - (p - k) = k := by
      simp at *; omega
    have e : P (p - 1) = ∏ k ∈ Finset.Icc 1 (p - 1), (⟨1, (p - k : ℕ)⟩ : Zsqrtd (-2)) :=
      Finset.prod_nbij' (p - ·) (p - ·) (fun k hk => (h k hk).1) (fun k hk => (h k hk).1)
        (fun k hk => (h k hk).2) (fun k hk => (h k hk).2) fun k hk => by simp only [(h k hk).2]
    conv_lhs => rw [e]
    simp only [P, star_prod, map_prod]
    refine Finset.prod_congr rfl fun k hk => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2
      ⟨⟨0, 1⟩, ?_⟩)
    simp at hk
    ext <;> simp [Nat.cast_sub (show k ≤ p by omega)]
  have h2 := ((Zsqrtd.intCast_dvd _ _).1 h).2
  simp only [Zsqrtd.im_sub, Zsqrtd.im_star, sub_neg_eq_add, ← two_mul] at h2
  refine (Int.Prime.dvd_mul' hp h2).resolve_left fun h => hne ?_
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)

lemma im_three : (P 3).im = -6 := by
  decide +kernel

end OMA.A363410Proof

theorem solution : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ∃ q : ℤ, a n = (p : ℝ) * (q : ℝ) := by
  intro p hp
  by_cases htwo : p = 2
  · subst p
    refine ⟨3, by omega, -3, ?_⟩
    rw [OMA.A363410Proof.a_eq_im, OMA.A363410Proof.im_three]
    norm_num
  · obtain ⟨q, hq⟩ := OMA.A363410Proof.prime_dvd_im p hp htwo
    refine ⟨p - 1, by have := hp.two_le; omega, q, ?_⟩
    rw [OMA.A363410Proof.a_eq_im, hq]
    push_cast
    rfl
