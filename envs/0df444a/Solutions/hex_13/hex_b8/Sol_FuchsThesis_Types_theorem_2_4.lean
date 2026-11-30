-- Prove2me | solution 1 for FuchsThesis.Types.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:21:40.545706+00:00
-- url     : https://prove2.me/submissions/bd9800c7-e80e-47c0-9a05-1aa29a387e46

import Definitions.hex_53.hex_35.Def_FuchsThesis_Types_probEvent
import Definitions.hex_ba.hex_06.Def_ModernOnlineLearning_Portfolio_Types
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCY
open ModernOnlineLearning.Portfolio

variable {B n : ℕ}

def cnt (w : Fin n → Fin B) (i : Fin B) : ℕ := (Finset.univ.filter (fun t => w t = i)).card

theorem cnt_sum (w : Fin n → Fin B) : ∑ i, cnt w i = n := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin B))) (f := w)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem prod_word {M : Type*} [CommMonoid M] (x : Fin B → M) (w : Fin n → Fin B) : ∏ t, x (w t) = ∏ i, x i ^ cnt w i := by
  rw [← Finset.prod_fiberwise' Finset.univ w x]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_const _)

/-- The number of words with counts k is the multinomial coefficient. -/
theorem card_counts (k : Fin B → ℕ) (hk : ∑ i, k i = n) :
    (Finset.univ.filter (fun w : Fin n → Fin B => cnt w = k)).card = Nat.multinomial Finset.univ k := by
  classical
  set K : Fin B →₀ ℕ := Finsupp.equivFunOnFinite.symm k with hK
  have mono : ∀ e : Fin B → ℕ, (∏ i, (MvPolynomial.X i : MvPolynomial (Fin B) ℕ) ^ e i)
      = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
    intro e
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have co : ∀ e : Fin B → ℕ, MvPolynomial.coeff K (∏ i, (MvPolynomial.X i : MvPolynomial (Fin B) ℕ) ^ e i) = if e = k then 1 else 0 := by
    intro e
    rw [mono, MvPolynomial.coeff_monomial]
    refine if_congr ?_ rfl rfl
    exact Finsupp.equivFunOnFinite.symm.injective.eq_iff
  have a : MvPolynomial.coeff K ((∑ i, (MvPolynomial.X i : MvPolynomial (Fin B) ℕ)) ^ n)
      = (Finset.univ.filter (fun w : Fin n → Fin B => cnt w = k)).card := by
    have e : (∑ i, (MvPolynomial.X i : MvPolynomial (Fin B) ℕ)) ^ n = ∑ w : Fin n → Fin B, ∏ i, (MvPolynomial.X i) ^ cnt w i := by
      rw [← Fin.prod_const, Fintype.prod_sum]
      exact Finset.sum_congr rfl (fun w _ => prod_word (fun i => MvPolynomial.X i) w)
    rw [e, MvPolynomial.coeff_sum, Finset.sum_congr rfl (fun w _ => co (cnt w)), Finset.sum_boole]
    simp
  have b : MvPolynomial.coeff K ((∑ i, (MvPolynomial.X i : MvPolynomial (Fin B) ℕ)) ^ n) = Nat.multinomial Finset.univ k := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have t : ∀ e : Fin B → ℕ, MvPolynomial.coeff K ((Nat.multinomial Finset.univ e : MvPolynomial (Fin B) ℕ) * ∏ i, (MvPolynomial.X i) ^ e i)
        = if e = k then Nat.multinomial Finset.univ e else 0 := by
      intro e
      have c : (Nat.multinomial Finset.univ e : MvPolynomial (Fin B) ℕ) = MvPolynomial.C (Nat.multinomial Finset.univ e) := by
        simp
      rw [c, MvPolynomial.coeff_C_mul, co, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl (fun e _ => t e), Finset.sum_ite_eq', if_pos]
    rw [Finset.mem_piAntidiag]
    exact ⟨hk, fun _ _ => Finset.mem_univ _⟩
  rw [a] at b
  exact_mod_cast b

theorem fac_ineq (a b : ℕ) : a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : a.factorial * a ^ d ≤ (a + d).factorial := by
      refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) d)) ?_
      exact Nat.factorial_mul_pow_le_factorial
    rw [pow_add]
    calc a.factorial * (a ^ a * a ^ d) = (a.factorial * a ^ d) * a ^ a := by ring
      _ ≤ (a + d).factorial * a ^ a := Nat.mul_le_mul_right _ this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (b + d).factorial ≤ b.factorial * (b + d) ^ d := by
      have h1 := Nat.factorial_mul_descFactorial (n := b + d) (k := d) (Nat.le_add_left d b)
      rw [show b + d - d = b by omega] at h1
      rw [← h1]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    rw [pow_add (b+d) b d]
    calc (b + d).factorial * (b + d) ^ b ≤ (b.factorial * (b + d) ^ d) * (b + d) ^ b := Nat.mul_le_mul_right _ this
      _ = b.factorial * ((b + d) ^ b * (b + d) ^ d) := by ring

/-- Under the type a/n, the type class of a is the most probable one. -/
theorem key (a b : Fin B → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n) :
    Nat.multinomial Finset.univ b * ∏ i, a i ^ b i ≤ Nat.multinomial Finset.univ a * ∏ i, a i ^ a i := by
  have sa := Nat.multinomial_spec Finset.univ a
  have sb := Nat.multinomial_spec Finset.univ b
  rw [ha] at sa
  rw [hb] at sb
  have f : (∏ i, (a i).factorial) * ∏ i, a i ^ b i ≤ (∏ i, (b i).factorial) * ∏ i, a i ^ a i := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun i _ => fac_ineq (a i) (b i))
  have pa : 0 < ∏ i, (a i).factorial := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  have pb : 0 < ∏ i, (b i).factorial := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_left (c := (∏ i, (a i).factorial) * ∏ i, (b i).factorial) ?_ (Nat.mul_pos pa pb)
  calc (∏ i, (a i).factorial) * (∏ i, (b i).factorial) * (Nat.multinomial Finset.univ b * ∏ i, a i ^ b i)
      = ((∏ i, (b i).factorial) * Nat.multinomial Finset.univ b) * ((∏ i, (a i).factorial) * ∏ i, a i ^ b i) := by ring
    _ = n.factorial * ((∏ i, (a i).factorial) * ∏ i, a i ^ b i) := by rw [sb]
    _ ≤ n.factorial * ((∏ i, (b i).factorial) * ∏ i, a i ^ a i) := Nat.mul_le_mul_left _ f
    _ = ((∏ i, (a i).factorial) * Nat.multinomial Finset.univ a) * ((∏ i, (b i).factorial) * ∏ i, a i ^ a i) := by rw [sa]
    _ = (∏ i, (a i).factorial) * (∏ i, (b i).factorial) * (Nat.multinomial Finset.univ a * ∏ i, a i ^ a i) := by ring

theorem type_eq (w : Fin n → Fin B) : sequenceType w = fun i => (cnt w i : ℝ) / n := rfl

theorem class_eq (hn : 1 ≤ n) (k : Fin B → ℕ) :
    typeClass (T := n) (fun i => (k i : ℝ) / n) = Finset.univ.filter (fun w : Fin n → Fin B => cnt w = k) := by
  unfold typeClass
  refine Finset.filter_congr (fun w _ => ?_)
  rw [type_eq]
  have nR : (n:ℝ) ≠ 0 := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  constructor
  · intro h
    funext i
    have := congrFun h i
    rw [div_left_inj' nR] at this
    exact_mod_cast this
  · intro h; rw [h]

theorem class_sum (p : Fin B → ℝ) (k : Fin B → ℕ) (hk : ∑ i, k i = n) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin B => cnt w = k), ∏ t, p (w t)
      = (Nat.multinomial Finset.univ k : ℝ) * ∏ i, p i ^ k i := by
  have : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin B => cnt w = k), ∏ t, p (w t) = ∏ i, p i ^ k i := by
    intro w hw
    rw [prod_word p w, (Finset.mem_filter.1 hw).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_counts k hk]

theorem prob_le (hn : 1 ≤ n) (a b : Fin B → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n) :
    (Nat.multinomial Finset.univ b : ℝ) * ∏ i, ((a i : ℝ)/n) ^ b i
      ≤ (Nat.multinomial Finset.univ a : ℝ) * ∏ i, ((a i : ℝ)/n) ^ a i := by
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∀ c : Fin B → ℕ, ∑ i, c i = n → ∏ i, ((a i : ℝ)/n) ^ c i = ((∏ i, a i ^ c i : ℕ) : ℝ) / (n:ℝ)^n := by
    intro c hc
    simp only [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hc]
    push_cast; rfl
  rw [e b hb, e a ha, mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg nR.le _)
  exact_mod_cast key a b ha hb

end WCY
end

set_option autoImplicit false

open ModernOnlineLearning.Portfolio
namespace FuchsThesis.Types

/-- Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
arXiv:quant-ph/9601020v1, Theorem 2.4, (2.81), p.26 (PDF 35): if the single-trial distribution `p0`
is itself an element of `F` (a frequency vector of some string of length `n`), then
`P(T(p0)) ≥ P(T(p1))`, for every `p1`.

**Formalization Note.** `p1` is an arbitrary real function, as in the source, which puts no condition
on it; for `p1 ∉ F` the class `T(p1)` is empty and the right side is `0`. Being in `F` makes `p0` a
probability distribution for `n ≥ 1`, so no separate hypothesis is needed. -/
theorem _root_.solution {B n : ℕ} (hn : 1 ≤ n) (p0 : Fin B → ℝ) (hp0 : p0 ∈ possibleTypes B n)
    (p1 : Fin B → ℝ) :
    probEvent p0 (typeClass (T := n) p1) ≤ probEvent p0 (typeClass (T := n) p0)  := by
  classical
  obtain ⟨wa, hwa⟩ := hp0
  set a := WCY.cnt wa with ha
  have asum : ∑ i, a i = n := WCY.cnt_sum wa
  have p0e : p0 = fun i => (a i : ℝ) / n := by rw [← hwa]; rfl
  have p0nn : ∀ i, 0 ≤ p0 i := fun i => by rw [p0e]; positivity
  have prob : ∀ E : Finset (Fin n → Fin B), FuchsThesis.Types.probEvent p0 E = ∑ w ∈ E, ∏ t, p0 (w t) := by
    intro E
    unfold FuchsThesis.Types.probEvent
    rfl
  rw [prob, prob]
  by_cases h : (ModernOnlineLearning.Portfolio.typeClass (T := n) p1).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
    exact Finset.sum_nonneg (fun w _ => Finset.prod_nonneg (fun t _ => p0nn _))
  obtain ⟨wb, hwb⟩ := h
  set b := WCY.cnt wb with hb
  have bsum : ∑ i, b i = n := WCY.cnt_sum wb
  have p1e : p1 = fun i => (b i : ℝ) / n := by
    unfold ModernOnlineLearning.Portfolio.typeClass at hwb
    rw [← (Finset.mem_filter.1 hwb).2]; rfl
  have c1 : ModernOnlineLearning.Portfolio.typeClass (T := n) p1 = Finset.univ.filter (fun w : Fin n → Fin B => WCY.cnt w = b) := by
    rw [p1e]; exact WCY.class_eq hn b
  have c0 : ModernOnlineLearning.Portfolio.typeClass (T := n) p0 = Finset.univ.filter (fun w : Fin n → Fin B => WCY.cnt w = a) := by
    rw [p0e]; exact WCY.class_eq hn a
  rw [c1, c0, WCY.class_sum p0 b bsum, WCY.class_sum p0 a asum, p0e]
  exact WCY.prob_le hn a b asum bsum


end FuchsThesis.Types

