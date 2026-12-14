-- Prove2me | solution 1 for LastDigitPaper.Series.R45_refuted
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:48:36.841243+00:00
-- url     : https://prove2.me/submissions/c7ab95ec-b38d-4cc6-8bd3-531fdc56658e

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

namespace P2MSplitAux

theorem pp_inj : Function.Injective
    (fun c : (Σ _ : Nat.Primes, ℕ) => (c.1 : ℕ) ^ (c.2 + 1)) := by
  rintro ⟨⟨p, hp⟩, k⟩ ⟨⟨q, hq⟩, l⟩ h
  simp only at h
  have hpq : p = q := by
    have : p ∣ q ^ (l + 1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow this)
  subst hpq
  have : k + 1 = l + 1 := Nat.pow_right_injective hp.two_le h
  have : k = l := by omega
  subst this
  rfl

theorem term_pp {f : ℕ → ℂ} (P : ℕ → Prop) [DecidablePred P] (s : ℂ)
    (hf1 : ∀ p k : ℕ, p.Prime → f (p ^ (k + 1)) = if P p then (Λ (p ^ (k + 1)) : ℂ) else 0)
    (p : Nat.Primes) (k : ℕ) :
    LSeries.term f s ((p : ℕ) ^ (k + 1)) =
      if P p then (Real.log p : ℂ) * (((p : ℂ) ^ s)⁻¹) ^ (k + 1) else 0 := by
  have hp0 : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ p.2.ne_zero
  rw [LSeries.term_of_ne_zero hp0, hf1 _ _ p.2]
  split_ifs with h
  · rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.2]
    push_cast
    rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, inv_pow, div_eq_mul_inv]
  · simp

theorem gen (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ)
    (hf1 : ∀ p k : ℕ, p.Prime → f (p ^ (k + 1)) = if P p then (Λ (p ^ (k + 1)) : ℂ) else 0)
    (hf0 : ∀ n : ℕ, ¬ IsPrimePow n → f n = 0) (hf2 : ∀ n, ‖f n‖ ≤ ‖(Λ n : ℂ)‖)
    {s : ℂ} (hs : 1 < s.re) :
    ∑' p : Nat.Primes, (if P p then (Real.log (p : ℕ) : ℂ) / ((p : ℂ) ^ s - 1) else 0)
      = LSeries f s := by
  have hsum : Summable (LSeries.term f s) := by
    refine Summable.of_norm_bounded (LSeriesSummable_vonMangoldt hs).norm (fun n => ?_)
    exact LSeries.norm_term_le s (hf2 n)
  have hsupp : Function.support (LSeries.term f s) ⊆
      Set.range (fun c : (Σ _ : Nat.Primes, ℕ) => (c.1 : ℕ) ^ (c.2 + 1)) := by
    intro n hn
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨⟨⟨p, hp⟩, j⟩, rfl⟩
    · exfalso; apply hn
      rcases eq_or_ne n 0 with rfl | h0
      · simp
      · rw [LSeries.term_of_ne_zero h0, hf0 n hpp]; simp
  have h1 : ∑' n, LSeries.term f s n =
      ∑' c : (Σ _ : Nat.Primes, ℕ), LSeries.term f s ((c.1 : ℕ) ^ (c.2 + 1)) :=
    (pp_inj.tsum_eq hsupp).symm
  have hsum2 : Summable (fun c : (Σ _ : Nat.Primes, ℕ) =>
      LSeries.term f s ((c.1 : ℕ) ^ (c.2 + 1))) := hsum.comp_injective pp_inj
  rw [LSeries, h1, hsum2.tsum_sigma]
  refine tsum_congr (fun p => ?_)
  simp only [term_pp P s hf1]
  have hq : ‖((p : ℂ) ^ s)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast_cpow_of_pos p.2.pos]
    apply inv_lt_one_of_one_lt₀
    exact Real.one_lt_rpow (by exact_mod_cast p.2.one_lt) (by linarith)
  have hne : (p : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) ^ s = 1 := sub_eq_zero.1 h
    have h2 : ‖((p : ℂ) ^ s)⁻¹‖ = 1 := by rw [this]; simp
    linarith
  by_cases hP : P p
  · simp only [hP, if_true]
    rw [tsum_mul_left]
    have := tsum_geometric_of_norm_lt_one hq
    have h3 : ∑' k : ℕ, (((p : ℂ) ^ s)⁻¹) ^ (k + 1) =
        ((p : ℂ) ^ s)⁻¹ * (1 - ((p : ℂ) ^ s)⁻¹)⁻¹ := by
      simp_rw [pow_succ, tsum_mul_right, this]
      exact mul_comm _ _
    rw [h3]
    have hz : (p : ℂ) ^ s ≠ 0 := by
      have := Complex.norm_natCast_cpow_pos_of_pos p.2.pos s
      intro h; rw [h] at this; simp at this
    field_simp
  · simp [hP]

end P2MSplitAux

namespace P2MSplitAux

theorem main {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.D10 s = LSeries LastDigitPaper.Series.copLambda s := by
  have key := gen (fun p => ¬ (p = 2 ∨ p = 5)) LastDigitPaper.Series.copLambda ?_ ?_ ?_ hs
  · unfold LastDigitPaper.Series.D10
    rw [← key]
    refine tsum_congr (fun p => ?_)
    by_cases h : (p : ℕ) = 2 ∨ (p : ℕ) = 5 <;> simp [h]
  · intro p k hp
    unfold LastDigitPaper.Series.copLambda
    have hk : ((p ^ (k + 1)).Coprime 10) ↔ ¬ (p = 2 ∨ p = 5) := by
      rw [Nat.coprime_pow_left_iff (Nat.succ_pos k)]
      constructor
      · rintro h (rfl | rfl) <;> exact absurd h (by decide)
      · intro h
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have h10 : (10 : ℕ) = 2 * 5 := by norm_num
        rw [h10] at hd
        rcases (Nat.Prime.dvd_mul hp).1 hd with h2 | h5
        · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2))
        · exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h5))
    simp only [hk]
  · intro n hn
    unfold LastDigitPaper.Series.copLambda
    have : Λ n = 0 := vonMangoldt_eq_zero_iff.2 hn
    simp [this]
  · intro n
    unfold LastDigitPaper.Series.copLambda
    split_ifs <;> simp

end P2MSplitAux


namespace P2MSplitAux

theorem coprime30_iff (p : ℕ) (hp : p.Prime) : (p ^ 1).Coprime 30 ↔ 5 < p := by
  rw [pow_one, Nat.Prime.coprime_iff_not_dvd hp]
  constructor
  · intro h
    by_contra hlt
    rw [not_lt] at hlt
    apply h
    interval_cases p <;> simp_all (config := {decide := true})
  · intro h hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega | (norm_num at hp) | (norm_num at hd)

theorem cop_pow (p k : ℕ) (hp : p.Prime) (n : ℕ) (hn : n = p ^ (k + 1)) :
    n.Coprime 30 ↔ 5 < p := by
  subst hn
  rw [Nat.coprime_pow_left_iff (Nat.succ_pos k)]
  have := coprime30_iff p hp
  rwa [pow_one] at this

noncomputable def fF (n : ℕ) : ℂ := if n.Coprime 30 then (Λ n : ℂ) else 0
noncomputable def gG (n : ℕ) : ℂ := if (n.Coprime 10 ∧ 3 ∣ n) then (Λ n : ℂ) else 0

theorem split_pt (n : ℕ) : LastDigitPaper.Series.copLambda n = fF n + gG n := by
  unfold LastDigitPaper.Series.copLambda fF gG
  have h3 : n.Coprime 3 ↔ ¬ 3 ∣ n := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
  have h30 : n.Coprime 30 ↔ n.Coprime 10 ∧ ¬ 3 ∣ n := by
    rw [show (30:ℕ) = 10 * 3 by norm_num, Nat.coprime_mul_iff_right, h3]
  by_cases a : n.Coprime 10 <;> by_cases b : 3 ∣ n <;> simp [h30, a, b]

theorem sumD40 {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.D40 s = LSeries fF s := by
  have key := gen (fun p => 5 < p) fF ?_ ?_ ?_ hs
  · rw [← key]; rfl
  · intro p k hp
    unfold fF
    simp only [cop_pow p k hp _ rfl]
  · intro n hn
    unfold fF
    have : Λ n = 0 := vonMangoldt_eq_zero_iff.2 hn
    simp [this]
  · intro n
    unfold fF
    split_ifs <;> simp

theorem sumG {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.zetaLocal ⟨3, by norm_num⟩ s = LSeries gG s := by
  have key := gen (fun p => p = 3) gG ?_ ?_ ?_ hs
  · rw [← key]
    symm
    have := tsum_eq_single (L := SummationFilter.unconditional Nat.Primes) (f := fun p : Nat.Primes => if (p : ℕ) = 3 then (Real.log (p : ℕ) : ℂ) / ((p : ℂ) ^ s - 1) else 0) (⟨3, by norm_num⟩ : Nat.Primes) (fun p hp => by
      have : (p : ℕ) ≠ 3 := fun h => hp (Subtype.ext h)
      simp [this])
    rw [this]
    simp [LastDigitPaper.Series.zetaLocal]
  · intro p k hp
    unfold gG
    have : ((p ^ (k + 1)).Coprime 10 ∧ 3 ∣ p ^ (k + 1)) ↔ p = 3 := by
      constructor
      · rintro ⟨-, h⟩
        exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.Prime.dvd_of_dvd_pow (by norm_num) h)).symm
      · rintro rfl
        refine ⟨?_, dvd_pow_self 3 (Nat.succ_ne_zero k)⟩
        rw [Nat.coprime_pow_left_iff (Nat.succ_pos k)]; decide
    simp only [this]
  · intro n hn
    unfold gG
    have : Λ n = 0 := vonMangoldt_eq_zero_iff.2 hn
    simp [this]
  · intro n
    unfold gG
    split_ifs <;> simp

theorem summ (f : ℕ → ℂ) (hf2 : ∀ n, ‖f n‖ ≤ ‖(Λ n : ℂ)‖) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s :=
  Summable.of_norm_bounded (LSeriesSummable_vonMangoldt hs).norm (fun n => LSeries.norm_term_le s (hf2 n))

theorem cop_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries LastDigitPaper.Series.copLambda s = LSeries fF s + LSeries gG s := by
  have h1 : LSeriesSummable fF s := summ _ (fun n => by unfold fF; split_ifs <;> simp) hs
  have h2 : LSeriesSummable gG s := summ _ (fun n => by unfold gG; split_ifs <;> simp) hs
  rw [← LSeries_add h1 h2]
  congr 1
  funext n
  exact split_pt n

theorem D10D40 {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.D10 s = LastDigitPaper.Series.D40 s + LastDigitPaper.Series.zetaLocal ⟨3, by norm_num⟩ s := by
  rw [main hs, cop_eq hs, sumD40 hs, sumG hs]

theorem D40cop {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.D40 s = LSeries LastDigitPaper.Series.copLambda s - LastDigitPaper.Series.zetaLocal ⟨3, by norm_num⟩ s := by
  rw [cop_eq hs, sumD40 hs, sumG hs]; ring

end P2MSplitAux

theorem solution : ¬ LastDigitPaper.Series.R45_statement := by
  intro h
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h1 := h hs
  have h2 := P2MSplitAux.D40cop hs
  have h3 : LastDigitPaper.Series.zetaLocal ⟨3, by norm_num⟩ 2 = 0 := by
    rw [h1] at h2
    linear_combination h2
  unfold LastDigitPaper.Series.zetaLocal at h3
  have h4 : ((3 : ℕ) : ℂ) ^ (2 : ℂ) - 1 = 8 := by
    norm_num [show ((3:ℂ)) ^ (2 : ℂ) = 9 by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num]
  simp only [h4] at h3
  have : Real.log 3 = 0 := by
    have h5 : ((Real.log 3 : ℝ) : ℂ) = 0 := by
      simpa using h3
    exact_mod_cast h5
  have := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  linarith
