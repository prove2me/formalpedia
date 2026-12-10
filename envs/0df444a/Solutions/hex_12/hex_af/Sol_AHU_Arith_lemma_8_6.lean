-- Prove2me | solution 1 for AHU.Arith.lemma_8_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T06:50:06.572105+00:00
-- url     : https://prove2.me/submissions/a70b081b-aa0e-494c-859a-de903b4255a0

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Polynomial

private theorem highPart_degree {K : Type*} [Field K] (p a b : K[X]) (k : ℕ)
    (hp : p = a * X ^ k + b) (hb : b.degree < k) (hk : (k : WithBot ℕ) ≤ p.degree) :
    a ≠ 0 ∧ p.degree = (↑(a.natDegree + k) : WithBot ℕ) := by
  have ha : a ≠ 0 := by
    intro h
    apply (not_lt_of_ge hk)
    simpa [hp, h] using hb
  have ha' : (a * X ^ k).degree = (↑(a.natDegree + k) : WithBot ℕ) := by
    rw [degree_mul_X_pow, degree_eq_natDegree ha]
    norm_cast
  refine ⟨ha, ?_⟩
  rw [hp, degree_add_eq_left_of_degree_lt, ha']
  rw [ha']
  have hh : k ≤ a.natDegree + k := by omega
  exact hb.trans_le (WithBot.coe_le_coe.mpr hh)

theorem solution {K : Type*} [Field K] (f f₁ f₂ g g₁ g₂ : K[X]) (k : ℕ)
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < k)
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < k)
    (hfg : g.degree < f.degree) (hk : (k : WithBot ℕ) + f.degree ≤ g.degree + g.degree) :
    f / g = f₁ / g₁ ∧
      ∀ j : ℕ, k + (f.natDegree - g.natDegree) ≤ j →
        (f - (f / g) * g).coeff j = ((f₁ - (f₁ / g₁) * g₁) * X ^ k).coeff j := by
  have hf0 : f ≠ 0 := by
    intro e
    simp [e] at hfg
  have hg0 : g ≠ 0 := by
    intro e
    simp [e, degree_eq_natDegree hf0] at hk
  have hdiff : g.natDegree < f.natDegree := by
    rw [degree_eq_natDegree hg0, degree_eq_natDegree hf0] at hfg
    exact WithBot.coe_lt_coe.mp hfg
  have hsum : k + f.natDegree ≤ g.natDegree + g.natDegree := by
    have h := hk
    rw [degree_eq_natDegree hf0, degree_eq_natDegree hg0] at h
    change (↑(k + f.natDegree) : WithBot ℕ) ≤ ↑(g.natDegree + g.natDegree) at h
    exact WithBot.coe_le_coe.mp h
  have hkG : k ≤ g.natDegree := by omega
  have hkF : k ≤ f.natDegree := by omega
  obtain ⟨hf₁0, hfd⟩ := highPart_degree f f₁ f₂ k hf hf₂
    (by rw [degree_eq_natDegree hf0]; exact WithBot.coe_le_coe.mpr hkF)
  obtain ⟨hg₁0, hgd⟩ := highPart_degree g g₁ g₂ k hg hg₂
    (by rw [degree_eq_natDegree hg0]; exact (WithBot.coe_le_coe (α := ℕ)).mpr hkG)
  have hfn : f.natDegree = f₁.natDegree + k := WithBot.coe_injective ((degree_eq_natDegree hf0).symm.trans hfd)
  have hgn : g.natDegree = g₁.natDegree + k := WithBot.coe_injective ((degree_eq_natDegree hg0).symm.trans hgd)
  have hfg₁ : g₁.degree < f₁.degree := by
    rw [degree_eq_natDegree hg₁0, degree_eq_natDegree hf₁0]
    have hn : g₁.natDegree < f₁.natDegree := by omega
    exact WithBot.coe_lt_coe.mpr hn
  let q := f₁ / g₁
  have hq0 : q ≠ 0 := by
    intro e
    exact (not_lt_of_ge hfg₁.le) ((Polynomial.div_eq_zero_iff hg₁0).1 e)
  have hqadd : g₁.degree + q.degree = f₁.degree := degree_add_div hg₁0 hfg₁.le
  have hqN : q.natDegree = f.natDegree - g.natDegree := by
    rw [degree_eq_natDegree hg₁0, degree_eq_natDegree hq0, degree_eq_natDegree hf₁0] at hqadd
    change (↑(g₁.natDegree + q.natDegree) : WithBot ℕ) = ↑f₁.natDegree at hqadd
    have h : g₁.natDegree + q.natDegree = f₁.natDegree := WithBot.coe_injective hqadd
    omega
  let m := k + q.natDegree
  have hm : m ≤ g.natDegree := by dsimp [m]; omega
  have hlo : (f₂ - q * g₂).degree < (m : WithBot ℕ) := by
    apply (degree_sub_le _ _).trans_lt
    apply max_lt
    · exact hf₂.trans_le ((WithBot.coe_le_coe (α := ℕ)).mpr (by dsimp [m]; omega))
    · by_cases e : g₂ = 0
      · simp [e]
      · rw [degree_mul, degree_eq_natDegree hq0, degree_eq_natDegree e]
        change (↑(q.natDegree + g₂.natDegree) : WithBot ℕ) < ↑m
        have h₂ : g₂.natDegree < k := by
          rw [degree_eq_natDegree e] at hg₂
          exact WithBot.coe_lt_coe.mp hg₂
        exact (WithBot.coe_lt_coe (α := ℕ)).mpr (by dsimp [m]; omega)
  have hr₁ : f₁ - q * g₁ = f₁ % g₁ := by
    have h := EuclideanDomain.div_add_mod f₁ g₁
    change g₁ * q + f₁ % g₁ = f₁ at h
    linear_combination -h
  have hhi : ((f₁ - q * g₁) * X ^ k).degree < g.degree := by
    rw [hr₁]
    by_cases e : f₁ % g₁ = 0
    · simp [e, degree_eq_natDegree hg0]
    · have h' := degree_mod_lt f₁ hg₁0
      rw [degree_eq_natDegree e, degree_eq_natDegree hg₁0] at h'
      have h : (f₁ % g₁).natDegree < g₁.natDegree := WithBot.coe_lt_coe.mp h'
      rw [degree_mul_X_pow, degree_eq_natDegree e, hgd]
      change (↑((f₁ % g₁).natDegree + k) : WithBot ℕ) < ↑(g₁.natDegree + k)
      exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right h k)
  have hr : f - q * g = (f₁ - q * g₁) * X ^ k + (f₂ - q * g₂) := by
    rw [hf, hg]
    ring
  have hrdeg : (f - q * g).degree < g.degree := by
    rw [hr]
    exact (degree_add_le _ _).trans_lt (max_lt hhi
      (hlo.trans_le (by rw [degree_eq_natDegree hg0]; exact (WithBot.coe_le_coe (α := ℕ)).mpr hm)))
  have hQ : f / g = q := by
    by_contra hn
    have hn' : f / g - q ≠ 0 := sub_ne_zero.mpr hn
    have hd : g.degree ≤ (g * (f / g - q)).degree := degree_le_mul_left _ hn'
    have he : g * (f / g - q) = (f - q * g) - f % g := by
      linear_combination EuclideanDomain.div_add_mod f g
    rw [he] at hd
    exact (not_lt_of_ge hd) ((degree_sub_le _ _).trans_lt (max_lt hrdeg (degree_mod_lt f hg0)))
  refine ⟨hQ, ?_⟩
  intro j hj
  rw [hQ, hr, coeff_add, coeff_eq_zero_of_degree_lt (hlo.trans_le
    ((WithBot.coe_le_coe (α := ℕ)).mpr (by dsimp [m]; omega))), add_zero]
