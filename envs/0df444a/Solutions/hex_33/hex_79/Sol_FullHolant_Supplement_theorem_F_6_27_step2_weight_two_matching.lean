-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_step2_weight_two_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:07:43.143048+00:00
-- url     : https://prove2.me/submissions/f4324ee5-680f-432b-ac0b-7c027cc8b18c

import Mathlib

set_option autoImplicit false

namespace FullHolantF627S2

theorem e2_apply {n : ℕ} (p q k : Fin n) :
    Function.update (Function.update (fun _ : Fin n => false) p true) q true k = true ↔
      k = p ∨ k = q := by
  by_cases hq : k = q
  · subst hq; simp
  · by_cases hp : k = p
    · subst hp; simp [Function.update_of_ne hq]
    · simp [hp, hq]

theorem two_phase (A B s t : ℂ) (hA : A ≠ 0) (hst : s ≠ t) (h1 : A - s * B = 0)
    (h2 : A - t * B = 0) : False := by
  have hB : (s - t) * B = 0 := by linear_combination h2 - h1
  have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hst)
  apply hA; rw [hB0, mul_zero, sub_zero] at h1; exact h1

/-- Among three distinct phases, one avoids two affine conditions with nonzero constant terms. -/
theorem three_phase (A₁ B₁ A₂ B₂ s₁ s₂ s₃ : ℂ) (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃) :
    ∃ s ∈ ({s₁, s₂, s₃} : Set ℂ), A₁ - s * B₁ ≠ 0 ∧ A₂ - s * B₂ ≠ 0 := by
  by_contra hc
  push Not at hc
  have c1 := hc s₁ (by simp)
  have c2 := hc s₂ (by simp)
  have c3 := hc s₃ (by simp)
  by_cases a1 : A₁ - s₁ * B₁ = 0 <;> by_cases a2 : A₁ - s₂ * B₁ = 0 <;>
    by_cases a3 : A₁ - s₃ * B₁ = 0
  · exact two_phase _ _ _ _ hA₁ h12 a1 a2
  · exact two_phase _ _ _ _ hA₁ h12 a1 a2
  · exact two_phase _ _ _ _ hA₁ h13 a1 a3
  · exact two_phase _ _ _ _ hA₂ h23 (c2 a2) (c3 a3)
  · exact two_phase _ _ _ _ hA₁ h23 a2 a3
  · exact two_phase _ _ _ _ hA₂ h13 (c1 a1) (c3 a3)
  · exact two_phase _ _ _ _ hA₂ h12 (c1 a1) (c2 a2)
  · exact two_phase _ _ _ _ hA₂ h12 (c1 a1) (c2 a2)

end FullHolantF627S2

open FullHolantF627S2 in
theorem solution {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (hF0 : f (fun _ => false) ≠ 0) :
    ∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0 →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) r true) ≠ 0 → False := by
  classical
  intro p q r hpq hpr hqr hq hr
  -- two variables outside {p, q, r}
  have hcard : 1 < (Finset.univ \ {p, q, r} : Finset (Fin n)).card := by
    have h3 : ({p, q, r} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {p, q, r}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hi hj
  obtain ⟨σ, hσfix, hσ⟩ := hmatch i j hij
  have upd0 : Function.update (Function.update (fun _ : Fin n => false) i false) j false =
      fun _ => false := by funext k; simp [Function.update_apply]
  have hpi : p ≠ i := fun h => hi.1 h.symm
  have hpj : p ≠ j := fun h => hj.1 h.symm
  have partner : ∀ t : Fin n, t ≠ i → t ≠ j → t ≠ p →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) t true) ≠ 0 →
      σ p = t := by
    intro t hti htj htp hft
    set x := Function.update (Function.update (fun _ : Fin n => false) p true) t true with hx
    have ex0 : Function.update (Function.update x i false) j false = x := by
      funext k
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        symm
        rw [← Bool.not_eq_true, hx, e2_apply]
        rintro (h | h)
        · exact hpj h.symm
        · exact htj h.symm
      · by_cases hki : k = i
        · subst hki
          rw [Function.update_of_ne hkj, Function.update_self]
          symm
          rw [← Bool.not_eq_true, hx, e2_apply]
          rintro (h | h)
          · exact hpi h.symm
          · exact hti h.symm
        · rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    obtain ⟨s, hsΦ', hs0, hsx⟩ := three_phase (f (fun _ => false))
      (f (Function.update (Function.update (fun _ : Fin n => false) i true) j true))
      (f x) (f (Function.update (Function.update x i true) j true)) s₁ s₂ s₃ hF0 hft h12 h23 h13
    have hsΦ : s ∈ Φ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsΦ'
      rcases hsΦ' with rfl | rfl | rfl <;> assumption
    have hnz : ∃ y : Fin n → Bool,
        f (Function.update (Function.update y i false) j false) -
          s * f (Function.update (Function.update y i true) j true) ≠ 0 :=
      ⟨fun _ => false, by rw [upd0]; exact hs0⟩
    have hxs' : f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0 := by rw [ex0]; exact hsx
    have hcos := (hσ s hsΦ hnz x).mp hxs' p hpi hpj
    have hxp : x p = true := (e2_apply p t p).mpr (Or.inl rfl)
    rw [hxp, eq_comm, hx, e2_apply] at hcos
    rcases hcos with h | h
    · exact absurd h (hσfix p hpi hpj)
    · exact h
  have e1 := partner q (fun h => hi.2.1 h.symm) (fun h => hj.2.1 h.symm) (Ne.symm hpq) hq
  have e2 := partner r (fun h => hi.2.2 h.symm) (fun h => hj.2.2 h.symm) (Ne.symm hpr) hr
  exact hqr (e1.symm.trans e2)
