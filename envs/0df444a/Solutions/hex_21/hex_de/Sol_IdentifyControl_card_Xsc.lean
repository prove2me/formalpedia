-- Prove2me | solution 1 for IdentifyControl.card_Xsc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:03:35.293803+00:00
-- url     : https://prove2.me/submissions/ae030cd5-d3fd-4e3b-a67b-0cf0f052e938

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl.SCX

lemma bits_differ (k h h' : ℕ) (hh : h < 2 ^ k) (hh' : h' < 2 ^ k) (hne : h ≠ h') :
    ∃ j < k, h.testBit j ≠ h'.testBit j := by
  by_contra hc
  push_neg at hc
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact hc j hj
  · have a : h < 2 ^ j := lt_of_lt_of_le hh (Nat.pow_le_pow_right (by norm_num) (by omega))
    have b : h' < 2 ^ j := lt_of_lt_of_le hh' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt a, Nat.testBit_eq_false_of_lt b]

lemma lt_ll {n : ℕ} (u : Fin n) : u.val < ll n :=
  lt_of_lt_of_le u.2 (Nat.le_pow_clog (by norm_num) n)

/-- two members of `X` whose codes agree on every `e'_j` -/
lemma code_eq_of {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j : Fin k, ((if a.testBit j.val then 1 else 0 : ℝ)) = (if b.testBit j.val then 1 else 0)) :
    a = b := by
  by_contra hne
  obtain ⟨j, hj, hd⟩ := bits_differ k a b ha hb hne
  have := h ⟨j, hj⟩
  simp only at this
  cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all

end IdentifyControl.SCX

namespace IdentifyControl
open SCX

/-- the parametrization `(u, i) ↦ x^{u,i}`, `h ↦ x̄^h` of `X` -/
def xpar {n r : ℕ} (fam : Fin r → Finset (Fin n)) :
    (Fin n × Fin (ll n)) ⊕ Fin (ll n) → (Arc n r → ℝ)
  | Sum.inl p => xui fam p.1 p.2
  | Sum.inr h => xbar n r h.val

lemma xpar_range {n r : ℕ} (fam : Fin r → Finset (Fin n)) : Set.range (xpar fam) = Xsc fam := by
  ext x
  constructor
  · rintro ⟨p | h, rfl⟩
    · exact Or.inl ⟨p.1, p.2, rfl⟩
    · exact Or.inr ⟨h.val, h.2, rfl⟩
  · rintro (⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact ⟨Sum.inl (u, i), rfl⟩
    · exact ⟨Sum.inr ⟨h, hh⟩, rfl⟩

lemma xpar_inj {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T) :
    Function.Injective (xpar fam) := by
  rintro (⟨u, i⟩ | h) (⟨u', i'⟩ | h') hx
  · simp only [xpar] at hx
    have hu : u = u' := by
      apply Fin.ext
      apply code_eq_of (k := kk n) (lt_ll u) (lt_ll u')
      intro j
      have := congrFun hx (Sum.inr j)
      simpa [xui] using this
    subst hu
    obtain ⟨T, hT⟩ := hcov u
    have := congrFun hx (Sum.inl (T, i))
    simp only [xui, hT, and_true, if_true] at this
    by_cases hii : i = i'
    · rw [hii]
    · rw [if_neg hii] at this
      norm_num at this
  · simp only [xpar] at hx
    obtain ⟨T, hT⟩ := hcov u
    have := congrFun hx (Sum.inl (T, i))
    simp [xui, xbar, hT] at this
  · simp only [xpar] at hx
    obtain ⟨T, hT⟩ := hcov u'
    have := congrFun hx (Sum.inl (T, i'))
    simp [xui, xbar, hT] at this
  · simp only [xpar] at hx
    have : h.val = h'.val := by
      apply code_eq_of (k := kk n) h.2 h'.2
      intro j
      have := congrFun hx (Sum.inr j)
      simpa [xbar] using this
    rw [Fin.ext this]

/-- The gadget point set has `|X| = ℓ (|U| + 1)` elements (arXiv:2602.16311v1, proof of
Theorem 6.2, p. 19, `ln |X| = ln(ℓ(|U| + 1))`). -/
theorem card_Xsc {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T) :
    (Xsc fam).ncard = ll n * (n + 1) := by
  rw [← xpar_range fam, Set.ncard_range_of_injective (xpar_inj fam hcov)]
  simp
  ring

end IdentifyControl

open IdentifyControl SCX

theorem solution {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T) :
    (Xsc fam).ncard = ll n * (n + 1) :=
  IdentifyControl.card_Xsc fam hcov
