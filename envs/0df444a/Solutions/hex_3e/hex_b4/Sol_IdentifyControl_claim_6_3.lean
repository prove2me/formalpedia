-- Prove2me | solution 1 for IdentifyControl.claim_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:57:14.166214+00:00
-- url     : https://prove2.me/submissions/e70bc66f-5b93-4c35-9754-df7a666c1cc3

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

/-! # Claim 6.3 of the proof of Theorem 6.2 -/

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

/-- **Claim 6.3** (arXiv:2602.16311v1, proof of Theorem 6.2, p. 18). -/
theorem claim_6_3 {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (Arc n r)) :
    IsIdentifying (Xsc fam) S ↔
      (∀ j : Fin (kk n), Sum.inr j ∈ S) ∧
      ∀ i : Fin (ll n), ∀ u : Fin n, ∃ T, u ∈ fam T ∧ Sum.inl (T, i) ∈ S := by
  constructor
  · intro hS
    refine ⟨fun j => ?_, fun i u => ?_⟩
    · have h0 : xbar n r 0 ∈ Xsc fam := Or.inr ⟨0, by unfold ll; positivity, rfl⟩
      have h1 : xbar n r (2 ^ j.val) ∈ Xsc fam :=
        Or.inr ⟨2 ^ j.val, Nat.pow_lt_pow_right (by norm_num) j.2, rfl⟩
      have hne : xbar n r 0 ≠ xbar n r (2 ^ j.val) := by
        intro h
        have := congrFun h (Sum.inr j)
        simp [xbar, Nat.testBit_two_pow_self] at this
      obtain ⟨e, he, hd⟩ := hS _ h0 _ h1 hne
      rcases e with ⟨T, i⟩ | j'
      · simp [xbar] at hd
      · have : j' = j := by
          by_contra hjj
          apply hd
          simp only [xbar, Nat.zero_testBit, Bool.false_eq_true, if_false]
          rw [Nat.testBit_two_pow_of_ne (fun h => hjj (Fin.ext h.symm))]
          simp
        subst this; exact he
    · obtain ⟨T, hT⟩ := hcov u
      have h0 : xui fam u i ∈ Xsc fam := Or.inl ⟨u, i, rfl⟩
      have h1 : xbar n r u.val ∈ Xsc fam := Or.inr ⟨u.val, lt_ll u, rfl⟩
      have hne : xui fam u i ≠ xbar n r u.val := by
        intro h
        have := congrFun h (Sum.inl (T, i))
        simp [xui, xbar, hT] at this
      obtain ⟨e, he, hd⟩ := hS _ h0 _ h1 hne
      rcases e with ⟨T', i'⟩ | j'
      · simp only [xui, xbar] at hd
        by_cases hc : i' = i ∧ u ∈ fam T'
        · obtain ⟨rfl, hu⟩ := hc; exact ⟨T', hu, he⟩
        · simp [hc] at hd
      · simp [xui, xbar] at hd
  · rintro ⟨hj, hc⟩ x hx x' hx' hne
    -- if the codes differ, an arc `e'_j` separates
    by_cases hcode : ∃ j : Fin (kk n), x (Sum.inr j) ≠ x' (Sum.inr j)
    · obtain ⟨j, hj'⟩ := hcode
      exact ⟨_, hj j, hj'⟩
    push_neg at hcode
    rcases hx with ⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩ <;> rcases hx' with ⟨u', i', rfl⟩ | ⟨h', hh', rfl⟩
    · have huu : u.val = u'.val := code_eq_of (lt_ll u) (lt_ll u') (fun j => hcode j)
      have hu : u = u' := Fin.ext huu
      subst hu
      have hii : i ≠ i' := fun h => hne (by rw [h])
      obtain ⟨T, hT, hS⟩ := hc i u
      refine ⟨_, hS, ?_⟩
      simp [xui, hT, hii]
    · have huh : u.val = h' := code_eq_of (lt_ll u) hh' (fun j => hcode j)
      obtain ⟨T, hT, hS⟩ := hc i u
      refine ⟨_, hS, ?_⟩
      simp [xui, xbar, hT]
    · have huh : h = u'.val := code_eq_of hh (lt_ll u') (fun j => hcode j)
      obtain ⟨T, hT, hS⟩ := hc i' u'
      refine ⟨_, hS, ?_⟩
      simp [xui, xbar, hT]
    · have : h = h' := code_eq_of hh hh' (fun j => hcode j)
      subst this; exact absurd rfl hne

end IdentifyControl

open IdentifyControl SCX

theorem solution {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (Arc n r)) :
    IsIdentifying (Xsc fam) S ↔
      (∀ j : Fin (kk n), Sum.inr j ∈ S) ∧
      ∀ i : Fin (ll n), ∀ u : Fin n, ∃ T, u ∈ fam T ∧ Sum.inl (T, i) ∈ S :=
  IdentifyControl.claim_6_3 fam hcov S
