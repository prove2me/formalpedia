-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_25_lift_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:27:27.161228+00:00
-- url     : https://prove2.me/submissions/e6900d68-9dee-4c8d-ac5e-0e58fa0dcae2

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (f : (Fin n → Bool) → ℂ) (a b m k : Fin n) (hab : a ≠ b)
    (ham : a ≠ m) (hbm : b ≠ m) (hak : a ≠ k) (hbk : b ≠ k) (hmk : m ≠ k)
    (hZ : ∀ x, f x ≠ 0 → x a ≠ x m ∧ x b ≠ x m)
    (s : ℂ) (hs : s ≠ 0) (G : Bool → Bool → ℂ)
    (H : ({i : Fin n // i ≠ a ∧ i ≠ b ∧ i ≠ m ∧ i ≠ k} → Bool) → ℂ)
    (hc : ∀ x : Fin n → Bool,
      f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) =
        G (x m) (x k) * H (fun i => x i.1)) :
    (∀ x : Fin n → Bool,
      f x = (if x a = !x m ∧ x b = !x m then G (x m) (x k) / (if x m then 1 else -s) else 0) *
        H (fun i => x i.1)) ∧
    Fintype.card {i : Fin n // i ≠ a ∧ i ≠ b ∧ i ≠ m ∧ i ≠ k} = n - 4 := by
  have hma : m ≠ a := Ne.symm ham
  have hmb : m ≠ b := Ne.symm hbm
  have hupd_m : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c m = x m := by
    intro x c; rw [Function.update_of_ne hmb, Function.update_of_ne hma]
  have hupd_a : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c a = c := by
    intro x c; rw [Function.update_of_ne hab, Function.update_self]
  have kill : ∀ (x : Fin n → Bool) (c : Bool), c = x m →
      f (Function.update (Function.update x a c) b c) = 0 := by
    intro x c hc
    by_contra h
    apply (hZ _ h).1
    rw [hupd_a, hupd_m, hc]
  have formula : ∀ x : Fin n → Bool,
      f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) =
        (if x m then 1 else -s) *
          f (Function.update (Function.update x a (!x m)) b (!x m)) := by
    intro x
    rcases hx : x m with _ | _
    · rw [kill x false hx.symm]; simp
    · rw [kill x true hx.symm]; simp
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx : x a = !x m ∧ x b = !x m
    · rw [if_pos hx]
      have hself : Function.update (Function.update x a (!x m)) b (!x m) = x := by
        have e : Function.update (Function.update x a (!x m)) b (!x m) =
            Function.update (Function.update x a (x a)) b (x b) := by rw [hx.1, hx.2]
        rw [e, Function.update_eq_self, Function.update_eq_self]
      have key := (formula x).symm.trans (hc x)
      rw [hself] at key
      have hu : (if x m = true then (1 : ℂ) else -s) ≠ 0 := by
        split_ifs
        · exact one_ne_zero
        · exact neg_ne_zero.mpr hs
      rw [div_mul_eq_mul_div, ← key]
      field_simp
    · rw [if_neg hx, zero_mul]
      by_contra h
      apply hx
      have h1 := (hZ x h).1
      have h2 := (hZ x h).2
      constructor
      · revert h1; cases x a <;> cases x m <;> simp
      · revert h2; cases x b <;> cases x m <;> simp
  · rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun i : Fin n => i ≠ a ∧ i ≠ b ∧ i ≠ m ∧ i ≠ k) =
        Finset.univ \ {a, b, m, k} := by
      ext i; simp
    rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [Finset.card_insert_of_notMem (by simp [hab, ham, hak]),
      Finset.card_insert_of_notMem (by simp [hbm, hbk]),
      Finset.card_insert_of_notMem (by simp [hmk]), Finset.card_singleton]
