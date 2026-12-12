-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.prodExcept_eq_mul_except2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:08:09.796716+00:00
-- url     : https://prove2.me/submissions/57255186-3f7f-4a6f-84fe-674cfbfd31e2

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x i n = x j * prodExcept2 x i j n := by
  have lt : ∀ m : Nat, m < j → prodExcept x i m = prodExcept2 x i j m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have h1 : m + 1 ≠ j := by omega
      simp [prodExcept, prodExcept2, ih (by omega), h1]
  intro n
  induction n with
  | zero => intro h1 h2; omega
  | succ n ih =>
    intro h1 h2
    have hni : ¬ (n + 1 = i) := by omega
    by_cases h : j = n + 1
    · subst h
      have e := lt n (Nat.lt_succ_self n)
      show prodExcept x i n * (if n + 1 = i then 1 else x (n+1)) = x (n+1) * (prodExcept2 x i (n+1) n * (if n + 1 = i ∨ n + 1 = n + 1 then 1 else x (n+1)))
      rw [if_neg hni, e]; simp [Int.mul_comm]
    · have h3 : ¬ (n + 1 = j) := fun e => h e.symm
      have e := ih h1 (by omega)
      show prodExcept x i n * (if n + 1 = i then 1 else x (n+1)) = x j * (prodExcept2 x i j n * (if n + 1 = i ∨ n + 1 = j then 1 else x (n+1)))
      have h4 : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
      rw [if_neg hni, if_neg h4, e, Int.mul_assoc]
