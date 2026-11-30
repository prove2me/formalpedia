-- Prove2me | solution 1 for ClassNumberFormula.kroneckerSymbol_eq_zero_or_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:48:42.322919+00:00
-- url     : https://prove2.me/submissions/282dc5ed-162a-491f-afb8-66e90d484686

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false
set_option linter.style.haveILetI false

open ClassNumberFormula

private lemma int_mul_mem_zero_one_neg
    {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    a * b = 0 ∨ a * b = 1 ∨ a * b = -1 := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]

private lemma int_pow_mem_zero_one_neg
    {a : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (n : ℕ) :
    a ^ n = 0 ∨ a ^ n = 1 ∨ a ^ n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      exact int_mul_mem_zero_one_neg ih ha

private lemma legendreSym_mem (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases h : (a : ZMod p) = 0
  · left
    exact (legendreSym.eq_zero_iff (p := p) a).mpr h
  · exact (legendreSym.eq_one_or_neg_one (p := p) h).elim
      (fun h1 => Or.inr (Or.inl h1)) (fun h1 => Or.inr (Or.inr h1))

private lemma jacobiSym_mem (a : ℤ) (b : ℕ) :
    jacobiSym a b = 0 ∨ jacobiSym a b = 1 ∨ jacobiSym a b = -1 := by
  classical
  rw [jacobiSym]
  refine List.prod_induction (fun z : ℤ => z = 0 ∨ z = 1 ∨ z = -1)
    (fun x y hx hy => int_mul_mem_zero_one_neg hx hy)
    (Or.inr (Or.inl rfl))
    (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp hx
      haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
      exact legendreSym_mem p a)

private lemma kroneckerTwo_mem (d : ℤ) :
    kroneckerTwo d = 0 ∨ kroneckerTwo d = 1 ∨ kroneckerTwo d = -1 := by
  simpa [kroneckerTwo] using ZMod.isQuadratic_χ₈ (d : ZMod 8)

theorem solution (d : ℤ) (m : ℕ) :
    kroneckerSymbol d m = 0 ∨ kroneckerSymbol d m = 1 ∨ kroneckerSymbol d m = -1 := by
  unfold kroneckerSymbol
  split_ifs with h0 h1
  · -- m = 0 and d = ±1 → value 1
    right; left; rfl
  · -- m = 0 and not ±1 → value 0
    left; rfl
  · -- m ≠ 0
    exact int_mul_mem_zero_one_neg
      (int_pow_mem_zero_one_neg (kroneckerTwo_mem d) _)
      (jacobiSym_mem d _)
