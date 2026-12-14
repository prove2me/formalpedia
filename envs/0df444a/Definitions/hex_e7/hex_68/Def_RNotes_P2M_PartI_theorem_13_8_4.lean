-- Prove2me | Definitions.hex_e7.hex_68.Def_RNotes_P2M_PartI_theorem_13_8_4
-- name    : RNotes_P2M_PartI_theorem_13_8_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:33:35.362204+00:00
-- url     : https://prove2.me/theorems/e7689d66-dc74-5581-9895-a07edd16138f
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_8_4
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_8_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_8_4 of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_22.hex_57.Def_RamanujanLostNotebook_PartI_ch13_ch13PBar
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_8_4`

Title: Recurrence with the barred polynomial.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.4, p. 300, eq. (13.8.6).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

private lemma g1384_zero (x : ℂ) (n j : ℕ) (h : n < j) :
    ch13Gaussian x n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [ch13Gaussian]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [ch13Gaussian, ih j (by omega), ih (j+1) (by omega)]
      ring

private lemma g1384_left (x : ℂ) (n j : ℕ) :
    ch13Gaussian x (n+1) (j+1) =
      ch13Gaussian x n j + x ^ (j+1) * ch13Gaussian x n (j+1) := by
  rw [ch13Gaussian]

private lemma g1384_colzero (x : ℂ) (n : ℕ) :
    ch13Gaussian x n 0 = 1 := by
  cases n <;> simp [ch13Gaussian]

private lemma g1384_pascal (x : ℂ) (n j : ℕ) (h : j ≤ n) :
    ch13Gaussian x (n+1) (j+1) =
      ch13Gaussian x n (j+1) + x ^ (n-j) * ch13Gaussian x n j := by
  induction n generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    simp [ch13Gaussian]
  | succ n ih =>
    by_cases hj : j = n+1
    · subst j
      rw [ch13Gaussian, g1384_zero x (n+1) (n+2) (by omega)]
      simp
    · have hj' : j ≤ n := by omega
      cases j with
      | zero =>
        have hL := g1384_left x n 0
        have hR := ih 0 (by omega)
        rw [g1384_colzero, pow_one] at hL
        rw [Nat.sub_zero, g1384_colzero, mul_one] at hR
        rw [g1384_left]
        simp only [g1384_colzero, Nat.sub_zero, mul_one, pow_one]
        rw [pow_succ]
        linear_combination -hL + x * hR
      | succ j =>
        have h₁ := ih j (by omega)
        have h₂ := ih (j+1) (by omega)
        have he : n-j = n-(j+1)+1 := by omega
        have he' : n+1-(j+1) = n-j := by omega
        rw [g1384_left, he']
        calc
          _ = (ch13Gaussian x n (j+1) + x^(n-j)*ch13Gaussian x n j) +
                x^(j+1+1) * (ch13Gaussian x n (j+1+1) +
                  x^(n-(j+1))*ch13Gaussian x n (j+1)) := by
                    rw [← h₁, ← h₂]
          _ = (ch13Gaussian x n (j+1) + x^(j+1+1)*ch13Gaussian x n (j+1+1)) +
                x^(n-j)*(ch13Gaussian x n j +
                  x^(j+1)*ch13Gaussian x n (j+1)) := by
                    rw [he, pow_succ, pow_succ x (j+1)]
                    ring
          _ = _ := by
            rw [← g1384_left x n (j+1), ← g1384_left x n j]

private lemma prod1384_shift (q a : ℂ) (n j : ℕ) :
    (∏ h ∈ Finset.Ico (j+1) (n+1), (1+a*q^(2*h+1))) =
      ∏ h ∈ Finset.Ico j n, (1+(a*q^2)*q^(2*h+1)) := by
  symm
  apply Finset.prod_bij (fun h _ => h+1)
  · intro h hh
    simp only [Finset.mem_Ico] at hh ⊢
    omega
  · intro h hh i hi he
    omega
  · intro h hh
    simp only [Finset.mem_Ico] at hh
    refine ⟨h-1, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro h hh
    have he : 2*(h+1)+1 = 2*h+1+2 := by omega
    rw [he, pow_add]
    ring

private lemma prod1384_extend (q a : ℂ) (n j : ℕ) (hj : j ≤ n) :
    (∏ h ∈ Finset.Ico j (n+1), (1+a*q^(2*h+1))) =
      (∏ h ∈ Finset.Ico j n, (1+a*q^(2*h+1))) * (1+a*q^(2*n+1)) := by
  have he : Finset.Ico j (n+1) = insert n (Finset.Ico j n) := by
    ext h
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [he, Finset.prod_insert (by simp)]
  ring

theorem theorem_13_8_4 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    ch13P q (n + 1) a - (1 + a * q ^ (2 * n + 1)) * ch13P q n a =
      q ^ (2 * n + 2) * ch13PBar q n (a * q ^ 2) := by
  classical
  let x : ℂ := q^2
  let F : ℕ → ℂ := fun j => ∏ h ∈ Finset.Ico j (n+1), (1+a*q^(2*h+1))
  let G : ℕ → ℂ := fun j => ch13Gaussian x n j * q^(2*j) * F j
  let H : ℕ → ℂ := fun j => ch13Gaussian x n j * q^(2*(n+1)) * F (j+1)
  have hs : (∑ j ∈ Finset.range (n+2), ch13Gaussian x (n+1) j * q^(2*j) * F j) =
      (∑ j ∈ Finset.range (n+2), G j) + ∑ j ∈ Finset.range (n+1), H j := by
    let A : ℕ → ℂ := fun j => ch13Gaussian x (n+1) j * q^(2*j) * F j
    change (∑ j ∈ Finset.range (n+2), A j) = _
    have ht : (∑ j ∈ Finset.range (n+1), A (j+1)) =
        ∑ j ∈ Finset.range (n+1), (G (j+1) + H j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      dsimp [A]
      rw [g1384_pascal x n j hj']
      dsimp [G, H, x]
      have he : 2*(n-j)+2*(j+1) = 2*(n+1) := by omega
      have hp : (q^2)^(n-j) * q^(2*(j+1)) = q^(2*(n+1)) := by
        rw [← pow_mul, ← pow_add, he]
      calc
        _ = ch13Gaussian (q^2) n (j+1) * q^(2*(j+1)) * F (j+1) +
            ch13Gaussian (q^2) n j * ((q^2)^(n-j) * q^(2*(j+1))) * F (j+1) := by ring
        _ = _ := by rw [hp]
    have hA : A 0 = G 0 := by
      simp [A, G, g1384_colzero]
    rw [Finset.sum_range_succ' A (n+1), Finset.sum_range_succ' G (n+1),
      ht, Finset.sum_add_distrib, hA]
    ring
  have hg : (∑ j ∈ Finset.range (n+2), G j) =
      (∑ j ∈ Finset.range (n+1), ch13Gaussian x n j * q^(2*j) *
        ∏ h ∈ Finset.Ico j n, (1+a*q^(2*h+1))) * (1+a*q^(2*n+1)) := by
    rw [Finset.sum_range_succ, Finset.sum_mul]
    have hz : G (n+1) = 0 := by
      dsimp [G]
      rw [g1384_zero x n (n+1) (by omega)]
      ring
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [G, F]
    rw [prod1384_extend q a n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    ring
  have hh : (∑ j ∈ Finset.range (n+1), H j) =
      q^(2*n+2) * ∑ j ∈ Finset.range (n+1), ch13Gaussian x n j *
        ∏ h ∈ Finset.Ico j n, (1+(a*q^2)*q^(2*h+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [H, F]
    rw [prod1384_shift]
    have he : 2*(n+1) = 2*n+2 := by omega
    rw [he]
    ring
  unfold ch13P ch13PBar
  change qPochInf x x * (∑ j ∈ Finset.range (n+2), ch13Gaussian x (n+1) j * q^(2*j) * F j) - _ = _
  rw [hs, hg, hh]
  dsimp [x]
  ring
end RamanujanLostNotebook.PartI


