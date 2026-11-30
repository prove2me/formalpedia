-- Prove2me | Definitions.hex_34.hex_3c.Def_ALMC_022
-- name    : ALMC_022
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:26:56.358328+00:00
-- url     : https://prove2.me/theorems/343c7b12-055e-419f-92fd-c3255b08b8ca
-- title:
--   Almost-linear modular composition library, part 022
-- statement:
--   Part `ALMC_022` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.PF.PolyALGuard` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_020`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_e4.hex_28.Def_ALMC_020

section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem listSum_eq (l : List ℕ) : (l.flatMap fun a => List.replicate a true).length = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem listSum_pt' {l : γ → List ℕ} (hl : ComputableTidilyInPolyTime l encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => (l x).sum) encIn encUnary := by
  have e : (fun x => (l x).sum) = fun x => ((l x).flatMap fun a => List.replicate a true).length :=
    funext fun x => (listSum_eq _).symm
  rw [e]
  have h : ComputableTidilyInPolyTime (fun x => (l x).flatMap fun a => List.replicate a true) encIn
      (encList encBool) :=
    ComputableTidilyInPolyTime.flatMapWithInput hl
      (ComputableTidilyInPolyTime.replicate (by fun_prop) (ComputableTidilyInPolyTime.const true))
  exact length_pt' h
theorem guard_pt {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {G : α → Bool}
    {f : α → β} {d : β} {g : γ → α}
    (h : ComputableTidilyInPolyTime (fun a => if G a then f a else d) encA encB)
    (hg : ComputableTidilyInPolyTime g encIn encA) (hG : ∀ x, G (g x) = true) :
    ComputableTidilyInPolyTime (fun x => f (g x)) encIn encB := by
  have e : (fun x => f (g x)) = fun x => (fun a => if G a then f a else d) (g x) :=
    funext fun x => by simp [hG x]
  rw [e]
  exact h.comp hg
end
def esOK (N : ℕ) (es : List ℕ) : Bool := decide (cpowN 2 (es.length + es.sum) (N + 1) ≤ N)
theorem esOK_iff (N : ℕ) (es : List ℕ) : esOK N es = true ↔ 2 ^ (es.length + es.sum) ≤ N := by
  unfold esOK cpowN
  rw [decide_eq_true_iff]
  constructor
  · intro h
    rcases le_total (2 ^ (es.length + es.sum)) (N + 1) with h' | h'
    · rw [min_eq_left h'] at h; exact h
    · rw [min_eq_right h'] at h; omega
  · intro h; exact (min_le_left _ _).trans h
theorem esOK_pt' {γ : Type} {encIn : γ ↪ List Bool} {N : γ → ℕ} {es : γ → List ℕ}
    (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => esOK (N x) (es x)) encIn encBool := by
  have h1 := length_pt' hes
  have h2 := listSum_pt' hes
  show ComputableTidilyInPolyTime (fun x =>
    decide (cpowN 2 ((es x).length + (es x).sum) (N x + 1) ≤ N x)) encIn encBool
  exact ComputableTidilyInPolyTime.unary_le' (cpowN_pt' (by fun_prop) (by fun_prop) (by fun_prop)) hN
theorem two_pow_sum_eq {N : ℕ} {es : List ℕ} (h : esOK N es = true) :
    cpowN 2 es.sum (N + 1) = 2 ^ es.sum := by
  rw [esOK_iff] at h
  exact cpowN_eq ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans (h.trans (by omega)))
end AlmostLinearModComp.Composition.PF
end


