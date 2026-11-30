-- Prove2me | Definitions.hex_9e.hex_97.Def_B66P0101
-- name    : B66P0101
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:13:35.894403+00:00
-- url     : https://prove2.me/theorems/9e977aa8-aeb1-58a4-9f19-2169eb5d6e6b
-- title:
--   Budgeted adaptive tests of a hidden subset
-- statement:
--   An internal node inspects a position and branches on membership. A leaf gives the probability of reporting empty. A finite probability mixture of such trees represents a randomized test. Error must be small both on empty input and on every allowed nonempty input.
-- source:
--   Formalized research result, inventory entry P01-01.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace HiddenSetTest
abbrev Input (M : ℕ) := Finset (Fin M)
inductive Tree (M : ℕ) where
  | leaf (p : Set.Icc (0:ℝ) 1)
  | ask (i : Fin M) (hit nohit : Tree M)
def depth {M : ℕ} : Tree M → ℕ
  | .leaf _ => 0
  | .ask _ a b => max (depth a) (depth b)+1
def miss {M : ℕ} (x : Input M) : Tree M → ℝ
  | .leaf p => p
  | .ask i a b => if i ∈ x then miss x a else miss x b
/- A leaf value is the probability of outputting “empty”. A finite mixture of trees allows arbitrary randomization and arbitrary adaptation. -/
def feasible (M t q : ℕ) (E : ℝ) : Prop := ∃ (I : Type) (s : Finset I) (w : I → ℝ) (d : I → Tree M),
  (∀ i ∈ s, 0≤w i) ∧ (∑ i ∈ s, w i)=1 ∧ (∀ i ∈ s, depth (d i)≤q) ∧
  1-(∑ i ∈ s, w i*miss ∅ (d i))≤E ∧ ∀ x : Input M, t≤x.card → (∑ i ∈ s, w i*miss x (d i))≤E
noncomputable def ratio (M t q : ℕ) : ℝ := ((M-t).choose q:ℝ)/(M.choose q:ℝ)
def layer (M s : ℕ) : Finset (Input M) := Finset.univ.powersetCard s
end HiddenSetTest


