-- Prove2me | Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
-- name    : Besicovitch_Certificates_RationalInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:12:23.477837+00:00
-- url     : https://prove2.me/theorems/29434a05-830a-5760-9137-658b6104ca1e
-- title:
--   Rational Interval
-- statement:
--   Definitions and structural lemmas for Rational Interval, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Set
namespace Besicovitch
structure RationalInterval where
  /-- The lower rational endpoint. -/
  lower : ℚ
  /-- The upper rational endpoint. -/
  upper : ℚ
  lower_le_upper : lower ≤ upper
namespace RationalInterval
def Contains (I : RationalInterval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ x ∧ x ≤ (I.upper : ℝ)
def singleton (q : ℚ) : RationalInterval :=
  ⟨q, q, le_rfl⟩
def add (I J : RationalInterval) : RationalInterval :=
  ⟨I.lower + J.lower, I.upper + J.upper, add_le_add I.lower_le_upper J.lower_le_upper⟩
def neg (I : RationalInterval) : RationalInterval :=
  ⟨-I.upper, -I.lower, neg_le_neg I.lower_le_upper⟩
def mul (I J : RationalInterval) : RationalInterval where
  lower := min (min (I.lower * J.lower) (I.lower * J.upper))
    (min (I.upper * J.lower) (I.upper * J.upper))
  upper := max (max (I.lower * J.lower) (I.lower * J.upper))
    (max (I.upper * J.lower) (I.upper * J.upper))
  lower_le_upper :=
    (min_le_left _ _).trans <| (min_le_left _ _).trans <|
      (le_max_left _ _).trans (le_max_left _ _)
def pow (I : RationalInterval) : ℕ → RationalInterval
  | 0 => singleton 1
  | n + 1 => (pow I n).mul I
def inv (I : RationalInterval) (h : 0 < I.lower ∨ I.upper < 0) : RationalInterval where
  lower := 1 / I.upper
  upper := 1 / I.lower
  lower_le_upper := by
    rcases h with h | h
    · exact one_div_le_one_div_of_le h I.lower_le_upper
    · exact one_div_le_one_div_of_neg_of_le h I.lower_le_upper
end RationalInterval
inductive RationalExpression (n : ℕ) where
  | var : Fin n → RationalExpression n
  | constant : ℚ → RationalExpression n
  | add : RationalExpression n → RationalExpression n → RationalExpression n
  | neg : RationalExpression n → RationalExpression n
  | mul : RationalExpression n → RationalExpression n → RationalExpression n
  | inv : RationalExpression n → RationalExpression n
namespace RationalExpression
noncomputable def eval {n : ℕ} : RationalExpression n → (Fin n → ℝ) → ℝ
  | var i, x => x i
  | constant q, _ => q
  | add f g, x => f.eval x + g.eval x
  | neg f, x => -f.eval x
  | mul f g, x => f.eval x * g.eval x
  | inv f, x => (f.eval x)⁻¹
def enclosure {n : ℕ} : RationalExpression n → (Fin n → RationalInterval) →
    Option RationalInterval
  | var i, X => some (X i)
  | constant q, _ => some (.singleton q)
  | add f g, X => do
      let I ← f.enclosure X
      let J ← g.enclosure X
      return I.add J
  | neg f, X => do
      let I ← f.enclosure X
      return I.neg
  | mul f g, X => do
      let I ← f.enclosure X
      let J ← g.enclosure X
      return I.mul J
  | inv f, X => do
      let I ← f.enclosure X
      if h : 0 < I.lower ∨ I.upper < 0 then return I.inv h else none
end RationalExpression
end Besicovitch


