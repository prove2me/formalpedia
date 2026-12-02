-- Prove2me | Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
-- name    : Besicovitch_Certificates_RadicalInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:13:57.440707+00:00
-- url     : https://prove2.me/theorems/3f18954e-886e-51a8-adb9-5a7296c9f2b9
-- title:
--   Radical Interval
-- statement:
--   Definitions and structural lemmas for Radical Interval, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Set
namespace Besicovitch
inductive RadicalExpression (n : ℕ) where
  | var : Fin n → RadicalExpression n
  | constant : ℚ → RadicalExpression n
  | add : RadicalExpression n → RadicalExpression n → RadicalExpression n
  | neg : RadicalExpression n → RadicalExpression n
  | mul : RadicalExpression n → RadicalExpression n → RadicalExpression n
  | inv : RadicalExpression n → RadicalExpression n
  | sqrt : RadicalExpression n → ℚ → ℚ → RadicalExpression n
namespace RadicalExpression
noncomputable def eval {n : ℕ} : RadicalExpression n → (Fin n → ℝ) → ℝ
  | .var i, x => x i
  | .constant q, _ => q
  | .add f g, x => f.eval x + g.eval x
  | .neg f, x => -f.eval x
  | .mul f g, x => f.eval x * g.eval x
  | .inv f, x => (f.eval x)⁻¹
  | .sqrt f _ _, x => Real.sqrt (f.eval x)
def enclosure {n : ℕ} : RadicalExpression n → (Fin n → RationalInterval) →
    Option RationalInterval
  | .var i, X => some (X i)
  | .constant q, _ => some (.singleton q)
  | .add f g, X => do
      let I ← f.enclosure X
      let J ← g.enclosure X
      return I.add J
  | .neg f, X => do
      let I ← f.enclosure X
      return I.neg
  | .mul f g, X => do
      let I ← f.enclosure X
      let J ← g.enclosure X
      return I.mul J
  | .inv f, X => do
      let I ← f.enclosure X
      if h : 0 < I.lower ∨ I.upper < 0 then return I.inv h else none
  | .sqrt f lower upper, X => do
      let I ← f.enclosure X
      if h : 0 ≤ I.lower ∧ 0 ≤ lower ∧ lower ≤ upper ∧
          lower * lower ≤ I.lower ∧ I.upper ≤ upper * upper then
        return ⟨lower, upper, h.2.2.1⟩
      else none
def enclosureWithin {n : ℕ} (f : RadicalExpression n) (X : Fin n → RationalInterval)
    (target : RationalInterval) : Option RationalInterval := do
  let I ← f.enclosure X
  if target.lower ≤ I.lower ∧ I.upper ≤ target.upper then some target else none
def certifiesWithin {n : ℕ} (f : RadicalExpression n) (X : Fin n → RationalInterval)
    (target : RationalInterval) : Bool :=
  match f.enclosure X with
  | none => false
  | some I => decide (target.lower ≤ I.lower ∧ I.upper ≤ target.upper)
end RadicalExpression
end Besicovitch


