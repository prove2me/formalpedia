-- Prove2me | Definitions.hex_ea.hex_44.Def_B66P0504
-- name    : B66P0504
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:31:57.680639+00:00
-- url     : https://prove2.me/theorems/ea44cad9-2213-5602-b199-c3575a822ae1
-- title:
--   Binary label sets with disjoint even dependency blocks
-- statement:
--   An atom indexes an outside singleton or one pair within a block. Feasibility imposes parity on the whole block, not on each pair. Weights are arbitrary real probabilities; absolute bias ignores constant labels.
-- source:
--   Formalized research result, inventory entry P05-04.

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi

namespace BlocksBias
/- Atoms either carry one unconstrained point or a pair from a prescribed even dependency block. Pair identities only index the support; labels may separate a pair. -/
abbrev Atom (q : ℕ) {k : ℕ} (r : Fin k → ℕ) := Fin q ⊕ (Σ i, Fin (r i))
abbrev Point (q : ℕ) {k : ℕ} (r : Fin k → ℕ) := Fin q ⊕ (Σ i, Fin (r i)) × Bool
def atom {q k : ℕ} {r : Fin k → ℕ} : Point q r → Atom q r
  | .inl x => .inl x
  | .inr p => .inr p.1
def group {q k : ℕ} {r : Fin k → ℕ} : Point q r → Option (Fin k)
  | .inl _ => none
  | .inr p => some p.1.1
def value {q k : ℕ} {r : Fin k → ℕ} : Point q r → ℕ
  | .inl _ => 2
  | .inr _ => 1
def admissible {q k : ℕ} {r : Fin k → ℕ} (s : Finset (Point q r)) :=
  ∀ i, Even ((s.filter fun x => group x=some i).card)
abbrev V (q : ℕ) {k : ℕ} (r : Fin k → ℕ) := Point q r → ZMod 2
def relation (q : ℕ) {k : ℕ} (r : Fin k → ℕ) (i : Fin k) : V q r :=
  fun x => if group x=some i then 1 else 0
def relations (q : ℕ) {k : ℕ} (r : Fin k → ℕ) := Submodule.span (ZMod 2) (Set.range (relation q r))
def descends {q k : ℕ} {r : Fin k → ℕ} (s : Finset (Point q r)) := ∃ f : (V q r ⧸ relations q r) →ₗ[ZMod 2] ZMod 2,
  ∀ v, f ((relations q r).mkQ v)=∑ x ∈ s,v x
def capacity (q : ℕ) {k : ℕ} (r : Fin k → ℕ) : ℕ := q+∑ i, r i
def risk {q k : ℕ} (r : Fin k → ℕ) (E : ℝ) := ∃ w : Point q r → ℝ, (∀ x, 0≤w x) ∧ (∑ x, w x)=1 ∧
  ∀ s : Finset (Point q r), s.Nonempty → sᶜ.Nonempty → admissible s → |1-2*(∑ x ∈ s,w x)|≤E
end BlocksBias


