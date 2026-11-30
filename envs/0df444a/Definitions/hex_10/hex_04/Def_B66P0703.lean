-- Prove2me | Definitions.hex_10.hex_04.Def_B66P0703
-- name    : B66P0703
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:32:07.584291+00:00
-- url     : https://prove2.me/theorems/1004a5ec-e751-411c-8fa1-b69fcfae8a90
-- title:
--   Closed binary path distributions and conserved start-tagged edge flows
-- statement:
--   Paths are full words of n+1 binary states. Each nonnegative start-tagged mass is supported on paths whose initial and final state match the tag; the two masses have total one. Adjacent pair tables are listed in reverse chronological order.
-- source:
--   Formalized research result, inventory entry P07-03.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace CyclicBinaryMarginals
noncomputable section
abbrev Table := Bool → Bool → ℝ
abbrev Mass := Bool → ℝ

def row (T : Table) (a : Bool) := T a false + T a true
def col (T : Table) (b : Bool) := T false b + T true b

def Path : Nat → Type | 0 => Bool | n+1 => Path n × Bool
instance finitePath (n : Nat) : Fintype (Path n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ n ih => exact inferInstanceAs (Fintype (Path n × Bool))

def last : {n : Nat} → Path n → Bool | 0,p => p | _+1,p => p.2

def prefixMass {n : Nat} (w : Path (n+1) → ℝ) (p : Path n) : ℝ := w (p,false)+w (p,true)

def endMass {n : Nat} (w : Path n → ℝ) (a : Bool) : ℝ := ∑ p : Path n, if last p=a then w p else 0

def edgeMass {n : Nat} (w : Path (n+1) → ℝ) (a b : Bool) : ℝ := ∑ p : Path n, if last p=a then w (p,b) else 0

/-- Edges are listed last-to-first to make projection to a prefix a list tail. -/
def edges : (n : Nat) → (Path n → ℝ) → List Table
  | 0,_ => [] | n+1,w => edgeMass w :: edges n (prefixMass w)

def initialMass : (n : Nat) → (Path n → ℝ) → Mass
  | 0,w => w | n+1,w => initialMass n (prefixMass w)

/-- Adjoining a local edge table requires only conservation at the joining binary state. -/
inductive Flow (s : Mass) : List Table → Mass → Prop where
  | nil : Flow s [] s
  | step {ts : List Table} {T : Table} : Flow s ts (row T) → (∀ a b, 0 ≤ T a b) → Flow s (T::ts) (col T)

def atom (a : Bool) (v : ℝ) : Mass := fun b => if b=a then v else 0

/-- Two tagged flows, for the initial bit false/true, recover the observed table by addition.
Each tagged path distribution has its prescribed mass at the same bit at both endpoints. -/
def closedWitness (n : Nat) (T : List Table) : Prop :=
  ∃ (v : Mass) (w : Bool → Path n → ℝ), (∀ a, 0 ≤ v a) ∧ v false+v true=1 ∧
  (∀ a p, 0 ≤ w a p) ∧ (∀ a, initialMass n (w a)=atom a (v a) ∧ endMass (w a)=atom a (v a)) ∧
  T = List.zipWith (fun (A B : Table) i j => A i j + B i j) (edges n (w false)) (edges n (w true))

def closedFlows (n : Nat) (T : List Table) : Prop :=
  ∃ (v : Mass) (F : Bool → List Table), (∀ a, 0 ≤ v a) ∧ v false+v true=1 ∧
  (∀ a, (F a).length=n ∧ Flow (atom a (v a)) (F a) (atom a (v a))) ∧
  T = List.zipWith (fun (A B : Table) i j => A i j + B i j) (F false) (F true)

end
end CyclicBinaryMarginals


