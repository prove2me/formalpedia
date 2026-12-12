-- Prove2me | Definitions.hex_50.hex_7e.Def_P06ReadDag
-- name    : P06ReadDag
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:16:03.832579+00:00
-- url     : https://prove2.me/theorems/507e7218-ed75-5614-8f9d-b7a3b0ad91e9
-- title:
--   Terminal masks and linear polynomial certificates for a shared binary query DAG
-- statement:
--   Each live clause at a terminal factors into its residual product and a signed mask. Every route to the terminal contains that mask, with none of the masked factors left over. This is the factor form of the common partial assignment condition for a read-once path and a clean clause. Satisfied clauses have zero coefficient.
-- source:
--   P06, shared terminal queries, 12 December 2026 at 17:15 UTC; complementary-guard variant.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace P06ReadDag
open MvPolynomial

abbrev P (I : Type) := MvPolynomial I (ZMod 2)
abbrev Step (I : Type) := I × Bool
variable {I T J : Type} {n : ℕ}

def weight (e : Step I) : P I := if e.2 then X e.1 else 1 + X e.1
def boolEq (i : I) : P I := X i * X i + X i

def indicator (p : List (Step I)) : P I := (p.map weight).prod

/-- `mask` lists signed decisions that all paths to this terminal make once.
    No variable uniformity between different terminals is required. -/
def Covers (mask p : List (Step I)) : Prop :=
  ∃ rest, p.Perm (mask ++ rest) ∧ ∀ z ∈ rest, z ∉ mask

inductive Node (I T : Type) (n : ℕ) where
  | output (t : T)
  | query (i : I) (lo hi : Fin n)

/-- Reverse topological order, so both successors are existing wires. -/
inductive Graph (I T : Type) : ℕ → Type where
  | empty : Graph I T 0
  | push {n : ℕ} : Graph I T n → Node I T n → Graph I T (n+1)

def fold {W : Type} (alg : ∀ {r : ℕ}, (Fin r → W) → Node I T r → W) :
    {s : ℕ} → Graph I T s → Fin s → W
  | _, .empty => Fin.elim0
  | _, .push d node =>
    let h := fold alg d
    Fin.cons (alg h node) h

def depth (h : Fin n → ℕ) : Node I T n → ℕ
  | .output _ => 0
  | .query _ a b => max (h a) (h b) + 1

variable [DecidableEq I] [DecidableEq T]

def factor (mask : List (Step I)) (e : Step I) : P I :=
  if e ∈ mask then 1 else weight e

/-- Only the specifications use structural paths. The arithmetic circuit uses `route`. -/
def paths (t : T) (h : Fin n → List (List (Step I))) : Node I T n → List (List (Step I))
  | .output u => if t = u then [[]] else []
  | .query i a b => (h a).map (List.cons (i,false)) ++ (h b).map (List.cons (i,true))

def route (t : T) (mask : List (Step I)) (h : Fin n → P I) : Node I T n → P I
  | .output u => if t = u then 1 else 0
  | .query i a b => factor mask (i,false) * h a + factor mask (i,true) * h b

/-- One live restricted clause consists of the removed false-literal factors
    and the residual product. A satisfied clause is skipped (zero coefficient). -/
structure Leaf (I J : Type) where
  mask : J → List (Step I)
  residual : J → P I
  clause : J → P I
  boolean : I → P I

variable [Fintype I] [Fintype J] [Fintype T]

def applySlots (a : J → P I) (b : I → P I) (f : J → P I) (g : I → P I) : P I :=
  (∑ j, a j * f j) + ∑ i, b i * g i

def Valid (D : Graph I T n) (r : Fin n) (F : J → P I) (A : T → Leaf I J) (d : ℕ) : Prop :=
  ∀ t, applySlots (A t).clause (A t).boolean (A t).residual boolEq = 1 ∧
    (∀ j, (A t).clause j = 0 ∨ (F j = indicator ((A t).mask j) * (A t).residual j ∧
      ∀ p ∈ fold (paths t) D r, Covers ((A t).mask j) p)) ∧
    (∀ j, ((A t).clause j).totalDegree ≤ d) ∧ (∀ i, ((A t).boolean i).totalDegree ≤ d)

def liftClauses (D : Graph I T n) (r : Fin n) (A : T → Leaf I J) (j : J) : P I :=
  ∑ t, fold (route t ((A t).mask j)) D r * (A t).clause j

def liftBooleans (D : Graph I T n) (r : Fin n) (A : T → Leaf I J) (i : I) : P I :=
  ∑ t, fold (route t []) D r * (A t).boolean i

def gates : {s : ℕ} → Graph I T s → ℕ
  | _, .empty => 0
  | _, .push d (.output _) => gates d
  | _, .push d (.query _ _ _) => gates d + 4

/-- Count binary arithmetic gates beyond the supplied coefficients. A query
    uses at most one complement, two products and one sum per run. Count
    multiplication and accumulation into the output for every slot. -/
def overhead (D : Graph I T n) (J : Type) [Fintype J] : ℕ :=
  Fintype.card T * ((Fintype.card J+1)*gates D + 3*(Fintype.card J + Fintype.card I))

def Result (D : Graph I T n) (r : Fin n) (F : J → P I) (A : T → Leaf I J) (d : ℕ) : Prop :=
  let a := liftClauses D r A
  let b := liftBooleans D r A
  applySlots a b (fun _ => 0) (fun _ => 0) = 0 ∧ applySlots a b F boolEq = 1 ∧
  (∀ j, (a j).totalDegree ≤ fold depth D r + d) ∧
  (∀ i, (b i).totalDegree ≤ fold depth D r + d) ∧
  overhead D J ≤ Fintype.card T * ((Fintype.card J+1)*(4*n) + 3*(Fintype.card J + Fintype.card I))

end P06ReadDag


