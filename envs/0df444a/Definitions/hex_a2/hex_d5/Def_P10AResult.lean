-- Prove2me | Definitions.hex_a2.hex_d5.Def_P10AResult
-- name    : P10AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:11:06.162897+00:00
-- url     : https://prove2.me/theorems/a2d52dc0-9ccd-55a5-ba28-5e168b1e577c
-- title:
--   Exact FBDD comparison and counterexample extraction from weighted subcubes — model
-- statement:
--   The graph uses a topological numbering and live-variable sets satisfying local read-once constraints. The table computes one moment per node per layer. Moment weights may be zero or signed. The discrepancy test uses pairwise coordinate factors and the explicit walk makes one restricted test per bit.
-- source:
--   P10, 20261206T132115Z.

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset

set_option Elab.async false
namespace ProductBDD
open Finset
abbrev X (n : ℕ) := Fin n → Bool
abbrev W (n : ℕ) := Fin n → Bool → ℚ
variable {n m s : ℕ}
inductive Op (n s : ℕ)
  | out (b : Bool)
  | test (i : Fin n) (l r : Fin s)

/-- The live sets may be computed bottom-up by union. Siblings may share nodes.
The tested coordinate is absent on both outgoing subgraphs. -/
structure Dag (n s : ℕ) where
  root : Fin s
  op : Fin s → Op n s
  live : Fin s → Finset (Fin n)
  ok : ∀ j, match op j with
    | .out _ => live j = ∅
    | .test i l r => l < j ∧ r < j ∧ i ∈ live j ∧
        live l ⊆ (live j).erase i ∧ live r ⊆ (live j).erase i

def readAt (D : Dag n s) (x : X n) : ℕ → Fin s → Bool
  | 0,_ => false
  | h+1,j => match D.op j with
    | .out b => b
    | .test i l r => if x i then readAt D x h r else readAt D x h l

def eval (D : Dag n s) (x : X n) := readAt D x s D.root

def mass (w : W n) (x : X n) := ∏ i, w i (x i)
def total (w : W n) (S : Finset (Fin n)) := ∏ i ∈ S, ∑ b, w i b
def joinW (u v : W n) : W n := fun i b => u i b * v i b

def table (D : Dag n s) (f : Bool → ℚ) (w : W n) : ℕ → Fin s → ℚ
  | 0,_ => 0
  | h+1,j => match D.op j with
    | .out b => f b
    | .test i l r =>
        w i false * total w ((D.live j).erase i \ D.live l) * table D f w h l +
        w i true * total w ((D.live j).erase i \ D.live r) * table D f w h r

def moment (D : Dag n s) (f : Bool → ℚ) (w : W n) :=
  table D f w s D.root * total w (univ \ D.live D.root)
def certificate (a : Fin m → ℚ) (C : Fin m → W n) (x : X n) := ∑ i, a i * mass (C i) x

def energy (D : Dag n s) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) (u : W n) :=
  (∑ i, ∑ j, a i * a j * total (joinW u (joinW (C i) (C j))) univ) -
    2 * (∑ i, a i * moment D f (joinW u (C i))) + moment D (fun b => (f b)^2) u

def mask (t : ℕ) (x : X n) : W n := fun i b => if i.val<t ∧ b≠x i then 0 else 1

def walk (E : W n → ℚ) : ℕ → X n
  | 0 => fun _ => false
  | t+1 => if h : t<n then
      let old := walk E t
      let i : Fin n := ⟨t,h⟩
      Function.update old i (decide (E (mask (t+1) (Function.update old i false)) = 0))
    else walk E t

def Check (D : Dag n s) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) :=
  let E := energy D f a C
  (E (fun _ _ => 1) = 0 ↔ ∀ x, certificate a C x = f (eval D x)) ∧
  (E (fun _ _ => 1) ≠ 0 → certificate a C (walk E n) ≠ f (eval D (walk E n)))

/-- Explicit subcubes as product factors. -/
def cube (p : Fin n → Option Bool) : W n := fun i b =>
  if p i = none ∨ p i = some b then 1 else 0
def bit : Bool → ℚ := fun b => if b then 1 else 0

def Compare (D : Dag n s) {r} (G : Dag n r) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) :=
  let E := energy G f a C
  (E (fun _ _ => 1) = 0 ↔ ∀ x, eval D x = eval G x) ∧
  (E (fun _ _ => 1) ≠ 0 → eval D (walk E n) ≠ eval G (walk E n))

def Soundness := ∀ n s (D : Dag n s),
  (∀ f w, moment D f w = ∑ x, mass w x * f (eval D x)) ∧
  (∀ m (a : Fin m → ℚ) (p : Fin m → Fin n → Option Bool),
    Check D bit a (cube ∘ p) ∧ (energy D bit a (cube ∘ p) (fun _ _ => 1) = 0 →
      ∀ r (G : Dag n r), Compare D G bit a (cube ∘ p)))
end ProductBDD


