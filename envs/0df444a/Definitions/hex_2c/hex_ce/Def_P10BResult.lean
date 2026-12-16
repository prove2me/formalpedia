-- Prove2me | Definitions.hex_2c.hex_ce.Def_P10BResult
-- name    : P10BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:12:17.347918+00:00
-- url     : https://prove2.me/theorems/2ccef6ec-cad4-5f4e-a306-065cafd69afb
-- title:
--   One-sided Fourier support verification and constructive FBDD equivalence — model
-- statement:
--   Characters are products of signs on explicitly specified subsets. For each candidate set, extract computes the Walsh inner product by a shared table on the DAG, divided by the size of the cube. Comparison and witness extraction use the reconstructed expansion.
-- source:
--   P10, 20261206T122115Z.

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

def Compare (D : Dag n s) {r} (G : Dag n r) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) :=
  let E := energy G f a C
  (E (fun _ _ => 1) = 0 ↔ ∀ x, eval D x = eval G x) ∧
  (E (fun _ _ => 1) ≠ 0 → eval D (walk E n) ≠ eval G (walk E n))


def sign (b : Bool) : ℚ := if b then -1 else 1

def character (S : Finset (Fin n)) : W n := fun i b => if i∈S then sign b else 1

def extract (D : Dag n s) (S : Fin m → Finset (Fin n)) : Fin m → ℚ :=
  fun i => moment D sign (character (S i)) / 2^n

def OneSided := ∀ n s (D : Dag n s) m (S : Fin m → Finset (Fin n)), Function.Injective S →
  let C := character ∘ S
  let a := extract D S
  (energy D sign a C (fun _ _ => 1) = 0 ↔
    ∃ v, ∀ x, certificate v C x = sign (eval D x)) ∧
  ((∃ v, ∀ x, certificate v C x = sign (eval D x)) →
    (∀ v, (∀ x, certificate v C x = sign (eval D x)) → v=a) ∧
    ∀ r (G : Dag n r), Compare D G sign a C)
end ProductBDD


