-- Prove2me | Definitions.hex_de.hex_71.Def_P06AResult
-- name    : P06AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:07:14.276081+00:00
-- url     : https://prove2.me/theorems/de711196-d1be-58b2-aa2e-aa1c723248f0
-- title:
--   Guarded private triples and raw 2-CNF backdoors
-- statement:
--   Each selector pattern guards all eight forbidden assignments of a fresh triple. Adaptive programs choose a variable from the past response transcript. A surviving clause contributes precisely its unqueried variables.
-- source:
--   P06, 6 December 2026, guarded triples, event 12:59:45 UTC.

import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SelectorBackdoor
open Finset
abbrev Pat (k : ℕ) := Fin k → Bool
abbrev Var (k : ℕ) := Fin k ⊕ Pat k × Fin 3
variable {k : ℕ}
/-- Each signed clause forbids one pattern on all selectors and one on its private triple. -/
def scope (p : Pat k) : Finset (Var k) :=
  univ.disjSum (univ.image fun i : Fin 3 => (p,i))

def forbidden (p : Pat k) (b : Pat 3) : Var k → Bool := Sum.elim p (fun r => b r.2)

def Violates (x : Var k → Bool) (p : Pat k) (b : Pat 3) :=
  ∀ v ∈ scope p, x v = forbidden p b v

/-- A surviving clause keeps precisely the unqueried literals. -/
def TwoCNF (B : Finset (Var k)) (x : Var k → Bool) : Prop :=
  ∀ p b, (∀ v ∈ scope p, v ∈ B → x v = forbidden p b v) → (scope p \ B).card ≤ 2

def Strong (B : Finset (Var k)) := ∀ x, TwoCNF B x
/-- A depth-d decision tree in layered form. The query at step t can inspect only earlier answers. -/
abbrev Strategy (k d : ℕ) := (t : Fin d) → (Fin t.val → Bool) → Var k

def visit {d : ℕ} (P : Strategy k d) (a : Fin d → Bool) (t : Fin d) :=
  P t fun i => a ⟨i.val, lt_trans i.isLt t.isLt⟩

def Adaptive (k d : ℕ) := ∃ P : Strategy k d, ∀ x : Var k → Bool,
    ∃ a, (∀ t, a t = x (visit P a t)) ∧ TwoCNF (univ.image (visit P a)) x

def Sharp (k : ℕ) :=
  (∀ p : Pat k, (scope p).card = k+3) ∧
  (∀ x : Var k → Bool, ∃ p b, Violates x p b) ∧
  IsLeast {d | Adaptive k d} (k+1) ∧
  IsLeast {s | ∃ B : Finset (Var k), Strong B ∧ B.card = s} (k+2^k)
end SelectorBackdoor


