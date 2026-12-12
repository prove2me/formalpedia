-- Prove2me | Definitions.hex_52.hex_36.Def_P06JumpCut
-- name    : P06JumpCut
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:32:11.548117+00:00
-- url     : https://prove2.me/theorems/52367451-ada1-5a35-b4b8-b2b2f88295b9
-- title:
--   Minimal vertex separators of a successor chain with short jumps
-- statement:
--   For a finite chain from 0 to n, extra arcs have length two or three. The prescribed cut has extreme vertices a and b and at least two inner vertices. A violation is a vertex incident to at least two distinct extra arcs. Minimality means that deleting the entire set destroys reachability but restoring any one of its vertices restores it.
-- source:
--   P06 jump-three separator study, 12 December 2026, corrected geometry and optimal budget for k at least four.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter

namespace P06JumpCut
abbrev Jumps := ℕ → ℕ → Prop
/-- The chain has vertices 0 through n. The extreme deleted vertices
    are a and b; I is the set of all the other deleted vertices. -/
structure Board where
  n : ℕ
  a : ℕ
  b : ℕ
  I : Finset ℕ
  left : 0 < a
  right : b < n
  inner : ∀ u ∈ I, a < u ∧ u < b
  many : 2 ≤ I.card

namespace Board
variable (B : Board)

def cut (v : ℕ) := v = B.a ∨ v = B.b ∨ v ∈ B.I

def legal (J : Jumps) := ∀ x y, J x y → x + 2 ≤ y ∧ y ≤ x + 3 ∧ y ≤ B.n

def edge (J : Jumps) (x y : ℕ) := y ≤ B.n ∧ (y=x+1 ∨ J x y)

/-- Reachability by finitely many surviving edges. -/
inductive From (b : Board) (J : Jumps) (D : ℕ → Prop) : ℕ → Prop where
  | start (ok : ¬D 0) : From b J D 0
  | step {x y} (prev : From b J D x) (arc : b.edge J x y) (ok : ¬D y) : From b J D y

inductive To (b : Board) (J : Jumps) : ℕ → Prop where
  | stop (ok : ¬b.cut b.n) : To b J b.n
  | step {x y} (arc : b.edge J x y) (next : To b J y) (ok : ¬b.cut x) : To b J x

abbrev R (J : Jumps) := B.From J B.cut

def Minimal (J : Jumps) := ¬ B.R J B.n ∧
  ∀ v, B.cut v → B.From J (fun u => B.cut u ∧ u≠v) B.n

def Adj (J : Jumps) (v w : ℕ) := J v w ∨ J w v

noncomputable def bad (J : Jumps) : Finset ℕ := by
  classical
  exact (Finset.range (B.n+1)).filter fun v =>
    ∃ x y, x ≠ y ∧ Adj J v x ∧ Adj J v y

/-- The two external gaps are 2 or 3. Internal neighbours have distance 3.
    The last clause rules out any larger hole, including at the ends. -/
def Shape :=
  (∀ u ∈ B.I, B.a+2 ≤ u ∧ u+2 ≤ B.b) ∧
  (∀ u ∈ B.I, ∀ v ∈ B.I, u < v → u+3 ≤ v) ∧
  ∀ u v, B.cut u → B.cut v → u+3 < v → ∃ t, B.cut t ∧ u<t ∧ t<v

def rails (p q : ℕ) : Jumps := fun x y =>
  (x=B.a-1 ∧ y=p-1) ∨ (x=q+1 ∧ y=B.b+1) ∨
  ∃ u ∈ B.I, (x=u-1 ∧ y=u+2) ∨ (x=u-2 ∧ y=u+1)

def Statement :=
  (∀ J : Jumps, B.legal J → B.Minimal J → B.Shape ∧ 2*B.I.card ≤ (B.bad J).card) ∧
  (B.Shape → ∃ J : Jumps, B.legal J ∧ B.Minimal J ∧ (B.bad J).card = 2*B.I.card)
end Board
end P06JumpCut


