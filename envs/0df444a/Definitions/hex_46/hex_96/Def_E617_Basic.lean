-- Prove2me | Definitions.hex_46.hex_96.Def_E617_Basic
-- name    : E617_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:37:29.497693+00:00
-- url     : https://prove2.me/theorems/46962280-1434-5ad8-b62c-a9320f4ef98f
-- title:
--   Erdős 617: counting and colour-graph definitions
-- statement:
--   Counting notions for Erdős Problem 617, $r = 6$: $\mathrm{dg}(v,W)$ (neighbours of $v$ in $W$), $\mathrm{cr}(A,B)$ (ordered adjacent pairs), $P(W)$ (twice the edges in $W$), independent sets, cliques, $\alpha(W) \le s$, containing a $K_6$, and admissibility (every 7 vertices span at most 16 edges).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Basic.lean

import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` in `W`. -/
def dg (v : V) (W : Finset V) : ℕ := ∑ w ∈ W, if G.Adj v w then 1 else 0

/-- Number of ordered adjacent pairs `(a, b)` with `a ∈ A`, `b ∈ B`. -/
def cr (A B : Finset V) : ℕ := ∑ a ∈ A, dg G a B

/-- Twice the number of edges inside `W`. -/
def P (W : Finset V) : ℕ := cr G W W

/-- `S` is independent. -/
def Indep (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y

/-- `S` is a clique. -/
def Clq (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

/-- Every independent subset of `W` has at most `s` elements. -/
def AlphaLe (W : Finset V) (s : ℕ) : Prop := ∀ S ⊆ W, Indep G S → S.card ≤ s

/-- `W` contains a clique on six vertices. -/
def HasK6 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 6 ∧ Clq G B

/-- Every seven vertices of `W` span at most sixteen edges. -/
def Adm (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 7 → P G S ≤ 32

variable {G}

end Erdos617


