-- Prove2me | Definitions.hex_32.hex_24.Def_T69P07PathGap
-- name    : T69P07PathGap
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:22:04.799331+00:00
-- url     : https://prove2.me/theorems/3224353a-d416-5303-b4bf-12f1a1e6d68d
-- title:
--   Three-vertex path hitting in the specified four-layer directed graph
-- statement:
--   Defines all nine vertices, all nine arcs, and all seven directed three-vertex paths explicitly. LP feasibility requires every coordinate in [0,1] and every listed path constraint; its objective sums all nine coordinates. Integer feasibility is represented by a selected vertex subset (equivalently 0/1 variables), with every listed path intersecting the subset; its objective is the subset cardinality. Each optimum predicate includes a feasible witness and the global lower bound over all feasible solutions.
-- source:
--   P07 candidate event P07:183; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Basic

noncomputable section

namespace FourLayerPathGap

abbrev Vertex := Fin 9
structure Path where
  first : Vertex
  middle : Vertex
  last : Vertex
  deriving DecidableEq

-- The four layers are {a,v}, {u,b,e}, {c,f,z}, {d}.
def a : Vertex := 0
def v : Vertex := 1
def u : Vertex := 2
def b : Vertex := 3
def e : Vertex := 4
def c : Vertex := 5
def f : Vertex := 6
def z : Vertex := 7
def d : Vertex := 8

def edges : Finset (Vertex × Vertex) :=
  {(a, u), (a, e), (v, b), (u, f), (b, f), (b, c), (e, c), (e, z), (c, d)}

-- Exactly the directed paths consisting of two consecutive arcs (three vertices).
def paths : Finset Path :=
  {⟨a, u, f⟩, ⟨a, e, c⟩, ⟨a, e, z⟩, ⟨v, b, f⟩, ⟨v, b, c⟩, ⟨e, c, d⟩, ⟨b, c, d⟩}
def PathWeight (x : Vertex → ℝ) (p : Path) : ℝ :=
  x p.first + x p.middle + x p.last

def LPFeasible (x : Vertex → ℝ) : Prop :=
  (∀ w, 0 ≤ x w ∧ x w ≤ 1) ∧
    (∀ p ∈ paths, 1 ≤ PathWeight x p)

def LPObjective (x : Vertex → ℝ) : ℝ :=
  ∑ w : Vertex, x w
def HasLPOptimum (opt : ℝ) : Prop :=
  (∃ x, LPFeasible x ∧ LPObjective x = opt) ∧
    (∀ x, LPFeasible x → opt ≤ LPObjective x)

def IntegerFeasible (selected : Finset Vertex) : Prop :=
  ∀ p ∈ paths, p.first ∈ selected ∨ p.middle ∈ selected ∨ p.last ∈ selected

def IntegerObjective (selected : Finset Vertex) : ℝ :=
  (selected.card : ℝ)

def HasIntegerOptimum (opt : ℝ) : Prop :=
  (∃ selected, IntegerFeasible selected ∧ IntegerObjective selected = opt) ∧
    (∀ selected, IntegerFeasible selected → opt ≤ IntegerObjective selected)

def ClaimedIntegralityGap : Prop :=
  HasLPOptimum (5 / 2 : ℝ) ∧ HasIntegerOptimum (3 : ℝ)

end FourLayerPathGap


