-- Prove2me | Definitions.hex_8e.hex_ba.Def_T69FrozenC72
-- name    : T69FrozenC72
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:09:26.702609+00:00
-- url     : https://prove2.me/theorems/8ebae196-3f7f-50b6-9079-39ce5b3c2f3a
-- title:
--   Genuine P6 insertion histories and the frozen 19-coordinate Euclidean target
-- statement:
--   Defines the initial triangle, the ordered edge insertion operation, precisely genuine histories for stages 4,5,6, the frozen stage-coordinate order, base target, center and eta=1/100 target, and the full 19-coordinate barycenter and squared distance over laws. `ExactDistanceClaim` states both attainment and the universal lower bound. No proof is included because the rational projection certificate has not been translated into a Lean proof.
-- source:
--   Frozen C72 exact projection, PROOF.md; source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace FrozenC72

abbrev Vertex := Fin 6
abbrev Edge := Vertex × Vertex
abbrev History := Fin 3 → Edge

/-- Canonical orientation for an undirected edge. -/
def undirectedEdge (a b : Vertex) : Edge :=
  if a.val ≤ b.val then (a, b) else (b, a)

def triangle : Finset Edge :=
  {(0, 1), (0, 2), (1, 2)}

/-- Delete the chosen tour edge and insert the new vertex between its ends. -/
def insertVertex (cycle : Finset Edge) (chosen : Edge) (newVertex : Vertex) :
    Finset Edge :=
  insert (undirectedEdge chosen.2 newVertex)
    (insert (undirectedEdge chosen.1 newVertex) (cycle.erase chosen))

def afterStage4 (q : History) : Finset Edge :=
  insertVertex triangle (q 0) 3

def afterStage5 (q : History) : Finset Edge :=
  insertVertex (afterStage4 q) (q 1) 4

/-- Genuine histories are exactly the three sequential legal edge insertions
    from the initial triangle; no other histories are admitted. -/
def Genuine (q : History) : Prop :=
  q 0 ∈ triangle ∧ q 1 ∈ afterStage4 q ∧ q 2 ∈ afterStage5 q

/-- The frozen coordinate order, using labels 1,...,6 represented by Fin 6:
    stage 4: 12,13,23; stage 5: 12,13,14,23,24,34;
    stage 6: 12,13,14,15,23,24,25,34,35,45. -/
def coordinate (i : Fin 19) : Fin 3 × Edge :=
  match i.val with
  | 0 => (0, (0, 1))
  | 1 => (0, (0, 2))
  | 2 => (0, (1, 2))
  | 3 => (1, (0, 1))
  | 4 => (1, (0, 2))
  | 5 => (1, (0, 3))
  | 6 => (1, (1, 2))
  | 7 => (1, (1, 3))
  | 8 => (1, (2, 3))
  | 9 => (2, (0, 1))
  | 10 => (2, (0, 2))
  | 11 => (2, (0, 3))
  | 12 => (2, (0, 4))
  | 13 => (2, (1, 2))
  | 14 => (2, (1, 3))
  | 15 => (2, (1, 4))
  | 16 => (2, (2, 3))
  | 17 => (2, (2, 4))
  | _ => (2, (3, 4))

/-- Vertex incidence vector in all 19 stage-edge coordinates. -/
def vertexVector (q : History) (i : Fin 19) : ℝ :=
  if q (coordinate i).1 = (coordinate i).2 then 1 else 0

/-- The frozen base target has mass 1/2 at stage-4 edges 12,23;
    stage-5 edges 12,13; and stage-6 edges 13,34, with all other
    coordinates zero. -/
def baseTarget (i : Fin 19) : ℚ :=
  if i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 10 ∨ i.val = 16 then 1 / 2 else 0

/-- Uniform block center: 1/3, 1/6, 1/10 on the stage-4,5,6 blocks. -/
def centerTarget (i : Fin 19) : ℚ :=
  if i.val < 3 then 1 / 3 else if i.val < 9 then 1 / 6 else 1 / 10

/-- The exact frozen target X_eta=(99/100) base_X+(1/100)c_6. -/
def frozenTarget (i : Fin 19) : ℚ :=
  (99 / 100 : ℚ) * baseTarget i + (1 / 100 : ℚ) * centerTarget i

/-- A law on genuine complete histories, extended by zero to all histories. -/
def IsLaw (μ : History → ℝ) : Prop :=
  (∀ q, Genuine q → 0 ≤ μ q) ∧
  (∀ q, ¬ Genuine q → μ q = 0) ∧
  (∑ q : History, μ q) = 1

def barycenter (μ : History → ℝ) (i : Fin 19) : ℝ :=
  ∑ q : History, μ q * vertexVector q i

def squaredDistance (μ : History → ℝ) : ℝ :=
  ∑ i : Fin 19, (barycenter μ i - (frozenTarget i : ℝ)) ^ 2

/-- Exact full-stage projection claim for the frozen n=6, eta=1/100 instance.
    This is the complete 19-coordinate distance problem, not a reduced metric. -/
def ExactDistanceClaim : Prop :=
  (∃ μ : History → ℝ, IsLaw μ ∧
    squaredDistance μ = (4944133 : ℝ) / 69200000) ∧
  (∀ μ : History → ℝ, IsLaw μ →
    (4944133 : ℝ) / 69200000 ≤ squaredDistance μ)

end FrozenC72


