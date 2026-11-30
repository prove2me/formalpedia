-- Prove2me | Definitions.hex_6c.hex_ec.Def_T69GenuineP6Support
-- name    : T69GenuineP6Support
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:19:15.583787+00:00
-- url     : https://prove2.me/theorems/6cece84f-aeff-58d5-8e82-aafa04d2a4ee
-- title:
--   Genuine P6 histories and uniform three-stage edge marginals
-- statement:
--   Reuses the complete frozen C72 legal-history construction and all 19 stage-edge coordinates unchanged: the initial triangle, sequential edge insertion, genuine complete histories, and coordinate order. Defines the uniform stage target, laws over all histories (zero off the genuine domain), their 19-coordinate barycenter, positive complete-history support, and the exact minimum-support claim. No proof is included; the source's candidate lower-bound argument and 14-word witness have not been translated into a Lean proof.
-- source:
--   PN2 V3-C18, REGISTRATION-PREP.md, section 'V3-C18 — uniform P6 stage marginals minimum support is 14', source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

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

namespace GenuineP6UniformMinimumSupport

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

/-- Uniform target: each stage has total mass one, uniformly on its edges. -/
def uniformTarget (i : Fin 19) : ℝ :=
  if i.val < 3 then 1 / 3 else if i.val < 9 then 1 / 6 else 1 / 10

/-- A law on genuine complete histories, extended by zero to all histories. -/
def IsLaw (μ : History → ℝ) : Prop :=
  (∀ q, Genuine q → 0 ≤ μ q) ∧
  (∀ q, ¬ Genuine q → μ q = 0) ∧
  (∑ q : History, μ q) = 1

def barycenter (μ : History → ℝ) (i : Fin 19) : ℝ :=
  ∑ q : History, μ q * vertexVector q i

def supportCard (μ : History → ℝ) : ℕ :=
  (Finset.univ.filter fun q : History => 0 < μ q).card

def HasUniformStageMarginals (μ : History → ℝ) : Prop :=
  ∀ i : Fin 19, barycenter μ i = uniformTarget i

/-- The frozen P6 minimum-support statement. Its law weights are nonnegative
    real numbers; it asserts an attaining 14-word law and a bound for every
    law with the same 19 uniform stage-edge marginals. -/
def MinimumSupportClaim : Prop :=
  (∃ μ : History → ℝ, IsLaw μ ∧ HasUniformStageMarginals μ ∧
    supportCard μ = 14) ∧
  (∀ μ : History → ℝ, IsLaw μ → HasUniformStageMarginals μ →
    14 ≤ supportCard μ)

end GenuineP6UniformMinimumSupport


