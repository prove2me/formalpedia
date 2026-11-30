-- Prove2me | Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
-- name    : Montgomery_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:18:55.557831+00:00
-- url     : https://prove2.me/theorems/ef6e0d03-5561-49b1-96d2-ac8d7e0a51b4
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
section Setting
variable (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r)
def IsPartite : Prop := ∀ u v, G.Adj u v → part u ≠ part v
def P (i : Fin r) : Finset V := {v | part v = i}
def nbrIn (v : V) (i : Fin r) : Finset V := {u | G.Adj v u ∧ part u = i}
def cl (I : Finset (Fin r)) : Finset (Finset V) :=
  (G.cliqueFinset I.card).filter fun t => t.image part = I
def k (I : Finset (Fin r)) : ℕ := #(cl G part I)
end Setting
def load (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Finset V → ℝ) (p q : V) : ℝ :=
  ∑ K ∈ G.cliqueFinset r with p ∈ K ∧ q ∈ K, ψ K
def vload (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Finset V → ℝ) (p : V) : ℝ :=
  ∑ K ∈ G.cliqueFinset r with p ∈ K, ψ K
def total (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Finset V → ℝ) : ℝ :=
  ∑ K ∈ G.cliqueFinset r, ψ K
section Linear
variable {G : SimpleGraph V} [DecidableRel G.Adj]
end Linear
section Transversal
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
end Transversal
end Montgomery


