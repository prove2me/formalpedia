-- Prove2me | Definitions.hex_4a.hex_d2.Def_MontgomerySolution
-- name    : MontgomerySolution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:10:51.318278+00:00
-- url     : https://prove2.me/theorems/4ad28084-4f07-55ed-8dce-08eaadc53465
-- title:
--   Montgomery Solution
-- statement:
--   Definitions and structural lemmas for Montgomery Solution, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t
def IsFracCliqueDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (w : Finset V → ℝ) :
    Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset r with e ∈ edgesIn G t, w t = 1
def IsPartite {r : ℕ} (G : SimpleGraph V) (part : V → Fin r) : Prop :=
  ∀ u v, G.Adj u v → part u ≠ part v
def degTo {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (v : V)
    (i : Fin r) : ℕ :=
  #{u | G.Adj v u ∧ part u = i}
def IsKrDivisible {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) : Prop :=
  ∀ v i j, i ≠ part v → j ≠ part v → degTo G part v i = degTo G part v j
end Montgomery2016


