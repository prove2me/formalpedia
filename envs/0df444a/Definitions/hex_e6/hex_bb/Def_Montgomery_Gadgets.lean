-- Prove2me | Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
-- name    : Montgomery_Gadgets
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:31:00.763163+00:00
-- url     : https://prove2.me/theorems/e6bb09f0-86e9-42fb-b366-f9e300d48c4c
-- title:
--   Gadgets
-- statement:
--   Definitions and structural lemmas for Gadgets, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0
def target₂ (v v' u₁ u₂ p q : V) : ℝ :=
  ind (p = v) * ind (q = u₁) + ind (p = u₁) * ind (q = v) + ind (p = v') * ind (q = u₂) +
    ind (p = u₂) * ind (q = v') - ind (p = v) * ind (q = u₂) - ind (p = u₂) * ind (q = v) -
    ind (p = v') * ind (q = u₁) - ind (p = u₁) * ind (q = v')
def target₁ (U : Finset V) (v v' p q : V) : ℝ :=
  ind (p = v) * ind (q ∈ U) + ind (p ∈ U) * ind (q = v) - ind (p = v') * ind (q ∈ U) -
    ind (p ∈ U) * ind (q = v')
end Montgomery


