-- Prove2me | Definitions.hex_c5.hex_66.Def_Montgomery_Clique
-- name    : Montgomery_Clique
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:50:35.197751+00:00
-- url     : https://prove2.me/theorems/c566eab0-d516-4c38-b8a1-3dd1a9904645
-- title:
--   Clique
-- statement:
--   Definitions and structural lemmas for Clique, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
section Induced
variable (U : Finset V)
def indG (G : SimpleGraph V) (U : Finset V) : SimpleGraph {x // x ∈ U} where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.irrefl h⟩
instance (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : DecidableRel (indG G U).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
def liftF (T : Finset {x // x ∈ U}) : Finset V := T.map (Function.Embedding.subtype _)
def restrF (T : Finset V) : Finset {x // x ∈ U} := T.subtype (· ∈ U)
variable {U}
def extW (ψ : Finset {x // x ∈ U} → ℝ) (T : Finset V) : ℝ :=
  if T ⊆ U then ψ (restrF U T) else 0
end Induced
noncomputable def cliqueBound (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r)
    (n : ℕ) (K K' : Finset V) : ℝ :=
  if #(K' ∩ K) = 0 then 10 ^ 3 * n ^ 2 * r ^ 2 / k G part univ
  else if #(K' ∩ K) = 1 then 10 ^ 4 * n ^ 3 * r / k G part univ
  else 10 ^ 4 * n ^ 4 * #(K' ∩ K) ^ 2 / (4 * k G part univ)
end Montgomery


