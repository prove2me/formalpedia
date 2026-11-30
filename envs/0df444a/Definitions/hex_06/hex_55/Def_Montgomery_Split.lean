-- Prove2me | Definitions.hex_06.hex_55.Def_Montgomery_Split
-- name    : Montgomery_Split
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:31:19.096562+00:00
-- url     : https://prove2.me/theorems/06556d17-e996-4e9b-9407-8b898958fad0
-- title:
--   Split
-- statement:
--   Definitions and structural lemmas for Split, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
def InTransversal (j : Fin r) (w : Fin r → V) (u : V) : Prop := ∃ i, i ≠ j ∧ w i = u
open Classical in
/-- The term of a transversal correction at `u`. -/
noncomputable def termA (j : Fin r) (u : V) (p : (Fin r → V) × ℝ) : ℝ :=
  if InTransversal j p.1 u then p.2 else 0
open Classical in
/-- The term of a transfer at `u`. -/
noncomputable def termB (u : V) (p : V × V × ℝ) : ℝ :=
  p.2.2 * ((if u = p.1 then 1 else 0) - (if u = p.2.1 then 1 else 0))
noncomputable def splitValue (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : ℝ :=
  (𝒜.map (termA j u)).sum + (ℬ.map (termB u)).sum
noncomputable def splitAbs (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : ℝ :=
  (𝒜.map fun p => |termA j u p|).sum + (ℬ.map fun p => |termB u p|).sum
def SplitOK (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (v : V) (j : Fin r)
    (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)) : Prop :=
  (∀ p ∈ 𝒜, ∀ i, i ≠ j → p.1 i ∈ nbrIn G part v i) ∧
    ∀ p ∈ ℬ, ∃ i, i ≠ j ∧ p.1 ∈ nbrIn G part v i ∧ p.2.1 ∈ nbrIn G part v i
def SignOK (j : Fin r) (z : V → ℝ) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)) :
    Prop :=
  (∀ p ∈ 𝒜, ∀ i, i ≠ j → 0 < p.2 * z (p.1 i)) ∧ ∀ p ∈ ℬ, 0 < p.2.2 ∧ 0 < z p.1 ∧ z p.2.1 < 0
def negA (𝒜 : List ((Fin r → V) × ℝ)) : List ((Fin r → V) × ℝ) := 𝒜.map fun p => (p.1, -p.2)
def negB (ℬ : List (V × V × ℝ)) : List (V × V × ℝ) := ℬ.map fun p => (p.2.1, p.1, p.2.2)
end Montgomery


