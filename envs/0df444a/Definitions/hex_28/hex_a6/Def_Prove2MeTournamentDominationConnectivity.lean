-- Prove2me | Definitions.hex_28.hex_a6.Def_Prove2MeTournamentDominationConnectivity
-- name    : Prove2MeTournamentDominationConnectivity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:44:53.25966+00:00
-- url     : https://prove2.me/theorems/28a6d46c-b9d8-5c31-b123-3d31248a740e
-- title:
--   Sonntag–Teichert connectivity of minimal dominating sets in tournaments — definitions
-- statement:
--   Each distinct pair has exactly one directed arc. A dominating set sends an arc to every vertex outside it. Pair adjacency for connectivity is joint membership in any inclusion-minimal dominating set.
-- source:
--   Sonntag and Teichert, Domination hypergraphs of certain digraphs, p. 182, https://doi.org/10.7494/OpMath.2010.30.2.179

import Mathlib

namespace Prove2MeTournamentDominationConnectivity

def Tournament {n : ℕ} (A : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ ∀ x y, x ≠ y → (A x y ↔ ¬ A y x)

def Dominating {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ x : Fin n, x ∉ S → ∃ y ∈ S, A y x

def MinimalDominating {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  Dominating A S ∧ ∀ T : Finset (Fin n), T ⊆ S → T ≠ S → ¬ Dominating A T

def CoOccur {n : ℕ} (A : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ S : Finset (Fin n), MinimalDominating A S ∧ x ∈ S ∧ y ∈ S

end Prove2MeTournamentDominationConnectivity


