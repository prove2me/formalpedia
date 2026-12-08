-- Prove2me | Definitions.hex_6c.hex_62.Def_Prove2MeBollobasErdosTuzaTransversals
-- name    : Prove2MeBollobasErdosTuzaTransversals
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:26:51.39257+00:00
-- url     : https://prove2.me/theorems/6c62a4b0-7d4c-55f8-b106-0e39fbf47398
-- title:
--   Near-linear maximal-independent-set transversals and a sublinear bound with no induced biclique — definitions
-- statement:
--   A maximal independent set is independent and every vertex outside it has a neighbor in it. Transversals must meet every such set at or above the given real size cutoff. An induced biclique has all cross edges and no edges within either side.
-- source:
--   Bollobás–Erdős–Tuza, Erdős Problem 611, maximal-independent-set formulation, https://www.erdosproblems.com/611

import Mathlib

namespace Prove2MeBollobasErdosTuzaTransversals

def MaximalIndependent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
  ∀ u : V, u ∉ S → ∃ v ∈ S, G.Adj u v

def Transversal {V : Type*} (G : SimpleGraph V) (minSize : ℝ) (T : Finset V) : Prop :=
  ∀ S : Finset V, MaximalIndependent G S → minSize ≤ (S.card : ℝ) →
    ∃ u, u ∈ T ∧ u ∈ S

def HasInducedBiclique {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ f : Fin (s+t) ↪ V, ∀ i j, G.Adj (f i) (f j) ↔
    ((i.val < s ∧ s ≤ j.val) ∨ (j.val < s ∧ s ≤ i.val))

end Prove2MeBollobasErdosTuzaTransversals


