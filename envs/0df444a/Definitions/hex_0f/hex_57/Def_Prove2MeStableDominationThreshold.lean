-- Prove2me | Definitions.hex_0f.hex_57.Def_Prove2MeStableDominationThreshold
-- name    : Prove2MeStableDominationThreshold
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:21:38.8526+00:00
-- url     : https://prove2.me/theorems/0f5756c7-032d-5f6b-8781-9067eb23917a
-- title:
--   The maximum-degree threshold for stable online domination — definitions
-- statement:
--   Vertices are labeled by their arrival order. The graph on the previous prefix is the induced graph on the first n labels. The selected vertex set is compared after embedding it into the next prefix. Each added or removed membership counts once. The optimum is the minimum size of an ordinary dominating set for the full current prefix. The degree bound here uses all neighbors in the prefix, including any that arrived after the vertex being measured.
-- source:
--   de Berg, Sadhukhan and Spieksma, concluding remarks on domination at fixed maximum degree, https://arxiv.org/html/2412.13358v1#S5

import Mathlib

namespace Prove2MeStableDominationThreshold

abbrev Strategy := (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n)

def Dominates {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

noncomputable def optimum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (Fin n), Dominates G D ∧ D.card=k}

noncomputable def earlierNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ℕ := by
  classical
  exact (Finset.univ.filter (fun u : Fin n => u<v ∧ G.Adj v u)).card

noncomputable def arrivalDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (earlierNeighbors G)

def previous {n : ℕ} (G : SimpleGraph (Fin (n+1))) : SimpleGraph (Fin n) :=
  G.comap Fin.castSucc

def lift {n : ℕ} (D : Finset (Fin n)) : Finset (Fin (n+1)) :=
  D.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩

def recourse (S : Strategy) {n : ℕ} (G : SimpleGraph (Fin (n+1))) : ℕ :=
  let old := lift (S n (previous G))
  let new := S (n+1) G
  (old \ new).card+(new \ old).card

def BoundedDegree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard ≤ d

def Approximates (S : Strategy) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), BoundedDegree G d →
    Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G

end Prove2MeStableDominationThreshold


