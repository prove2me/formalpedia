-- Prove2me | Definitions.hex_b0.hex_f9.Def_Prove2MeOneStableDomination
-- name    : Prove2MeOneStableDomination
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:21:19.145823+00:00
-- url     : https://prove2.me/theorems/b0f9b6f0-1eaf-505f-a270-cd4ac6321b55
-- title:
--   One-change online domination with an explicit arrival-degree approximation — definitions
-- statement:
--   Vertices are labeled by their arrival order. The graph on the previous prefix is the induced graph on the first n labels. The selected vertex set is compared after embedding it into the next prefix. Each added or removed membership counts once. The optimum is the minimum size of an ordinary dominating set for the full current prefix. The arrival degree counts only neighbors that were already present when the indicated vertex arrived.
-- source:
--   de Berg, Sadhukhan and Spieksma, Stable Approximation Algorithms for Dominating Set and Independent Set, concluding remarks, https://arxiv.org/html/2412.13358v1#S5

import Mathlib

namespace Prove2MeOneStableDomination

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

noncomputable def ratio (d : ℕ) : ℝ :=
  2*(d : ℝ)+1/2+Real.sqrt (3*(d : ℝ)^2+3*(d : ℝ)+1/4)

end Prove2MeOneStableDomination


