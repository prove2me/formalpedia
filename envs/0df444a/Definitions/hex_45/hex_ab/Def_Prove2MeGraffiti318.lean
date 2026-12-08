-- Prove2me | Definitions.hex_45.hex_ab.Def_Prove2MeGraffiti318
-- name    : Prove2MeGraffiti318
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:57:48.572883+00:00
-- url     : https://prove2.me/theorems/45abdf74-913b-56d2-9928-79f064b0a239
-- title:
--   Graffiti.pc 318 on total domination and even graph distances — definitions
-- statement:
--   Total domination requires a neighbor for each vertex, including vertices in the chosen set. The missing edges are unordered complement edges. Even distance includes zero.
-- source:
--   Ermelinda DeLaViña, Written on the Wall II, Graffiti.pc Conjecture 318, https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json

import Mathlib

namespace Prove2MeGraffiti318

def TotalDominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, ∃ w ∈ D, G.Adj v w

def MinimalTotalDominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  TotalDominates G D ∧ ∀ E : Finset V, E ⊂ D → ¬ TotalDominates G E

noncomputable def missingEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Gᶜ.edgeSet.ncard

noncomputable def evenDistanceCount {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : V => Even (G.dist v w))).card

end Prove2MeGraffiti318


