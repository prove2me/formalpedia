-- Prove2me | Definitions.hex_10.hex_81.Def_Sublemma_Rem_mse_4781908
-- name    : Sublemma_Rem_mse_4781908
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:04.840507+00:00
-- url     : https://prove2.me/theorems/1081c407-e467-549a-831b-4b06aae11afc
-- title:
--   Helpers for mse:4781908
-- statement:
--   Lean definitions for The doubled-graph reduction for two dominating sets.
--
--   Source: https://math.stackexchange.com/questions/4781908
-- source:
--   https://math.stackexchange.com/questions/4781908

import Mathlib

set_option autoImplicit false

namespace Problem

def dominates {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, u = v ∨ G.Adj u v

def doubled {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj u v := G.Adj u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := by
    constructor
    intro u v h
    exact h.elim (fun ha => Or.inl (G.adj_symm ha)) (fun he => Or.inr ⟨he.1.symm, Ne.symm he.2⟩)
  loopless := by
    constructor
    intro u
    simp

end Problem


