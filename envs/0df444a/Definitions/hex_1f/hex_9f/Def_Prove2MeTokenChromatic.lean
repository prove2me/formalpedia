-- Prove2me | Definitions.hex_1f.hex_9f.Def_Prove2MeTokenChromatic
-- name    : Prove2MeTokenChromatic
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-02T05:07:28.668651+00:00
-- url     : https://prove2.me/theorems/1f9fa24f-0f22-5b94-8018-1662a018d72b
-- title:
--   Fernandes et al.’s two-token chromatic conjecture has a counterexample — definitions
-- statement:
--   The vertices are unordered two-element subsets. Adjacency is a single token move along an original edge.
-- source:
--   Fernandes, Lintzmayer, Peña, Santos, Trujillo-Negrete and Zamora, Conjecture A.1, https://doi.org/10.1016/j.disc.2025.114951

import Mathlib

namespace Prove2MeTokenChromatic

abbrev Tokens (V : Type) := {S : Finset V // S.card = 2}

def tokenGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) : SimpleGraph (Tokens V) where
  Adj S T := ∃ u v : V,
    S.val \ T.val = {u} ∧ T.val \ S.val = {v} ∧ G.Adj u v
  symm := ⟨by
    rintro S T ⟨u, v, hu, hv, h⟩
    exact ⟨v, u, hv, hu, h.symm⟩⟩
  loopless := ⟨by
    rintro S ⟨u, _, hu, _, _⟩
    have hmem : u ∈ S.val \ S.val := by
      rw [hu]
      exact Finset.mem_singleton_self u
    simp at hmem⟩

end Prove2MeTokenChromatic


