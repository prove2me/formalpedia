-- Prove2me | solution 1 for SimpleGraph.IsSubgraphDegenerate.of_hom_injective
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:28.889048+00:00
-- url     : https://prove2.me/submissions/7232ed8c-b880-44fe-bc5c-a74396e5c7bd

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}
theorem solution {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H →g G) (hf : Function.Injective f) :
    H.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  obtain ⟨_, ⟨v, hvS, rfl⟩, hcard⟩ := h (f '' S) (hSfin.image f) (hSne.image f)
  have hsub : f '' {w ∈ S | H.Adj v w} ⊆ {w ∈ f '' S | G.Adj (f v) w} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    exact ⟨⟨w, hwS, rfl⟩, f.map_adj hadj⟩
  refine ⟨v, hvS, ?_⟩
  calc {w ∈ S | H.Adj v w}.ncard
      = (f '' {w ∈ S | H.Adj v w}).ncard := (Set.ncard_image_of_injective _ hf).symm
    _ ≤ {w ∈ f '' S | G.Adj (f v) w}.ncard :=
        Set.ncard_le_ncard hsub ((hSfin.image f).subset fun _ hw ↦ hw.1)
    _ ≤ d := hcard
