-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise418.natElem_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:56:37.182275+00:00
-- url     : https://prove2.me/submissions/d6d9f8a3-3f0d-4c92-9a56-9221ee8afe0c

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
import Theorems.hex_43.hex_af.Thm_Scott1980_Neighborhood_Example43_mem_natElem_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43
namespace Scott1980.Neighborhood.Exercise418
theorem _root_.solution {n m : ℕ} (h : natElem n = natElem m) : n = m := by
  have hmem : (natElem m).mem {n} := h ▸ (mem_natElem_iff.mpr (Or.inr rfl))
  rw [mem_natElem_iff] at hmem
  rcases hmem with hu | hs
  · exact absurd hu (singleton_ne_univ n)
  · exact singleton_nat_inj hs
end Scott1980.Neighborhood.Exercise418
