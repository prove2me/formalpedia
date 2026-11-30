-- Prove2me | solution 1 for FactorialHypergraph.coverWeights_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:39:02.900543+00:00
-- url     : https://prove2.me/submissions/20f63f0d-fba5-42fb-bb1e-216fe118485c

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_0c.hex_4c.Thm_FactorialHypergraph_exists_coveringSystem_of_cover
import Theorems.hex_d5.hex_88.Thm_FactorialHypergraph_exists_cover_of_coveringSystem

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (L : ℕ) :
    coverWeights L = (fun M : ℕ => Real.log (M : ℝ)) '' (coveringModuli L) := by
  ext w
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨S, -, hM, hlog⟩ := exists_coveringSystem_of_cover C
    exact ⟨S.modulus, ⟨S, rfl⟩, hlog⟩
  · rintro ⟨M, ⟨S, rfl⟩, rfl⟩
    obtain ⟨C, -, -, hw⟩ := exists_cover_of_coveringSystem S
    exact ⟨C, hw⟩
end FactorialHypergraph
