-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise216.parityMap_satisfies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:26:03.464078+00:00
-- url     : https://prove2.me/submissions/08968d7d-d6c4-4ab8-ae2e-aed3ce302c9b

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_02.hex_57.Def_Scott1980_Neighborhood_Exercise216
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_da.hex_88.Thm_Scott1980_Neighborhood_Example23_parityMap_toElementMap_mem
import Theorems.hex_c9.hex_07.Thm_Scott1980_Neighborhood_Example23_parityMap_toElementMap_sigmaElt
import Theorems.hex_45.hex_81.Thm_Scott1980_Neighborhood_Example23_scan_append_falseFalse
import Theorems.hex_c4.hex_d3.Thm_Scott1980_Neighborhood_Example23_scan_append_falseTrue
import Theorems.hex_3a.hex_44.Thm_Scott1980_Neighborhood_Example23_scan_append_true


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise216
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise216
theorem _root_.solution : SatisfiesParityEquations Example23.parityMap where
  one x := by
    apply Element.ext
    intro Y
    rw [Example23.parityMap_toElementMap_sigmaElt]
    constructor
    · rintro ⟨τ, _, hval⟩
      rwa [Example23.scan_append_true] at hval
    · intro hval
      exact ⟨[], by rw [cone_nil]; exact x.master_mem, by rwa [Example23.scan_append_true]⟩
  zeroOne x := by
    apply Element.ext
    intro Y
    rw [Example23.parityMap_toElementMap_sigmaElt]
    constructor
    · rintro ⟨τ, _, hval⟩
      rwa [Example23.scan_append_falseTrue] at hval
    · intro hval
      exact ⟨[], by rw [cone_nil]; exact x.master_mem, by rwa [Example23.scan_append_falseTrue]⟩
  zeroZero x := by
    apply Element.ext
    intro Y
    rw [Example23.parityMap_toElementMap_sigmaElt, Example23.parityMap_toElementMap_mem]
    constructor
    · rintro ⟨τ, hτ, hval⟩
      exact ⟨τ, hτ, by rwa [Example23.scan_append_falseFalse] at hval⟩
    · rintro ⟨τ, hτ, hval⟩
      exact ⟨τ, hτ, by rwa [Example23.scan_append_falseFalse]⟩
end Scott1980.Neighborhood.Exercise216
