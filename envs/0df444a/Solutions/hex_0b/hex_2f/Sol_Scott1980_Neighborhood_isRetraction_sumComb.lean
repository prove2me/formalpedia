-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_sumComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:44:57.094411+00:00
-- url     : https://prove2.me/submissions/47e227ff-4381-4aa1-94a9-e94064980046

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_0a.hex_77.Thm_Scott1980_Neighborhood_toElementMap_of_comp_eq_idMap
import Theorems.hex_63.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_idem_of_isRetraction
import Theorems.hex_72.hex_65.Thm_P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_left_72195b07b667
import Theorems.hex_f9.hex_2e.Thm_P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_right_5f3a7669a52c
import Theorems.hex_cd.hex_29.Thm_Scott1980_Neighborhood_jPlus_bot_eq_bot
import Theorems.hex_a4.hex_0c.Thm_Scott1980_Neighborhood_toElementMap_sumComb_of_left
import Theorems.hex_bb.hex_c7.Thm_Scott1980_Neighborhood_toElementMap_sumComb_of_right
import Theorems.hex_a8.hex_5c.Thm_Scott1980_Neighborhood_toElementMap_sumComb_of_neither
import Theorems.hex_4c.hex_6c.Thm_P2M_Scott1980_Neighborhood_outMap__comp_inMap__09688e66cf76
import Theorems.hex_73.hex_d6.Thm_P2M_Scott1980_Neighborhood_outMap__comp_inMap__bcd256e89612
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_c6.hex_59.Thm_Scott1980_Neighborhood_Exercise326_sum_element_trichotomy
import Theorems.hex_58.hex_88.Thm_Scott1980_Neighborhood_jPlus_comp_iPlus


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (sumComb a b) := by
  apply ext_of_toElementMap
  intro x
  rw [toElementMap_comp]
  rcases sum_element_trichotomy (jPlus.toElementMap x) with hL | hR | hN
  · rw [toElementMap_sumComb_of_left hL]
    set v := a.toElementMap (outMap₀.toElementMap (jPlus.toElementMap x)) with hv
    have hjy : jPlus.toElementMap (iPlus.toElementMap (inMap₀.toElementMap v))
        = inMap₀.toElementMap v := toElementMap_of_comp_eq_idMap jPlus_comp_iPlus _
    have hLy : ∃ X, U.mem X ∧
        (jPlus.toElementMap (iPlus.toElementMap (inMap₀.toElementMap v))).mem (inj₀ X) := by
      rw [hjy]; exact inMap₀_toElementMap_reaches_left v
    rw [toElementMap_sumComb_of_left hLy, hjy,
      toElementMap_of_comp_eq_idMap outMap₀_comp_inMap₀ v, toElementMap_idem_of_isRetraction ha]
  · rw [toElementMap_sumComb_of_right hR]
    set v := b.toElementMap (outMap₁.toElementMap (jPlus.toElementMap x)) with hv
    have hjy : jPlus.toElementMap (iPlus.toElementMap (inMap₁.toElementMap v))
        = inMap₁.toElementMap v := toElementMap_of_comp_eq_idMap jPlus_comp_iPlus _
    have hRy : ∃ Y, U.mem Y ∧
        (jPlus.toElementMap (iPlus.toElementMap (inMap₁.toElementMap v))).mem (inj₁ Y) := by
      rw [hjy]; exact inMap₁_toElementMap_reaches_right v
    rw [toElementMap_sumComb_of_right hRy, hjy,
      toElementMap_of_comp_eq_idMap outMap₁_comp_inMap₁ v, toElementMap_idem_of_isRetraction hb]
  · rw [toElementMap_sumComb_of_neither hN]
    apply toElementMap_sumComb_of_neither
    intro W hW
    rw [jPlus_bot_eq_bot, mem_bot] at hW
    exact hW
end Scott1980.Neighborhood
