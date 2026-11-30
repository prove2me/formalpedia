-- Prove2me | Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
-- name    : Lc_LiCriterion_HadamardSummabilityBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:26:09.916506+00:00
-- url     : https://prove2.me/theorems/077c90c7-b1d8-4724-a329-26a7bcbc5f35
-- title:
--   Hadamard Summability Bridge
-- statement:
--   Definitions and structural lemmas for Hadamard Summability Bridge, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardSummabilityBridge.lean

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Theorems.hex_bb.hex_d8.Thm_LiCriterion_xi_zeros_are_nontrivial_zeros
import Theorems.hex_fc.hex_ae.Thm_XiZeros_xi_zeros_are_nontrivial_zeros

set_option autoImplicit false
open Complex
open scoped Topology
namespace LiCriterion
noncomputable def xiZeroSet : Hadamard.ZeroSet riemannXi where
  Zero := NontrivialZero
  z := fun ρ => ρ.val
  isZero := by
    intro ρ
    exact (xi_zeros_are_nontrivial_zeros (s := ρ.val)).2 ⟨ρ, rfl⟩
end LiCriterion


