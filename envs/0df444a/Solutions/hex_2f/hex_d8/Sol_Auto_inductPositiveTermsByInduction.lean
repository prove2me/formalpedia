-- Prove2me | solution 1 for Auto.inductPositiveTermsByInduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:49:27.314393+00:00
-- url     : https://prove2.me/submissions/17c8ca6a-b182-48e0-aff1-74557e5aa013

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_49.hex_70.Thm_Auto_aux_inductPositiveTermsByInduction_distance

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    InductPositiveTerms n k
      (C_inductPositiveTermsByInduction n (n - k)) hk hkn
      (aux_one_le_C_inductPositiveTermsByInduction n (n - k)) := by
  convert aux_inductPositiveTermsByInduction.distance n (hk.trans hkn) (n - k) (by omega) using 1;
    omega
end Auto
