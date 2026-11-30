-- Prove2me | solution 1 for Auto.betterInduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:50:22.455889+00:00
-- url     : https://prove2.me/submissions/86fe66fa-6bf5-4451-81e3-124f63c622c1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_2c.hex_aa.Thm_Auto_aux_inductPositiveTerms_mono
public import Theorems.hex_2f.hex_d8.Thm_Auto_inductPositiveTermsByInduction
public import Theorems.hex_8d.hex_17.Thm_Auto_aux_betterInduction_recursive_constant_le_better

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
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    InductPositiveTerms n k (C_betterInduction k) hk (by omega)
      (aux_one_le_C_betterInduction k) := by
  have hkn' : k ≤ n := by omega
  have hrec := inductPositiveTermsByInduction n k hk hkn'
  have hbound :
      C_inductPositiveTermsByInduction n (n - k) ≤ C_betterInduction k := by
    have h := aux_betterInduction.recursive_constant_le_better n (n - k) (Nat.sub_le _ _)
    simpa [Nat.sub_sub_self hkn'] using h
  exact aux_inductPositiveTerms_mono hk hkn'
    (aux_one_le_C_inductPositiveTermsByInduction n (n - k))
    (aux_one_le_C_betterInduction k) hbound hrec
end Auto
