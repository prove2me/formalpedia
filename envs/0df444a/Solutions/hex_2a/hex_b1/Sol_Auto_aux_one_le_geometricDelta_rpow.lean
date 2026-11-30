-- Prove2me | solution 1 for Auto.aux_one_le_geometricDelta_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:25.158742+00:00
-- url     : https://prove2.me/submissions/25f27987-f620-438b-9d85-660a979069ec

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n)
    (γ : GeometricParameters n) :
    1 ≤ Real.rpow (geometricDelta γ : ℝ)
      (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) := by
  have hdelta_nat : 1 ≤ geometricDelta γ := by
    unfold geometricDelta
    omega
  have hdelta : (1 : ℝ) ≤ (geometricDelta γ : ℝ) := by
    exact_mod_cast hdelta_nat
  have hindex : (k : ℤ) - (n : ℤ) + 1 ≤ 1 := by
    omega
  have hpow : (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) ≤ (2 : ℝ) ^ (1 : ℤ) :=
        zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hindex
      _ = 2 := by norm_num
  have hexp : 0 ≤ 2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) := by
    linarith
  exact Real.one_le_rpow hdelta hexp
end Auto
