-- Prove2me | solution 1 for Auto.vanishingKernelIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:34.791747+00:00
-- url     : https://prove2.me/submissions/d4940524-e98f-422d-9abe-d60a84bfa365

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_29.hex_0a.Thm_Auto_aux_terminalSandwichSeminorm_eq_zero
public import Theorems.hex_bd.hex_30.Thm_Auto_aux_terminalVanishingDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ (γ : GeometricParameters n), γ.k = n → ∀ i : Fin γ.k,
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (hMultiplier γ) i) = 0) ∧
      VanishingDiagonal n n 1 hn le_rfl (by norm_num) := by
  constructor
  · intro γ hγ i
    exact aux_terminalSandwichSeminorm_eq_zero hn γ hγ i
  · exact aux_terminalVanishingDiagonal hn
end Auto
