-- Prove2me | solution 1 for Auto.nMultiplierRho_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:52:29.275135+00:00
-- url     : https://prove2.me/submissions/eb8abfd6-9cc1-445a-a08a-45989d53b1f0

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_d9.hex_01.Thm_Auto_aux_memW0_re
public import Theorems.hex_f7.hex_22.Thm_Auto_nMultiplierRhoComplex_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    MemW0 (nMultiplierRho γ hkn ι i j) := by
  exact aux_memW0_re (nMultiplierRhoComplex_memW0 γ hkn ι i j)
end Auto
