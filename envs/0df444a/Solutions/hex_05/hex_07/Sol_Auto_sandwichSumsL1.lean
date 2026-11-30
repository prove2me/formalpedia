-- Prove2me | solution 1 for Auto.sandwichSumsL1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:42.804336+00:00
-- url     : https://prove2.me/submissions/9449f367-5faa-45ea-8230-fb669da96b1a

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c5.hex_8d.Thm_Auto_aux_multiplierIndexPartialSum_memW0
public import Theorems.hex_3a.hex_85.Thm_Auto_aux_sandwichMultiplierIndexPartialSum_sub_eq_sandwichKernel
public import Theorems.hex_04.hex_60.Thm_Auto_aux_eLpNorm_one_sandwichKernel
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (X : DoubleSequence γ.k)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k)
    (hX : MemDoubleSequence γ.k X)
    (hXι : ∀ ι, MemDoubleSequence γ.k (Xι ι))
    (hconverges : ∀ i : Fin γ.k, ∀ j : ℤ,
      Tendsto (fun N : ℕ => eLpNorm (multiplierIndexPartialSum γ Xι i j N - X i j) 1 volume)
        atTop (nhds 0)) :
    ∀ i : Fin γ.k, ∀ j : ℤ,
      Tendsto (fun N : ℕ =>
        eLpNorm (sandwichMultiplierIndexPartialSum γ Xι i j N - sandwichKernel γ X i j) 1 volume)
          atTop (nhds 0) := by
  intro i j
  apply (hconverges i j).congr'
  filter_upwards [] with N
  rw [aux_sandwichMultiplierIndexPartialSum_sub_eq_sandwichKernel]
  exact (aux_eLpNorm_one_sandwichKernel γ
    (multiplierIndexPartialDifference γ X Xι N) i j
    (Auto.aux_memW0_integrable_of_addHaar
      (Auto.aux_memW0_sub
        (aux_multiplierIndexPartialSum_memW0 γ Xι hXι i j N) (hX i j)))).symm
end Auto
