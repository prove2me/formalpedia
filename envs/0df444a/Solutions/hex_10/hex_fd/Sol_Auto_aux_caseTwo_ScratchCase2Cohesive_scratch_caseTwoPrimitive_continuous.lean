-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoPrimitive_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:38.558342+00:00
-- url     : https://prove2.me/submissions/fd82e122-f5e7-4b10-9579-a56cd71fc0e4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_1c.hex_e5.Thm_Auto_aux_caseTwo_scratch_cumulativeIic_hasDerivAt
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    Continuous (scratch_caseTwoPrimitive γ hkn ι i j) := by
  have hrhoCont : Continuous (nMultiplierRho γ hkn ι i j) :=
    (nMultiplierRho_memW0 γ hkn ι i j).1
  have hrhoInt : Integrable (nMultiplierRho γ hkn ι i j) :=
    Auto.aux_memW0_integrable_of_addHaar
      (nMultiplierRho_memW0 γ hkn ι i j)
  have hdiff : Differentiable ℝ (scratch_caseTwoPrimitive γ hkn ι i j) := by
    intro x
    change DifferentiableAt ℝ
      (fun y : ℝ => ∫ q : ℝ in Set.Iic y, nMultiplierRho γ hkn ι i j q) x
    exact (scratch_cumulativeIic_hasDerivAt hrhoCont hrhoInt x).differentiableAt
  exact hdiff.continuous
end Auto.aux_caseTwo.ScratchCase2Cohesive
