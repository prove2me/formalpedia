-- Prove2me | solution 1 for Auto.aux_dyadic_gaussian_term_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:35.689686+00:00
-- url     : https://prove2.me/submissions/5aded5d8-bd71-441f-8fa2-58670ac7a7d7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_35.hex_1e.Thm_Auto_aux_twoDimensionalGaussian_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Integrable (fun v : RealPlane =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) := by
  have hq (r : Fin 2) : 0 < (2 : ℝ) ^ (m r) * p r j :=
    mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos (hp r) j)
  have hmem := aux_twoDimensionalGaussian_memW0
    (fun r => (2 : ℝ) ^ (m r) * p r j) u hq
  have hint : Integrable (twoDimensionalGaussian
      (fun r => (2 : ℝ) ^ (m r) * p r j) u) :=
    Auto.aux_memW0_integrable_of_addHaar hmem
  simpa [aux_dominatingGaussianTerm] using
    hint.const_mul (aux_gaussianDominationWeight m)
end Auto
