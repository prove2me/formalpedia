-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_pair_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:50:42.271766+00:00
-- url     : https://prove2.me/submissions/1c4abb8d-0e31-448f-b3e5-2a11ded068e4

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7d.hex_bc.Thm_Auto_aux_reductionGaussianExpansion_weight_split
public import Theorems.hex_23.hex_2f.Thm_Auto_aux_gaussianDomination_gaussianRescale_nonneg
public import Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v) := by
  let f0 : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 6)) *
      gaussianRescale ((2 : ℝ) ^ a * p 0 j) ((W u v).1)
  let f1 : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 6)) *
      gaussianRescale ((2 : ℝ) ^ a * p 1 j) ((W u v).2)
  have hp0 : 0 < p 0 j := aux_spacedSequence_pos (hp 0) j
  have hp1 : 0 < p 1 j := aux_spacedSequence_pos (hp 1) j
  have hsixth (a : ℕ) : (1 - (7 / 6 : ℝ)) * (a : ℝ) = -((a : ℝ) / 6) := by
    ring
  have hf0 : Summable f0 := by
    simpa [f0, hsixth] using
      aux_gaussianDomination_weight_summable (7 / 6 : ℝ) (p 0 j) ((W u v).1)
        (by norm_num) hp0
  have hf1 : Summable f1 := by
    simpa [f1, hsixth] using
      aux_gaussianDomination_weight_summable (7 / 6 : ℝ) (p 1 j) ((W u v).2)
        (by norm_num) hp1
  have hf0nonneg (a : ℕ) : 0 ≤ f0 a := by
    dsimp [f0]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianDomination_gaussianRescale_nonneg
        (mul_pos (pow_pos (by norm_num) _) hp0) _)
  have hf1nonneg (a : ℕ) : 0 ≤ f1 a := by
    dsimp [f1]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianDomination_gaussianRescale_nonneg
        (mul_pos (pow_pos (by norm_num) _) hp1) _)
  have hprod := aux_summable_finTwo_product hf0nonneg hf1nonneg hf0 hf1
  convert hprod using 1
  funext m
  rw [aux_reductionGaussianExpansion_weight_split]
  simp only [twoDimensionalGaussian, gaussianExpansionPair]
  dsimp [f0, f1]
  ring_nf
end Auto
