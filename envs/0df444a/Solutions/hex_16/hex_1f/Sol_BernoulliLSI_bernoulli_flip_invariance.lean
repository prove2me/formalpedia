-- Prove2me | solution 1 for BernoulliLSI.bernoulli_flip_invariance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:53.035931+00:00
-- url     : https://prove2.me/submissions/726e1823-b81b-4da3-82f0-4301d6ac5efa

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution (j : Fin n) :
    (bernoulliUniform n).map (flipCoord j) = bernoulliUniform n := by
  -- flipCoord j is a bijection (involutive) and count is invariant under bijections
  unfold bernoulliUniform
  have hinv : (flipCoord j).Involutive := fun ε => by
    simp only [flipCoord]
    ext i
    by_cases h : i = j
    · subst h; simp only [update_self, Bool.not_not]
    · rw [update_of_ne h, update_of_ne h]
  rw [Measure.map_smul]
  congr 1
  -- Show count measure is invariant under bijection
  ext s hs
  have hmeas : Measurable (flipCoord j) := measurable_of_finite _
  rw [Measure.map_apply hmeas hs]
  have hs1 : (flipCoord j ⁻¹' s).Finite := Set.toFinite _
  have hs2 : s.Finite := Set.toFinite _
  rw [Measure.count_apply_finite _ hs1]
  rw [Measure.count_apply_finite _ hs2]
  -- Need: hs1.toFinset.card = hs2.toFinset.card
  -- This follows from bijection: preimage of s under bijection has same cardinality
  have h_eq : hs1.toFinset = hs2.toFinset.image (flipCoord j) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨flipCoord j x, hx, hinv x⟩
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      exact hinv y
  rw [h_eq, Finset.card_image_of_injective _ hinv.injective]
end BernoulliLSI
