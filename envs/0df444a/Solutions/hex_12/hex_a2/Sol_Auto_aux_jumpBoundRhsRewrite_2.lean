-- Prove2me | solution 2 for Auto.aux_jumpBoundRhsRewrite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:24:32.726272+00:00
-- url     : https://prove2.me/submissions/633800c5-af10-4912-ab4e-b25453ef6a9b

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_bd.hex_a8.Thm_Auto_aux_inputNormProductSq

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (C G : ℝ) (hC : 0 ≤ C)
    (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    ENNReal.ofReal C * ENNReal.ofReal G *
        ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
      ENNReal.ofReal
          (C * (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal) ^ 2) *
        ENNReal.ofReal G := by
  calc
    ENNReal.ofReal C * ENNReal.ofReal G *
        ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
        (ENNReal.ofReal C *
          ENNReal.ofReal ((∏ i,
            (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal) ^ 2)) *
          ENNReal.ofReal G := by
            rw [aux_inputNormProductSq f hf, Finset.prod_pow]
            ac_rfl
    _ = ENNReal.ofReal
          (C * (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal) ^ 2) *
        ENNReal.ofReal G := by rw [ENNReal.ofReal_mul hC]
end Auto
