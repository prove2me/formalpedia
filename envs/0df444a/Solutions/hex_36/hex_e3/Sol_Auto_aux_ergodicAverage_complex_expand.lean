-- Prove2me | solution 1 for Auto.aux_ergodicAverage_complex_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:13:29.989877+00:00
-- url     : https://prove2.me/submissions/fed86039-4010-459e-a5a5-a9240eeadc9b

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
public import Theorems.hex_75.hex_1c.Thm_Auto_aux_complex_product_expand
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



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
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : ℕ) (f : Fin n → X → ℂ) (x : X) :
    ergodicAverage S N f x =
      ∑ ε : Fin n → Fin 2, aux_complexComponentPhase ε *
        (aux_realErgodicAverage S N (complexComponent ε f) x : ℂ) := by
  unfold ergodicAverage
  unfold aux_ergodicAverage aux_realErgodicAverage
  have hprod : ∀ m : ℕ,
      (∏ i, f i ((S.transformation i)^[m] x)) =
        ∑ ε : Fin n → Fin 2, aux_complexComponentPhase ε *
          (∏ i, (complexComponent ε f i ((S.transformation i)^[m] x) : ℂ)) := by
    intro m
    simpa only [complexComponent] using
      (aux_complex_product_expand (fun i y ↦ f i ((S.transformation i)^[m] y)) x)
  simp_rw [hprod]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]
end Auto
