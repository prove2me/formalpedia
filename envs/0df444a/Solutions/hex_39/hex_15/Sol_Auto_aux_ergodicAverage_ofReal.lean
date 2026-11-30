-- Prove2me | solution 1 for Auto.aux_ergodicAverage_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-11-30T02:19:34.581478+00:00
-- url     : https://prove2.me/submissions/93de32e0-7e0e-41a1-9c1b-7095c48ab2d2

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
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
theorem solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : ℕ) (f : Fin n → X → ℝ) (x : X) :
    aux_ergodicAverage S N (fun i y ↦ (f i y : ℂ)) x =
      (aux_realErgodicAverage S N f x : ℂ) := by
  simp [aux_ergodicAverage, aux_realErgodicAverage]
