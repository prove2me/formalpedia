-- Prove2me | solution 1 for Auto.aux_rv_eLpNorm_ofReal_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:19:07.784764+00:00
-- url     : https://prove2.me/submissions/1ef69005-29a2-46c5-9d9f-c120be5d2b0f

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
public import Theorems.hex_5c.hex_63.Thm_Auto_aux_rv_eLpNorm_ofReal

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (p : Fin n → ℝ≥0∞)
    (f : Fin n → rteRealVector n → ℝ) :
    (∏ i, eLpNorm (fun x ↦ (f i x : ℂ)) (p i) volume ^ 2) =
      ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
  apply Finset.prod_congr rfl
  intro i _
  rw [aux_rv_eLpNorm_ofReal]
end Auto
