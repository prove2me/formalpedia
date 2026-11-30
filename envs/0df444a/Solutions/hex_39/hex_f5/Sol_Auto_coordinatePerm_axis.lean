-- Prove2me | solution 1 for Auto.coordinatePerm_axis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:07:55.473554+00:00
-- url     : https://prove2.me/submissions/7b8fb70d-2545-48cd-b5b1-631116d72f4e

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
public import Theorems.hex_36.hex_3f.Thm_Auto_coordinatePerm_apply_index
public import Theorems.hex_be.hex_48.Thm_Auto_aux_aToLambda_coordinatePerm_apply_index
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
theorem _root_.solution {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    coordinatePerm π (coordinateAxis i) = coordinateAxis (π i) := by
  ext j
  by_cases hj : j = π i
  · subst j
    rw [coordinatePerm_apply_index]
    simp [coordinateAxis]
  · obtain ⟨k, hk⟩ := π.surjective j
    rw [← hk, coordinatePerm_apply_index]
    simp [coordinateAxis]
end Auto
