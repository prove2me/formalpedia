-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.position_lie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:36.934556+00:00
-- url     : https://prove2.me/submissions/60c3c6a9-e5ba-43c9-82a3-71a84ee81c04

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_UnitaryTrick_kronFam_mul
import Theorems.hex_49.hex_ac.Thm_GlobalTheory_UnitaryTrick_position_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
theorem solution (Y Z : Matrix I I ℂ) :
    (∑ i : K, intersection_update_fsHerm_neg_one i) (Y * Z - Z * Y) = (∑ i : K, intersection_update_fsHerm_neg_one i) Y * (∑ i : K, intersection_update_fsHerm_neg_one i) Z -
      (∑ i : K, intersection_update_fsHerm_neg_one i) Z * (∑ i : K, intersection_update_fsHerm_neg_one i) Y := by
  simp only [LinearMap.sum_apply, Finset.sum_mul_sum, map_sub]
  rw [Finset.sum_comm (f := fun i j => intersection_update_fsHerm_neg_one i Z * intersection_update_fsHerm_neg_one j Y), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [position_eq, kronFam_mul, Pi.mulSingle_mul]
  · intro j _ hj
    simp only [position_eq, kronFam_mul]
    rw [(Pi.mulSingle_commute (f := fun _ : K => Matrix I I ℂ) hj Z Y).eq, sub_self]
  · simp
