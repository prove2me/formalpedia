-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.position_wedge
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:44.828414+00:00
-- url     : https://prove2.me/submissions/1cbde5cf-4c6d-45e8-9066-b9f7fed8a5e8

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_90.hex_85.Thm_GlobalTheory_UnitaryTrick_kronFam_wedge
import Theorems.hex_49.hex_ac.Thm_GlobalTheory_UnitaryTrick_position_eq
import Theorems.hex_68.hex_40.Thm_GlobalTheory_UnitaryTrick_sum_det_updateCol
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_UnitaryTrick_wedge_apply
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
theorem solution (ι : K → I) (hι : Function.Injective ι) (Z : Matrix I I ℂ)
    (hZ : ∀ x l, x ∉ Set.range ι → Z x (ι l) = 0) :
    (∑ i : K, intersection_update_fsHerm_neg_one i) Z *ᵥ wedge ι = (∑ l, Z (ι l) (ι l)) • wedge ι := by
  ext g
  simp only [LinearMap.sum_apply, sum_mulVec, Finset.sum_apply, position_eq, kronFam_wedge, Pi.smul_apply, wedge_apply,
    smul_eq_mul]
  have := sum_det_updateCol (of fun l j => (1 : Matrix I I ℂ) (g j) (ι l)) (of fun l m => Z (ι m) (ι l))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  congr 1
  ext l j
  by_cases hj : j = i
  · subst hj
    simp only [of_apply, Pi.mulSingle_eq_same, updateCol_self, mul_apply, one_apply]
    by_cases hx : g j ∈ Set.range ι
    · obtain ⟨m, hm⟩ := hx
      simp [← hm, hι.eq_iff]
    · rw [hZ _ _ hx]
      refine (Finset.sum_eq_zero fun m _ => ?_).symm
      rw [if_neg fun h => hx ⟨m, h.symm⟩, mul_zero]
  · simp [updateCol_ne hj, Pi.mulSingle_eq_of_ne hj]
