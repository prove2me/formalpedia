-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinatePerm_concat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:19:10.253696+00:00
-- url     : https://prove2.me/submissions/c6a30f30-1882-4e60-a493-cb19c3c6ee88

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_be.hex_48.Thm_Auto_aux_aToLambda_coordinatePerm_apply_index
public import Theorems.hex_25.hex_a2.Thm_Auto_aux_aToLambda_indexPerm_zero
public import Theorems.hex_96.hex_38.Thm_Auto_aux_aToLambda_indexPerm_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) (i : Fin (d + 1))
    (r : ℝ) (x : RealVector (d + 1)) :
    coordinatePerm d i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) =
      (i.insertNth r (eraseVector i x) : RealVector (d + 1)) := by
  funext q
  by_cases hq : q = i
  · subst q
    calc
      coordinatePerm d i
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) i =
          coordinatePerm d i
            (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x))
              (indexPerm d i 0) := by rw [indexPerm_zero]
      _ = (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) 0 :=
        coordinatePerm_apply_index d i _ 0
      _ = r := by simp [concatVector]
      _ = (i.insertNth r (eraseVector i x) : RealVector (d + 1)) i :=
        (Fin.insertNth_apply_same (α := fun _ : Fin (d + 1) => ℝ)
          i r (eraseVector i x)).symm
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hq
    subst q
    calc
      coordinatePerm d i
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x))
          (i.succAbove j) =
          coordinatePerm d i
            (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x))
              (indexPerm d i j.succ) := by rw [indexPerm_succ]
      _ = (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) j.succ :=
        coordinatePerm_apply_index d i _ j.succ
      _ = (eraseVector i x) j := by simp [concatVector]
      _ = (i.insertNth r (eraseVector i x) : RealVector (d + 1)) (i.succAbove j) :=
        (Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => ℝ)
          i r (eraseVector i x) j).symm
end Auto.aux_aToLambda
