-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinate_concat_eq_neg_add_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:31:11.324863+00:00
-- url     : https://prove2.me/submissions/2e31c065-516a-483a-aaa1-9b33cb888617

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_d4.hex_33.Thm_Auto_aux_aToLambda_coordinate_concat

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
    coordinate d i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) =
      -x + (r + coordinateSum x) • Pi.single i (1 : ℝ) := by
  rw [coordinate_concat]
  funext q
  by_cases hq : q = i
  · subst q
    simp
    ring
  · simp [hq]
end Auto.aux_aToLambda
