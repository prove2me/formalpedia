-- Prove2me | solution 1 for Auto.aux_positivityCoordinatePerm_cubeCorner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:54.041741+00:00
-- url     : https://prove2.me/submissions/09344bc3-1d6b-49cb-b844-4d7fe05d6d7e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_5a.hex_1b.Thm_Auto_aux_positivityCoordinatePerm_apply_index
public import Theorems.hex_72.hex_88.Thm_Auto_aux_positivityCubeEquiv_apply_index

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (i : Fin (k + 1))
    (y : RealVector (k + 1) × RealVector (k + 1))
    (h : Fin (k + 1) → Fin 2) :
    aux_positivityCoordinatePerm k i (cubeCorner y h) =
      cubeCorner (aux_positivityCoordinatePerm k i y.1,
        aux_positivityCoordinatePerm k i y.2) (aux_positivityCubeEquiv k i h) := by
  funext q
  obtain ⟨j, rfl⟩ := (aux_positivityIndexPerm k i).surjective q
  rw [aux_positivityCoordinatePerm_apply_index]
  unfold cubeCorner
  rw [aux_positivityCubeEquiv_apply_index]
  change (if h j = 0 then y.1 j else y.2 j) =
    if h j = 0 then aux_positivityCoordinatePerm k i y.1 (aux_positivityIndexPerm k i j)
    else aux_positivityCoordinatePerm k i y.2 (aux_positivityIndexPerm k i j)
  rw [aux_positivityCoordinatePerm_apply_index, aux_positivityCoordinatePerm_apply_index]
end Auto
