-- Prove2me | solution 1 for Auto.aux_N3_middle_middle_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:53:45.981894+00:00
-- url     : https://prove2.me/submissions/1e27baec-e772-43b2-af1c-52efacf09b0f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∏ j, C_gaussianBumpDecay
      (((((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
        aux_faaAtomicOneMiddleIndex).partSize j)) 5) =
      C_gaussianBumpDecay 3 5 := by
  let : Unique
      (Fin ((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).length) := by
    change Unique (Fin 1)
    infer_instance
  have hinter :
      ((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).partSize
        aux_faaAtomicOneMiddleIndex = 2 := by
    have hindex : aux_faaAtomicOneMiddleIndex = aux_faaAtomicOneIndex :=
      Subsingleton.elim _ _
    rw [hindex, OrderedFinpartition.extendMiddle_partSize, Function.update_self]
    change 1 + 1 = 2
    norm_num
  have hpartSize :
      (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
        aux_faaAtomicOneMiddleIndex).partSize aux_faaAtomicOneMiddleIndex = 3 := by
    rw [OrderedFinpartition.extendMiddle_partSize, Function.update_self, hinter]
  let : Unique
      (Fin (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
        aux_faaAtomicOneMiddleIndex).length) := by
    change Unique (Fin 1)
    infer_instance
  rw [Fintype.prod_unique]
  have hdefault :
      (default : Fin (((OrderedFinpartition.atomic 1).extendMiddle
        aux_faaAtomicOneIndex).extendMiddle
        aux_faaAtomicOneMiddleIndex).length) = aux_faaAtomicOneMiddleIndex :=
    Subsingleton.elim _ _
  rw [hdefault, hpartSize]
end Auto
