-- Prove2me | solution 1 for Auto.aux_atomicOne_extendLeft_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:48:39.087159+00:00
-- url     : https://prove2.me/submissions/35735d7f-2367-49ff-a648-a1b8a252ca1c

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
    ∏ j, C_gaussianBumpDecay
      ((OrderedFinpartition.atomic 1).extendLeft.partSize j) 4 =
      C_gaussianBumpDecay 1 4 * C_gaussianBumpDecay 1 4 := by
  have hpartSize (j : Fin (OrderedFinpartition.atomic 1).extendLeft.length) :
      (OrderedFinpartition.atomic 1).extendLeft.partSize j = 1 := by
    rw [OrderedFinpartition.extendLeft_partSize,
      OrderedFinpartition.atomic_partSize]
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  simp [hpartSize, OrderedFinpartition.extendLeft_length,
    OrderedFinpartition.atomic_length, pow_two]
end Auto
