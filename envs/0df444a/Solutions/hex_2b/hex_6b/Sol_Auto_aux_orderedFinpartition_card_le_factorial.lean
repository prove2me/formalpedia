-- Prove2me | solution 1 for Auto.aux_orderedFinpartition_card_le_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:42:05.900063+00:00
-- url     : https://prove2.me/submissions/fc48c1a7-1456-4e50-93a9-9706044e3d3a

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
theorem _root_.solution (N : ℕ) :
    Fintype.card (OrderedFinpartition N) ≤ N.factorial := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      calc
        Fintype.card (OrderedFinpartition (N + 1)) =
            ∑ c : OrderedFinpartition N, Fintype.card (Option (Fin c.length)) := by
              rw [← Fintype.card_sigma]
              exact (Fintype.card_congr (OrderedFinpartition.extendEquiv N)).symm
        _ = ∑ c : OrderedFinpartition N, (c.length + 1) := by
              congr with c
              simp
        _ ≤ ∑ _c : OrderedFinpartition N, (N + 1) := by
              apply Finset.sum_le_sum
              intro c _
              exact Nat.succ_le_succ c.length_le
        _ = Fintype.card (OrderedFinpartition N) * (N + 1) := by simp
        _ ≤ N.factorial * (N + 1) := Nat.mul_le_mul_right _ ih
        _ = (N + 1).factorial := by rw [Nat.factorial_succ, Nat.mul_comm]
end Auto
