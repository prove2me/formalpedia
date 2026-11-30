-- Prove2me | solution 1 for OlevskiiGram.bp_induction_rhs_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:36:18.119545+00:00
-- url     : https://prove2.me/submissions/b4b769f1-f0ac-418d-8f89-da4db346dd42

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    (s : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (s i - s (m + 1))) =
      (∑ i ∈ Finset.range m, (s i - s m)) +
        (s m - s (m + 1)) * (m + 1 : ℝ) := by
  rw [Finset.sum_range_succ]
  calc
    (∑ i ∈ Finset.range m, (s i - s (m + 1))) + (s m - s (m + 1))
        = (∑ i ∈ Finset.range m, ((s i - s m) + (s m - s (m + 1)))) +
            (s m - s (m + 1)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _hi
          ring
    _ = ((∑ i ∈ Finset.range m, (s i - s m)) +
            ∑ _i ∈ Finset.range m, (s m - s (m + 1))) +
            (s m - s (m + 1)) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.range m, (s i - s m)) +
          (s m - s (m + 1)) * (m + 1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
          ring_nf
end OlevskiiGram
