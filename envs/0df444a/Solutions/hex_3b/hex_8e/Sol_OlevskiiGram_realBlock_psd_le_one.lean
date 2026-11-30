-- Prove2me | solution 1 for OlevskiiGram.realBlock_psd_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:11:36.467398+00:00
-- url     : https://prove2.me/submissions/0de830c9-538a-412f-a0f7-b0cf5be74084

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Theorems.hex_51.hex_52.Thm_OlevskiiGram_realBlock_quadraticForm
import Theorems.hex_4e.hex_e1.Thm_OlevskiiGram_realBlock_one_sub_quadraticForm

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) :
    ComplexHermitian G → ComplexLoewnerBetweenZeroAndOne G →
      let Gtilde := realBlockMatrix (complexReMatrix G) (complexImMatrix G)
      RealSymmetric Gtilde ∧ RealLoewnerBetweenZeroAndOne Gtilde := by
  intro hHerm hLoewner
  dsimp
  constructor
  · intro a b
    cases a with
    | inl i =>
        cases b with
        | inl j =>
            dsimp [realBlockMatrix, complexReMatrix]
            have h := congrArg Complex.re (hHerm j i)
            simpa using h
        | inr j =>
            dsimp [realBlockMatrix, complexImMatrix]
            have h := congrArg Complex.im (hHerm i j)
            simpa using h.symm
    | inr i =>
        cases b with
        | inl j =>
            dsimp [realBlockMatrix, complexImMatrix]
            have h := congrArg Complex.im (hHerm j i)
            simpa using h
        | inr j =>
            dsimp [realBlockMatrix, complexReMatrix]
            have h := congrArg Complex.re (hHerm j i)
            simpa using h
  · constructor
    · intro x
      rw [realBlock_quadraticForm]
      exact hLoewner.1 _
    · intro x
      rw [realBlock_one_sub_quadraticForm]
      exact hLoewner.2 _
end OlevskiiGram
