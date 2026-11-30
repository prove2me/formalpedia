-- Prove2me | solution 1 for ClassicalComplexWPT.constantOneSeq_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:11:25.615934+00:00
-- url     : https://prove2.me/submissions/3905fb4e-e15d-465b-b466-23c9b5c68d3f

import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
import Definitions.hex_c4.hex_6a.Def_ClassicalComplexWPT_L1PowerSeries
import Definitions.hex_8c.hex_30.Def_ClassicalComplexWPT_Basic
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
import Definitions.hex_32.hex_d2.Def_ClassicalComplexWPT_PreparationSequences
import Definitions.hex_d4.hex_0a.Def_ClassicalComplexWPT_WeightedGermEvaluation
import Mathlib.Analysis.Analytic.Uniqueness
import Definitions.hex_fd.hex_4d.Def_ClassicalComplexWPT_PreparationUniqueness
import Theorems.hex_9e.hex_bb.Thm_ClassicalComplexWPT_lastAxis_apply
import Theorems.hex_46.hex_fb.Thm_ClassicalComplexWPT_lastSlice_zero
import Theorems.hex_6e.hex_c5.Thm_ClassicalComplexWPT_monomial_zero
import Theorems.hex_1f.hex_3b.Thm_ClassicalComplexWPT_normalizedOriginCoeffs_apply
import Theorems.hex_06.hex_5f.Thm_ClassicalComplexWPT_originWeightedCoeffs_apply
import Theorems.hex_5b.hex_55.Thm_ClassicalComplexWPT_seqDivisionOperatorInput_apply
import Theorems.hex_90.hex_04.Thm_ClassicalComplexWPT_seqDivisionPerturbationMap_apply
import Theorems.hex_65.hex_28.Thm_ClassicalComplexWPT_seqDivisionRhsInput_apply
import Theorems.hex_8e.hex_e0.Thm_ClassicalComplexWPT_seqHighShift_divisionRemainder
import Theorems.hex_35.hex_8b.Thm_ClassicalComplexWPT_seqHighShift_divisionRemainderGlobal
import Theorems.hex_92.hex_65.Thm_ClassicalComplexWPT_weightedLastCoeffs_apply
attribute [local simp] ClassicalComplexWPT.lastAxis_apply
attribute [local simp] ClassicalComplexWPT.lastSlice_zero
attribute [local simp] ClassicalComplexWPT.monomial_zero
attribute [local simp] ClassicalComplexWPT.normalizedOriginCoeffs_apply
attribute [local simp] ClassicalComplexWPT.originWeightedCoeffs_apply
attribute [local simp] ClassicalComplexWPT.seqDivisionOperatorInput_apply
attribute [local simp] ClassicalComplexWPT.seqDivisionPerturbationMap_apply
attribute [local simp] ClassicalComplexWPT.seqDivisionRhsInput_apply
attribute [local simp] ClassicalComplexWPT.seqHighShift_divisionRemainder
attribute [local simp] ClassicalComplexWPT.seqHighShift_divisionRemainderGlobal
attribute [local simp] ClassicalComplexWPT.weightedLastCoeffs_apply



set_option autoImplicit true
open Filter
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT
namespace ClassicalComplexWPT
theorem _root_.solution (k : ℕ) :
    constantOneSeq k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [constantOneSeq, lp.single_apply]
  · simp [constantOneSeq, lp.single_apply, hk]
end ClassicalComplexWPT
