-- Prove2me | solution 1 for SYK.normalizedHamiltonian_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:48.099261+00:00
-- url     : https://prove2.me/submissions/fd816c04-7e71-4200-97d2-36eeaca176b3

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
public import Theorems.hex_ee.hex_41.Thm_SYK_normalizedHamiltonian_affine
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices


attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.normalizedHamiltonian_zero

set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (s : ℝ) (g : CouplingSpace P.N P.q) :
    normalizedHamiltonian P M (s • g) = s • normalizedHamiltonian P M g := by
  simpa using normalizedHamiltonian_affine P M 0 g s
end SYK
