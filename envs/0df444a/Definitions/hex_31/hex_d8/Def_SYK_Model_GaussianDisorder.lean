-- Prove2me | Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
-- name    : SYK_Model_GaussianDisorder
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:57.933349+00:00
-- url     : https://prove2.me/theorems/31d8e12d-e96b-56fb-848e-44d7ad1ad5a7
-- title:
--   Gaussian Disorder
-- statement:
--   Definitions and structural lemmas for Gaussian Disorder, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
namespace SYK
abbrev CouplingSpace (N q : ℕ) :=
  EuclideanSpace ℝ ({s : Finset (Fin N) // s.card = q})
@[expose] noncomputable def standardGaussianMeasure (N q : ℕ) :
    Measure (CouplingSpace N q) :=
  GaussianConcentration.standardGaussianMeasureOnEuclidean
    ({s : Finset (Fin N) // s.card = q})
instance standardGaussianMeasure_isProbability (N q : ℕ) :
    IsProbabilityMeasure (standardGaussianMeasure N q) := by
  unfold standardGaussianMeasure
  infer_instance
@[expose] noncomputable def couplingScale (P : Params) : ℝ :=
  Real.sqrt ((P.q - 1).factorial / (P.N : ℝ) ^ (P.q - 1))
@[expose] noncomputable def normalizedHamiltonian
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g : CouplingSpace P.N P.q) : Matrix d d ℂ :=
  hamiltonian P M (fun I => couplingScale P * g I)
end SYK


