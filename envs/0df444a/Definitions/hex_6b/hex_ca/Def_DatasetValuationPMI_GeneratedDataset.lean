-- Prove2me | Definitions.hex_6b.hex_ca.Def_DatasetValuationPMI_GeneratedDataset
-- name    : DatasetValuationPMI_GeneratedDataset
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:50.069145+00:00
-- url     : https://prove2.me/theorems/6bcaced4-c8f6-54aa-a6fe-d0c54475e4b3
-- title:
--   Finite recoverable generated-dataset benchmark
-- statement:
--   Defines finite probability masses and channels, finite Shannon mutual information, and the Appendix F generator in which correlated latent proportions pass independently through two dataset-generation channels and are deterministically recoverable from the respective labeled datasets. The final-label XOR uses every prefix label, implementing the surrounding prose's XOR sum.
-- source:
--   arXiv:2405.18253v4, Section F.1, pp. 42-43

import Mathlib

noncomputable section

namespace DatasetValuationPMI

/-- A finite probability mass function. -/
structure FinitePMF (α : Type*) [Fintype α] where
  val : α → ℝ
  nonnegative : ∀ x, 0 ≤ val x
  sum_eq_one : ∑ x, val x = 1

instance {α : Type*} [Fintype α] : CoeFun (FinitePMF α) (fun _ => α → ℝ) :=
  ⟨FinitePMF.val⟩

/-- A finite conditional probability mass function. -/
structure FiniteChannel (α β : Type*) [Fintype β] where
  prob : α → β → ℝ
  nonnegative : ∀ x y, 0 ≤ prob x y
  sum_eq_one : ∀ x, ∑ y, prob x y = 1

/-- Left marginal of a finite joint mass. -/
def finiteMarginalLeft {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (x : α) : ℝ :=
  ∑ y, p x y

/-- Right marginal of a finite joint mass. -/
def finiteMarginalRight {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (y : β) : ℝ :=
  ∑ x, p x y

/-- Finite Shannon mutual information.  A zero joint-mass cell contributes zero; for a
probability mass, every positive joint cell has positive marginals. -/
def finiteMutualInformation {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) : ℝ :=
  ∑ x, ∑ y,
    if p x y = 0 then 0
    else p x y * Real.log (p x y / (finiteMarginalLeft p x * finiteMarginalRight p y))

/-- XOR of a binary label list. -/
def xorLabels (bits : List Bool) : Bool :=
  bits.foldl Bool.xor false

/-- Appendix F.1's repaired last-bit construction.  The printed product/index binds `j` but
uses `L_D(i)`; this definition uses every prefix label (the source's surrounding "XOR sum")
and appends `xor(prefix) xor lowProportion`. -/
def xorCompletedLabels (initialBits : List Bool) (lowProportion : Bool) : List Bool :=
  initialBits ++ [Bool.xor (xorLabels initialBits) lowProportion]

/-- The Appendix F benchmark: correlated latent proportions pass independently through the two
dataset-generation channels, and each generated labeled dataset deterministically reveals its
own latent proportion. -/
structure GeneratedDatasetBenchmark
    (RD RT D T : Type*) [Fintype RD] [Fintype RT] [Fintype D] [Fintype T] where
  latentJoint : FinitePMF (RD × RT)
  generateD : FiniteChannel RD D
  generateT : FiniteChannel RT T
  recoverD : D → RD
  recoverT : T → RT
  recoverD_of_positive : ∀ r d, 0 < generateD.prob r d → recoverD d = r
  recoverT_of_positive : ∀ r t, 0 < generateT.prob r t → recoverT t = r

/-- Joint mass of the generated datasets, including the labels. -/
def generatedDatasetJoint
    {RD RT D T : Type*} [Fintype RD] [Fintype RT] [Fintype D] [Fintype T]
    (B : GeneratedDatasetBenchmark RD RT D T) (d : D) (t : T) : ℝ :=
  ∑ rD, ∑ rT,
    B.latentJoint (rD, rT) * B.generateD.prob rD d * B.generateT.prob rT t

/-- Joint mass of the two latent proportions. -/
def latentProportionJoint
    {RD RT D T : Type*} [Fintype RD] [Fintype RT] [Fintype D] [Fintype T]
    (B : GeneratedDatasetBenchmark RD RT D T) (rD : RD) (rT : RT) : ℝ :=
  B.latentJoint (rD, rT)

end DatasetValuationPMI


