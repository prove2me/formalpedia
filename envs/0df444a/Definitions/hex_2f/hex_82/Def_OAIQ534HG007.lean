-- Prove2me | Definitions.hex_2f.hex_82.Def_OAIQ534HG007
-- name    : OAIQ534HG007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:42:35.640156+00:00
-- url     : https://prove2.me/theorems/2f82c8d8-e053-5804-84c4-6c34ea5e0e03
-- title:
--   Definitions bundle OAIQ534HG007 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 17 declarations of OpenAI's Lean: 12 definitions and 5 theorems. The definitions and types are `OAI.HarmonicCounterexample.FiniteControl.MatrixProduct`, `OAI.HarmonicCounterexample.FiniteControl.adjoint`, `OAI.HarmonicCounterexample.FiniteControl.adjointSpan`, `OAI.HarmonicCounterexample.FiniteControl.augmented`, `OAI.HarmonicCounterexample.FiniteControl.centralMatrix`, `OAI.HarmonicCounterexample.FiniteControl.conjugateWord`, `OAI.HarmonicCounterexample.FiniteControl.conjugateWordUnit`, `OAI.HarmonicCounterexample.FiniteControl.detMultilinear`, `OAI.HarmonicCounterexample.FiniteControl.expUnit`, `OAI.HarmonicCounterexample.FiniteControl.instNormedAlgebraRat_solutions`, `OAI.HarmonicCounterexample.FiniteControl.reachable`, `OAI.HarmonicCounterexample.FiniteControl.slProductToUnits`.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_ControlWords`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ControlWords.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ534HG008`; the statement `OAI.HarmonicCounterexample.FiniteControl.slProduct_has_finite_word`; the proof of `OAI.HarmonicCounterexample.FiniteControl.slProduct_has_finite_word`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ControlWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
attribute [local instance 100] LieRing.ofAssociativeRing
local instance instNormedAlgebraRat_solutions : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

def expUnit (x : A) : Aˣ := (NormedSpace.isUnit_exp x).unit

@[simp] lemma expUnit_val (x : A) : (expUnit x : A)=NormedSpace.exp x :=
  (NormedSpace.isUnit_exp x).unit_spec

def adjoint (h : Aˣ) : A →ₗ[ℝ] A where
  toFun X := (h:A)*X*(h⁻¹:Aˣ).val
  map_add' X Y := by simp only [mul_add,add_mul]
  map_smul' c X := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

omit [CompleteSpace A] in
@[simp] lemma adjoint_apply (h : Aˣ) (X : A) :
    adjoint h X=(h:A)*X*(h⁻¹:Aˣ).val := rfl

omit [CompleteSpace A] in
@[simp] lemma adjoint_one (X : A) : adjoint 1 X=X := by simp [adjoint]

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open NormedSpace Module
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
attribute [local instance 100] LieRing.ofAssociativeRing

def reachable (g : κ → A) : Subgroup Aˣ :=
  Subgroup.closure (Set.range (fun p : κ × ℝ => expUnit (p.2 • g p.1)))

def adjointSpan (g : κ → A) : Submodule ℝ A :=
  Submodule.span ℝ {x | ∃ h ∈ reachable g,∃ k,x=adjoint h (g k)}

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open ContinuousLinearMap NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
@[simp] lemma adjoint_unit (h : Aˣ) : adjoint h (1:A)=1 := by
  simp [adjoint]

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open ContinuousLinearMap NormedSpace
open scoped ContDiff
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def conjugateWord {d : ℕ} (h : Fin d → Aˣ) (X : Fin d → A) (t : Fin d → ℝ) : A :=
  ((List.finRange d).map (fun i => adjoint (h i) (NormedSpace.exp (t i • X i)))).prod

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open ContinuousLinearMap Filter Set
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def conjugateWordUnit {d : ℕ} (h : Fin d → Aˣ) (X : Fin d → A) (t : Fin d → ℝ) : Aˣ :=
  ((List.finRange d).map (fun i => h i * expUnit (t i • X i) * (h i)⁻¹)).prod

attribute [local instance 100] LieRing.ofAssociativeRing

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open Matrix
open scoped Matrix.Norms.Frobenius
variable {β κ : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]

abbrev MatrixProduct (ι : β → Type*) [∀ b,Fintype (ι b)] := ∀ b,Matrix (ι b) (ι b) ℝ

def centralMatrix (c : β → ℝ) : MatrixProduct ι := fun b => c b • 1

omit [Fintype β] in
@[simp] lemma centralMatrix_zero : centralMatrix (ι:=ι) 0=0 := by
  funext b; exact zero_smul ℝ _

def augmented (g : κ → MatrixProduct ι) : (κ ⊕ (β → ℝ)) → MatrixProduct ι :=
  Sum.elim g centralMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The ordinary product of REAL SL groups has a continuous genuine embedding
into units of the product matrix algebra. -/
def slProductToUnits : (∀ b,Matrix.SpecialLinearGroup (ι b) ℝ) →* (MatrixProduct ι)ˣ where
  toFun M :=
    { val := fun b => (M b : Matrix (ι b) (ι b) ℝ)
      inv := fun b => ((M b)⁻¹ : Matrix.SpecialLinearGroup (ι b) ℝ)
      val_inv := by funext b; exact (Matrix.SpecialLinearGroup.toGL (M b)).val_inv
      inv_val := by funext b; exact (Matrix.SpecialLinearGroup.toGL (M b)).inv_val }
  map_one' := by apply Units.ext; rfl
  map_mul' _ _ := by apply Units.ext; rfl

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter
open scoped Topology

namespace HarmonicCounterexample.FiniteControl
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def detMultilinear : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,continuous_id.matrix_det⟩

end HarmonicCounterexample.FiniteControl

end

end OAI
end


