-- Prove2me | Definitions.hex_1a.hex_df.Def_OAIQ534HG006
-- name    : OAIQ534HG006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:52:53.814167+00:00
-- url     : https://prove2.me/theorems/1adf3064-0043-58bf-a528-d8e309d61cc3
-- title:
--   Definitions bundle OAIQ534HG006 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 138 declarations of OpenAI's Lean: 75 definitions, 1 inductive type or structure, 3 instances and 59 theorems. The definitions and types are `OAI.HarmonicCounterexample.Berger.ComplexStructure`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.block`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.complexMatrix`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.coordinatePlane`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.coordinateSign`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.orthogonalConjugate`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.reindex`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.rotate`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.signedIndex`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.signedStructure`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.splitFieldMatrix`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.splitMatrix`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.torusMatrix`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.triple`, `OAI.HarmonicCounterexample.ComplexAngular.coordinatePower`, `OAI.HarmonicCounterexample.ComplexAngular.harmonicEmbedding`, `OAI.HarmonicCounterexample.ComplexAngular.harmonicField`, `OAI.HarmonicCounterexample.ComplexAngular.isotropicPower`, `OAI.HarmonicCounterexample.ComplexAngular.linearForm`, `OAI.HarmonicCounterexample.ComplexAngular.roundPairing`, `OAI.HarmonicCounterexample.ComplexAngular.spaceFischer`, `OAI.HarmonicCounterexample.ComplexAngular.spaceSwap`, `OAI.HarmonicCounterexample.Control.ExtremeMonomial`, `OAI.HarmonicCounterexample.Control.MonomialIndex`, `OAI.HarmonicCounterexample.Control.VectorRealDescent.complexLieEnvelope`, `OAI.HarmonicCounterexample.Control.angularChange`, `OAI.HarmonicCounterexample.Control.angularLie`, `OAI.HarmonicCounterexample.Control.angularRepresentation`, `OAI.HarmonicCounterexample.Control.branchExponent`, `OAI.HarmonicCounterexample.Control.branchMonomial`, `OAI.HarmonicCounterexample.Control.conjugatedBasis`, `OAI.HarmonicCounterexample.Control.diagonalDifference`, `OAI.HarmonicCounterexample.Control.endSLTupleHom`, `OAI.HarmonicCounterexample.Control.filterEntry`, `OAI.HarmonicCounterexample.Control.harmonicAngularLie`, `OAI.HarmonicCounterexample.Control.harmonicControlMatrix`, `OAI.HarmonicCounterexample.Control.harmonicSL`, `OAI.HarmonicCounterexample.Control.harmonicTupleConjugation`, `OAI.HarmonicCounterexample.Control.harmonicTupleGenerator`, `OAI.HarmonicCounterexample.Control.homogeneousBasis` and 36 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Berger`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Berger.lean), [`HarmonicGrowth_ComplexHarmonics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ComplexHarmonics.lean), [`HarmonicGrowth_LieGeneration`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/LieGeneration.lean), [`HarmonicGrowth_LieSaturation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/LieSaturation.lean), [`HarmonicGrowth_PolynomialControl`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/PolynomialControl.lean), [`HarmonicGrowth_RealForms`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/RealForms.lean).
--
--   **Imports.** It imports the bundle `OAIQ534HG005` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ534HG008`; the statement `OAI.HarmonicCounterexample.Control.harmonic_simultaneous_actual_real`; the proof of `OAI.HarmonicCounterexample.Control.harmonic_simultaneous_actual_real`.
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
import Definitions.hex_19.hex_df.Def_OAIQ534HG005

section
-- module Solutions.OAIQ534_HG.Compat
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Berger
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Berger

/-- Exactly the two standing equations for an orthogonal complex structure.
Both orientation classes are permitted. -/
structure ComplexStructure (ι : Type*) [Fintype ι] [DecidableEq ι] where
  matrix : Matrix ι ι ℝ
  square : matrix * matrix = -1
  orthogonal : matrixᵀ * matrix = 1

namespace ComplexStructure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma skew (J : ComplexStructure ι) : J.matrixᵀ = -J.matrix := by
  have h := congrArg (fun A => J.matrixᵀ * A) J.square
  rw [← mul_assoc, J.orthogonal, one_mul, mul_neg, mul_one] at h
  have hh := congrArg Neg.neg h
  simpa only [neg_neg] using hh.symm

/-- Reindexing does not change either defining equation. -/
def reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : ComplexStructure ι) (e : κ ≃ ι) : ComplexStructure κ where
  matrix := J.matrix.submatrix e e
  square := by
    rw [submatrix_mul_equiv, J.square]
    ext i j
    simp [Matrix.submatrix, Matrix.one_apply, e.injective.eq_iff]
  orthogonal := by
    rw [transpose_submatrix, submatrix_mul_equiv, J.orthogonal, submatrix_one_equiv]

/-- A genuine model in every even dimension, not a nonemptiness assumption. -/
def block (s : ℕ) : ComplexStructure (Fin s ⊕ Fin s) where
  matrix := fromBlocks 0 (-1) 1 0
  square := by
    rw [fromBlocks_multiply]
    simp only [mul_zero, mul_neg, mul_one, add_zero, zero_add]
    simpa only [neg_zero, fromBlocks_one] using
      (fromBlocks_neg (1 : Matrix (Fin s) (Fin s) ℝ)
        (0 : Matrix (Fin s) (Fin s) ℝ) (0 : Matrix (Fin s) (Fin s) ℝ)
        (1 : Matrix (Fin s) (Fin s) ℝ)).symm
  orthogonal := by
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp

end ComplexStructure
end HarmonicCounterexample.Berger

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PolynomialControl
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exp_neg_mul_self (A : Matrix ι ι ℝ) : exp (-A)*exp A = 1 := by
  rw [← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left,neg_add_cancel,exp_zero]

lemma exp_mul_neg_self (A : Matrix ι ι ℝ) : exp A*exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,add_neg_cancel,exp_zero]

lemma exp_skew_transpose (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) :
    (exp A)ᵀ = exp (-A) := by rw [← Matrix.exp_transpose,hA]

/-- An actual smooth orbit of orthogonal complex structures under any skew
infinitesimal rotation; both orientation classes remain available. -/
def rotate (J : ComplexStructure ι) (R : Matrix ι ι ℝ) (hR : Rᵀ = -R) (t : ℝ) :
    ComplexStructure ι where
  matrix := exp (t • R)*J.matrix*exp (-(t • R))
  square := by
    have hi := exp_neg_mul_self (t • R)
    calc
      (exp (t • R)*J.matrix*exp (-(t • R)))*
        (exp (t • R)*J.matrix*exp (-(t • R))) =
        exp (t • R)*(J.matrix*J.matrix)*exp (-(t • R)) := by
          simp only [mul_assoc,← mul_assoc (exp (-(t • R))) (exp (t • R)),hi,one_mul]
      _ = -1 := by rw [J.square,mul_neg,mul_one,neg_mul,exp_mul_neg_self]
  orthogonal := by
    have hs : (t • R)ᵀ = -(t • R) := by simp only [transpose_smul,hR,smul_neg]
    have hns : (-(t • R))ᵀ = -(-(t • R)) := by rw [transpose_neg,hs]
    rw [transpose_mul,transpose_mul,exp_skew_transpose _ hs,exp_skew_transpose _ hns,neg_neg]
    calc
      (exp (t • R)*(J.matrixᵀ*exp (-(t • R))))*
        (exp (t • R)*J.matrix*exp (-(t • R))) =
        exp (t • R)*(J.matrixᵀ*J.matrix)*exp (-(t • R)) := by
          simp only [mul_assoc,← mul_assoc (exp (-(t • R))) (exp (t • R)),
            exp_neg_mul_self,one_mul]
      _ = 1 := by rw [J.orthogonal,mul_one,exp_mul_neg_self]

end HarmonicCounterexample.Berger.ComplexStructure

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix

namespace HarmonicCounterexample.Control
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

def traceFree : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 where
  toFun M := M - (M.trace / (Fintype.card ι : 𝕜)) • 1
  map_add' M N := by simp only [trace_add,add_div,add_smul]; abel
  map_smul' c M := by
    simp only [trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul,RingHom.id_apply]

end HarmonicCounterexample.Control

end

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {s : ℕ}

/-- The manuscript's explicit three-plane complex structure: the disjoint
coordinate swaps turn the standard pairs into (X_i,X_j), (Y_i,X_k), (Y_j,Y_k).
It is an ACTUAL orthogonal complex structure, with no matrix equations assumed. -/
def triple (i j k : Fin s) : ComplexStructure (Fin s ⊕ Fin s) :=
  (block s).reindex ((Equiv.swap (Sum.inr i) (Sum.inl j)).trans
    (Equiv.swap (Sum.inr j) (Sum.inl k)))

def coordinateSign : Fin s ⊕ Fin s → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
def coordinatePlane : Fin s ⊕ Fin s → Fin s := Sum.elim id id

def signedIndex (i : Fin s) (ε : Bool) : Fin s ⊕ Fin s := if ε then .inl i else .inr i

/-- Pullback matrix in the independent complex coordinates x_i ± i y_i.
This is the exact substitution x=(z+zbar)/2, y=(z-zbar)/(2i), not a spectral
model replacing the real vector field. -/
def splitMatrix (J : ComplexStructure (Fin s ⊕ Fin s)) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ := fun a b =>
  (1/2:ℂ)*((J.matrix (.inl (coordinatePlane a)) (.inl (coordinatePlane b)):ℂ)
    -coordinateSign b*Complex.I*(J.matrix (.inl (coordinatePlane a)) (.inr (coordinatePlane b)):ℂ)
    +coordinateSign a*Complex.I*(J.matrix (.inr (coordinatePlane a)) (.inl (coordinatePlane b)):ℂ)
    +coordinateSign a*coordinateSign b*(J.matrix (.inr (coordinatePlane a)) (.inr (coordinatePlane b)):ℂ))

/-- Complexification of the actual real coordinate matrix. -/
def complexMatrix (J : ComplexStructure (Fin s ⊕ Fin s)) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ := J.matrix.map Complex.ofReal

lemma splitMatrix_eq (J : ComplexStructure (Fin s ⊕ Fin s)) :
    splitMatrix J = splitChange s*complexMatrix J*unsplitChange s := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  all_goals
    simp [splitMatrix,splitChange,unsplitChange,complexMatrix,coordinatePlane,coordinateSign,
      Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  all_goals ring_nf; simp only [Complex.I_sq] <;> ring

def torusMatrix (r : Fin s → ℝ) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  fromBlocks 0 (-(diagonal r)) (diagonal r) 0

lemma torusMatrix_skew (r : Fin s → ℝ) : (torusMatrix r)ᵀ = -torusMatrix r := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    by_cases hab : a = b <;> simp [torusMatrix,Matrix.transpose_apply,hab,eq_comm]

lemma torusMatrix_square (r : Fin s → ℝ) (hr : ∀ i,r i*r i = 1) :
    torusMatrix r*torusMatrix r = -1 := by
  have hd : diagonal r*diagonal r = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [hr,diagonal_one]
  simp only [torusMatrix,fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,
    neg_mul,mul_neg,hd]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply]

def signedStructure (r : Fin s → ℝ) (hr : ∀ i,r i*r i = 1) :
    ComplexStructure (Fin s ⊕ Fin s) where
  matrix := torusMatrix r
  square := torusMatrix_square r hr
  orthogonal := by rw [torusMatrix_skew,neg_mul,torusMatrix_square r hr,neg_neg]

/-- Real-linear transformation of any actual coordinate field into the source's
independent complex z/bar-z coordinates. -/
def splitFieldMatrix : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ →ₗ[ℝ]
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ where
  toFun M := splitChange s*M.map Complex.ofReal*unsplitChange s
  map_add' M N := by
    simp only [Matrix.map_add _ Complex.ofReal_add,mul_add,add_mul]
  map_smul' r M := by
    have he : (r • M).map Complex.ofReal = r • M.map Complex.ofReal := by ext i j; simp
    rw [he,mul_smul_comm,smul_mul_assoc]
    rfl

lemma splitFieldMatrix_complex (J : ComplexStructure (Fin s ⊕ Fin s)) :
    splitFieldMatrix J.matrix = splitMatrix J := (splitMatrix_eq J).symm

end HarmonicCounterexample.Berger.ComplexStructure

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

namespace HarmonicCounterexample.Control
variable {𝕜 ι : Type*} [CommRing 𝕜] [Fintype ι] [DecidableEq ι]

/-- The actual infinitesimal linear coordinate motion, specified on generators. -/
def linearField (M : Matrix ι ι 𝕜) : Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜) :=
  MvPolynomial.mkDerivation 𝕜 (fun i => ∑ j : ι,M i j • X j)

omit [DecidableEq ι] in
lemma linearField_X (M : Matrix ι ι 𝕜) (i : ι) :
    linearField M (X i) = ∑ j : ι,M i j • X j := mkDerivation_X _ _ _

omit [DecidableEq ι] in
lemma linearField_add (M N : Matrix ι ι 𝕜) : linearField (M+N) = linearField M+linearField N := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [linearField_X,add_smul,Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma linearField_smul (c : 𝕜) (M : Matrix ι ι 𝕜) : linearField (c • M) = c • linearField M := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [linearField_X,smul_smul,Finset.smul_sum]

omit [DecidableEq ι] in
/-- Exact anti-representation identity for coordinate vector fields.
The sign is important: fields act on functions by pullback. -/
lemma linearField_bracket (M N : Matrix ι ι 𝕜) :
    ⁅linearField M,linearField N⁆ = linearField (N*M-M*N) := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [Derivation.commutator_apply,linearField_X,map_sum,Derivation.map_smul,
    Matrix.sub_apply,Matrix.mul_apply,Finset.sum_sub_distrib,sub_smul,Finset.smul_sum,
    Finset.sum_smul,smul_smul]
  congr 1 <;> exact Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] in
lemma derivation_sum_apply {κ : Type*} (s : Finset κ)
    (f : κ → Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜)) (P : MvPolynomial ι 𝕜) :
    (∑ i ∈ s,f i) P = ∑ i ∈ s,f i P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi,Derivation.add_apply,ih]

lemma linearField_apply (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) :
    linearField M P = ∑ i : ι,∑ j : ι,M i j • (X j*pderiv i P) := by
  have h : linearField M = ∑ i : ι,(∑ j : ι,M i j • (X j : MvPolynomial ι 𝕜)) • pderiv i := by
    apply MvPolynomial.derivation_ext
    intro k
    simp [linearField_X,Derivation.smul_apply,Pi.single_apply,derivation_sum_apply]
  rw [h]
  simp [derivation_sum_apply,Derivation.smul_apply,Finset.sum_mul]

end HarmonicCounterexample.Control

end

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

namespace HarmonicCounterexample.Control

section
open scoped BigOperators
open Matrix MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

abbrev MonomialIndex (ι : Type*) (l : ℕ) := {d : ι →₀ ℕ // d.degree = l}

instance monomialIndexFintype (l : ℕ) : Fintype (MonomialIndex ι l) := by
  let e : MonomialIndex ι l ≃ ↥((Finset.univ : Finset ι).finsuppAntidiag l) :=
    { toFun := fun d => ⟨d.1, by
        have h : d.1.degree = ∑ i : ι,d.1 i := Finsupp.sum_fintype d.1 (fun _ a => a) (fun _ => rfl)
        exact Finset.mem_finsuppAntidiag.2 ⟨h.symm.trans d.2,Finset.subset_univ _⟩⟩
      invFun := fun d => ⟨d.1,by
        have h : d.1.degree = ∑ i : ι,d.1 i := Finsupp.sum_fintype d.1 (fun _ a => a) (fun _ => rfl)
        exact h.trans (Finset.mem_finsuppAntidiag.1 d.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Actual coefficient coordinates on homogeneous polynomials. -/
def homogeneousCoords (l : ℕ) :
    homogeneousSubmodule ι 𝕜 l ≃ₗ[𝕜] MonomialIndex ι l →₀ 𝕜 :=
  (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported ι 𝕜 l)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp (R := 𝕜) (S := 𝕜) {d : ι →₀ ℕ | d.degree = l})

def homogeneousBasis (l : ℕ) : Module.Basis (MonomialIndex ι l) 𝕜 (homogeneousSubmodule ι 𝕜 l) :=
  Finsupp.basisSingleOne.map (homogeneousCoords l).symm

lemma linearField_homogeneous {P : MvPolynomial ι 𝕜} {l : ℕ}
    (hP : P.IsHomogeneous l) (M : Matrix ι ι 𝕜) : (linearField M P).IsHomogeneous l := by
  rw [linearField_apply]
  by_cases hl : l = 0
  · have hc : P = C (P.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous ι).2 (hl ▸ hP))
    rw [hc]
    simp only [pderiv_C,mul_zero,smul_zero,Finset.sum_const_zero]
    exact isHomogeneous_zero ι 𝕜 l
  · apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.sum
    intro j _
    apply (homogeneousSubmodule ι 𝕜 l).smul_mem
    have h := (isHomogeneous_X 𝕜 j).mul (hP.pderiv (i := i))
    have he : 1+(l-1) = l := by omega
    change (X j*pderiv i P).IsHomogeneous l
    simpa only [he] using h

def homogeneousField (l : ℕ) (M : Matrix ι ι 𝕜) :
    Module.End 𝕜 (homogeneousSubmodule ι 𝕜 l) where
  toFun P := ⟨linearField M P.1,linearField_homogeneous P.2 M⟩
  map_add' _P _Q := Subtype.ext (map_add _ _ _)
  map_smul' _a _P := Subtype.ext (Derivation.map_smul _ _ _)

/-- An actual finite-dimensional representation, in the actual monomial basis. -/
def homogeneousFieldMap (l : ℕ) :
    Matrix ι ι 𝕜 →ₗ[𝕜] Module.End 𝕜 (homogeneousSubmodule ι 𝕜 l) where
  toFun := homogeneousField l
  map_add' M N := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    exact DFunLike.congr_fun (linearField_add M N) P.1
  map_smul' a M := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    exact DFunLike.congr_fun (linearField_smul a M) P.1

def homogeneousMatrix (l : ℕ) :
    Matrix ι ι 𝕜 →ₗ[𝕜] Matrix (MonomialIndex ι l) (MonomialIndex ι l) 𝕜 :=
  (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l)).toLinearMap.comp
    (homogeneousFieldMap l)

end

open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
variable {s : ℕ}

def angularRepresentation (l : ℕ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ →ₗ[ℝ]
      Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ :=
  ((homogeneousMatrix l).restrictScalars ℝ).comp splitFieldMatrix

def monomialWeight (ν : Fin s ⊕ Fin s →₀ ℕ) (i : Fin s) : ℂ :=
  (ν (.inl i):ℂ)-ν (.inr i)

end HarmonicCounterexample.Control

end

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s : ℕ}

/-- The actual squared-complex-structure Lie algebra on homogeneous
polynomials; the restriction to harmonic polynomials is taken later. -/
def angularLie (l : ℕ) : LieSubalgebra ℂ
    (Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ) :=
  LieSubalgebra.lieSpan ℂ _ (Set.range fun J : ComplexStructure (Fin s ⊕ Fin s) =>
    traceFree (angularRepresentation l J.matrix*angularRepresentation l J.matrix))

/-- The torus field is real-linear in its plane velocities. -/
def torusRepresentation (l : ℕ) : (Fin s → ℝ) →ₗ[ℝ]
    Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ where
  toFun r := angularRepresentation l (torusMatrix r)
  map_add' r q := by
    have ht : torusMatrix (r+q) = torusMatrix r+torusMatrix q := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        by_cases hab : a = b <;> simp [torusMatrix,hab,add_comm]
    rw [ht,map_add]
  map_smul' c r := by
    have ht : torusMatrix (c • r) = c • torusMatrix r := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        by_cases hab : a = b <;> simp [torusMatrix,hab]
    rw [ht,map_smul]
    rfl

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieGeneration
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- A normalized factor of a polynomial in a diagonal adjoint operator. -/
def filterEntry (d : ι → 𝕜) (p q i j : ι) (X : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
    ((d p-d q)-(d i-d j))⁻¹ • (⁅diagonal d,X⁆-(d i-d j) • X)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s l : ℕ}

def ExtremeMonomial (ν : MonomialIndex (Fin s ⊕ Fin s) l) : Prop :=
  ∀ i,ν.1 (.inl i) = 0 ∨ ν.1 (.inr i) = 0

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open Finsupp
variable {ι : Type*} [DecidableEq ι]

/-- Exponents of a genuine term in the second-order polynomial field. -/
def secondExponent (ν : ι →₀ ℕ) (a b c d : ι) : ι →₀ ℕ :=
  single c 1+single d 1+(ν-single a 1-single b 1)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open scoped BigOperators
open Matrix MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- The genuine second-order contribution, with every ordered differentiation
and replacement included. -/
def secondField (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) : MvPolynomial ι 𝕜 :=
  ∑ a : ι, ∑ c : ι, ∑ b : ι, ∑ d : ι,
    (M a c*M b d) • (X c*X d*pderiv b (pderiv a P))

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The explicit manuscript token branch, specialized to the n=16 witness. -/
def branchExponent (ε : Bool) (h r t : ℕ) : Fin 8 ⊕ Fin 8 →₀ ℕ :=
  Finsupp.single (signedIndex 0 ε) (2*(h-t)+r)+Finsupp.single (.inl 1) t+Finsupp.single (.inl 2) t

lemma branchExponent_degree (ε : Bool) (h r t : ℕ) (ht : t ≤ h) :
    (branchExponent ε h r t).degree = 2*h+r := by
  simp only [branchExponent,map_add,Finsupp.degree_single]
  omega

def branchMonomial (ε : Bool) (h r t : ℕ) (ht : t ≤ h) :
    MonomialIndex (Fin 8 ⊕ Fin 8) (2*h+r) :=
  ⟨branchExponent ε h r t,branchExponent_degree ε h r t ht⟩

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing

def pureMonomial (ε : Bool) (l : ℕ) : MonomialIndex (Fin 8 ⊕ Fin 8) l :=
  ⟨Finsupp.single (signedIndex 0 ε) l,Finsupp.degree_single _ _⟩

/-- Common vertex of the two odd branches, using the fourth coordinate plane. -/
def oddEndpoint (h : ℕ) (hh : 0 < h) : MonomialIndex (Fin 8 ⊕ Fin 8) (2*h+1) :=
  ⟨Finsupp.single (.inl 1) (h-1)+Finsupp.single (.inl 2) h+Finsupp.single (.inl 3) 2,by
    simp only [map_add,Finsupp.degree_single]
    omega⟩

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open scoped BigOperators
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma linearChange_linearField_X (M N K : Matrix ι ι 𝕜) (h : N*M=M*K) (i : ι) :
    linearChange M (linearField N (X i)) = linearField K (linearChange M (X i)) := by
  simp only [linearField_X,linearChange_X,map_sum,map_smul,Derivation.map_smul,
    Finset.smul_sum,smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul,← Finset.sum_smul]
  exact congrArg (fun a : 𝕜 => a • (X k : MvPolynomial ι 𝕜))
    (congrArg (fun A : Matrix ι ι 𝕜 => A i k) h)

omit [DecidableEq ι] in
lemma linearChange_linearField (M N K : Matrix ι ι 𝕜) (h : N*M=M*K) (P : MvPolynomial ι 𝕜) :
    linearChange M (linearField N P) = linearField K (linearChange M P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linearChange]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hp,linearChange_linearField_X M N K h]

def homogeneousChange (l : ℕ) (M : Matrix ι ι 𝕜) :
    Module.End 𝕜 (homogeneousSubmodule ι 𝕜 l) where
  toFun P := ⟨linearChange M P.1,linearChange_homogeneous P.2 M⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def homogeneousChangeMatrix (l : ℕ) (M : Matrix ι ι 𝕜) :
    Matrix (MonomialIndex ι l) (MonomialIndex ι l) 𝕜 :=
  LinearMap.toMatrixAlgEquiv (homogeneousBasis l) (homogeneousChange l M)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal coordinate conjugation, including both orientation components. -/
def orthogonalConjugate (J : ComplexStructure ι) (R : Matrix ι ι ℝ)
    (hR : Rᵀ*R = 1) : ComplexStructure ι where
  matrix := Rᵀ*J.matrix*R
  square := by
    have hRR : R*Rᵀ = 1 := mul_eq_one_comm.1 hR
    calc
      (Rᵀ*J.matrix*R)*(Rᵀ*J.matrix*R) = Rᵀ*(J.matrix*J.matrix)*R := by
        simp only [mul_assoc,← mul_assoc R Rᵀ,hRR,one_mul]
      _ = -1 := by rw [J.square,mul_neg,mul_one,neg_mul,hR]
  orthogonal := by
    have hRR : R*Rᵀ = 1 := mul_eq_one_comm.1 hR
    simp only [transpose_mul,transpose_transpose,mul_assoc,
      ← mul_assoc R Rᵀ,hRR,one_mul,← mul_assoc J.matrixᵀ J.matrix,J.orthogonal]
    exact hR

end HarmonicCounterexample.Berger.ComplexStructure

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def angularChange (l : ℕ) (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) :=
  homogeneousChangeMatrix l (splitFieldMatrix R)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {s : ℕ}

lemma splitFieldMatrix_apply (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) (a b) :
    splitFieldMatrix M a b =
       (1/2:ℂ)*((M (.inl (coordinatePlane a)) (.inl (coordinatePlane b)):ℂ)
    -coordinateSign b*Complex.I*(M (.inl (coordinatePlane a)) (.inr (coordinatePlane b)):ℂ)
    +coordinateSign a*Complex.I*(M (.inr (coordinatePlane a)) (.inl (coordinatePlane b)):ℂ)
    +coordinateSign a*coordinateSign b*(M (.inr (coordinatePlane a)) (.inr (coordinatePlane b)):ℂ)) := by
  rcases a with a | a <;> rcases b with b | b
  all_goals
    change (splitChange s*M.map Complex.ofReal*unsplitChange s) _ _ = _
    simp [splitChange,unsplitChange,coordinatePlane,coordinateSign,
      Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  all_goals ring_nf; simp only [Complex.I_sq] <;> ring

lemma splitFieldMatrix_skew (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (hM : Mᵀ = -M) (a b : Fin s ⊕ Fin s) :
    splitFieldMatrix M b (Sum.swap a) = -splitFieldMatrix M a (Sum.swap b) := by
  have h (i j : Fin s ⊕ Fin s) : (M j i:ℂ) = -(M i j:ℂ) := by
    exact_mod_cast congrArg (fun N : Matrix _ _ ℝ => N i j) hM
  rw [splitFieldMatrix_apply,splitFieldMatrix_apply]
  rcases a with a | a <;> rcases b with b | b
  all_goals
    simp only [Sum.swap_inl,Sum.swap_inr,coordinatePlane,coordinateSign,Sum.elim_inl,Sum.elim_inr,id_eq]
    rw [h (.inl a) (.inl b),h (.inr a) (.inl b),h (.inl a) (.inr b),h (.inr a) (.inr b)]
    ring

end HarmonicCounterexample.Berger.ComplexStructure

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ComplexHarmonics
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStar _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStarModule _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {σ : Type*} [Fintype σ]

def linearForm (a : σ → ℂ) : MvPolynomial σ ℂ := ∑ i : σ,a i • X i

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp Module
open scoped BigOperators
variable {σ : Type*} [Fintype σ]

lemma linearForm_homogeneous (a : σ → ℂ) : (linearForm a).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  simpa only [smul_eq_C_mul] using (isHomogeneous_X ℂ i).C_mul (a i)

lemma pderiv_linearForm (a : σ → ℂ) (i : σ) : pderiv i (linearForm a) = C (a i) := by
  classical
  simp [linearForm,pderiv_X,smul_eq_C_mul,Pi.single_apply]

variable {ι : Type*} [Fintype ι]

lemma mixedLaplacian_linearForm_pow (a : (ι ⊕ ι) → ℂ) (l : ℕ) :
    mixedLaplacian (linearForm a ^ (l+2)) =
      C (((l+2:ℕ):ℂ)*((l+1:ℕ):ℂ)*MvPolynomial.eval a (quadric ι)) * linearForm a ^ l := by
  classical
  rw [mixedLaplacian_apply]
  have he (i : ι) : pderiv (Sum.inl i) (pderiv (Sum.inr i) (linearForm a^(l+2))) =
      C (((l+2:ℕ):ℂ)*((l+1:ℕ):ℂ)) *
        (C (a (Sum.inl i)*a (Sum.inr i))*linearForm a^l) := by
    simp only [pderiv_pow,pderiv_linearForm,show l+2-1=l+1 by omega,
      show l+1-1=l by omega,pderiv_mul,pderiv_C,mul_zero,add_zero,
      map_natCast,Derivation.map_natCast,zero_mul,zero_add,map_mul]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,← Finset.sum_mul,← map_sum]
  simp only [quadric,map_sum,map_mul,eval_X]
  ring

lemma isotropicPower_harmonic (a : (ι ⊕ ι) → ℂ)
    (ha : MvPolynomial.eval a (quadric ι) = 0) (l : ℕ) :
    mixedLaplacian (linearForm a ^ l) = 0 := by
  rcases l with _ | l
  · simp [mixedLaplacian_apply]
  rcases l with _ | l
  · simp [mixedLaplacian_apply,pderiv_linearForm]
  · rw [show l+1+1=l+2 by omega,mixedLaplacian_linearForm_pow,ha,mul_zero,map_zero,zero_mul]

def spaceFischer (l : ℕ) : harmonicSpace ι l →ₗ[ℂ] Module.Dual ℂ (harmonicSpace ι l) :=
  (harmonicSpace ι l).subtype.dualMap.comp (fischer.comp (harmonicSpace ι l).subtype)

def isotropicPower (l : ℕ) (a : {a : (ι ⊕ ι) → ℂ | MvPolynomial.eval a (quadric ι) = 0}) :
    harmonicSpace ι l :=
  ⟨linearForm a.1 ^ l,by
    change (linearForm a.1 ^ l).IsHomogeneous l
    simpa only [one_mul] using (linearForm_homogeneous a.1).pow l,
    isotropicPower_harmonic a.1 a.2 l⟩

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]

/-- Genuine rank-one endomorphisms for a bilinear form. -/
def outer (B : W →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (u v : W) : Module.End 𝕜 W :=
  (B v).smulRight u

lemma outer_apply (B : W →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (u v x : W) : outer B u v x = B v x • u := rfl

def wedgeLeft (B : W →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (u : W) : W →ₗ[𝕜] Module.End 𝕜 W where
  toFun v := outer B u v-outer B v u
  map_add' v w := by ext x; simp [outer_apply,add_smul,smul_add]; abel
  map_smul' c v := by
    ext x
    simp only [outer_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_sub,RingHom.id_apply]
    module

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

def spaceSwap (l : ℕ) : harmonicSpace ι l ≃ₗ[ℂ] harmonicSpace ι l where
  toFun P := ⟨swapPolynomial P,swapPolynomial_mem_harmonicSpace P.property⟩
  invFun P := ⟨swapPolynomial P,swapPolynomial_mem_harmonicSpace P.property⟩
  left_inv P := Subtype.ext (swapPolynomial_involutive (P : SplitPolynomial ι))
  right_inv P := Subtype.ext (swapPolynomial_involutive (P : SplitPolynomial ι))
  map_add' P Q := Subtype.ext (map_add swapPolynomial (P : SplitPolynomial ι) (Q : SplitPolynomial ι))
  map_smul' c P := Subtype.ext (map_smul swapPolynomial c (P : SplitPolynomial ι))

/-- The invariant complex bilinear Fischer form in split coordinates, swapping
z and bar-z in the second argument. This is the correct null-vector pairing,
not the positive coefficient pairing without this swap. -/
def roundPairing (l : ℕ) : harmonicSpace ι l →ₗ[ℂ] Module.Dual ℂ (harmonicSpace ι l) :=
  (spaceFischer l).comp (spaceSwap l).toLinearMap


end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

lemma linearForm_power_homogeneous (a : ι → ℂ) (l : ℕ) : (linearForm a^l).IsHomogeneous l := by
  simpa only [one_mul] using (linearForm_homogeneous a).pow l

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.ComplexAngular
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s : ℕ}

/-- Actual polynomial evaluation rank-one operator. -/
def homogeneousPowerRankOne (l : ℕ) (a : (Fin s ⊕ Fin s) → ℂ) :
    Module.End ℂ (homogeneousSubmodule (Fin s ⊕ Fin s) ℂ l) where
  toFun P := ⟨MvPolynomial.eval (a ∘ Sum.swap) P.1 • linearForm a^l,
    (homogeneousSubmodule _ ℂ l).smul_mem _ (linearForm_power_homogeneous a l)⟩
  map_add' P Q := by apply Subtype.ext; simp only [Submodule.coe_add,map_add,add_smul]
  map_smul' c P := by
    apply Subtype.ext
    change MvPolynomial.eval (a ∘ Sum.swap) (c • P.1) • linearForm a^l =
      c • (MvPolynomial.eval (a ∘ Sum.swap) P.1 • linearForm a^l)
    have he : MvPolynomial.eval (a ∘ Sum.swap) (c • P.1) =
        c*MvPolynomial.eval (a ∘ Sum.swap) P.1 := by simp only [smul_eq_C_mul,map_mul,eval_C]
    rw [he,mul_smul]

def powerRankOneMatrix (l : ℕ) (a : (Fin s ⊕ Fin s) → ℂ) :=
  LinearMap.toMatrixAlgEquiv (homogeneousBasis l) (homogeneousPowerRankOne l a)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open scoped BigOperators
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma pderiv_linearField (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) (i : ι) :
    pderiv i (linearField M P) = linearField M (pderiv i P) + ∑ j : ι,M j i • pderiv j P := by
  have h : ⁅pderiv (R := 𝕜) i,linearField M⁆ = ∑ j : ι,M j i • pderiv j := by
    apply MvPolynomial.derivation_ext
    intro a
    by_cases hai : a = i <;>
      simp [derivation_sum_apply,Derivation.commutator_apply,linearField_X,pderiv_X,Pi.single_apply,hai,
      Derivation.smul_apply,Derivation.map_smul]
  have he := congrArg (fun D : Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜) => D P) h
  simp only [Derivation.commutator_apply,derivation_sum_apply,Derivation.smul_apply] at he
  exact sub_eq_iff_eq_add'.1 he

lemma pderiv_twice_linearField (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) (i j : ι) :
    pderiv i (pderiv j (linearField M P)) =
      linearField M (pderiv i (pderiv j P)) +
        (∑ k : ι,M k i • pderiv k (pderiv j P)) +
        (∑ k : ι,M k j • pderiv i (pderiv k P)) := by
  rw [pderiv_linearField,map_add,pderiv_linearField]
  simp only [map_sum,Derivation.map_smul]

/-- Skew coefficients cancel against a genuinely symmetric Hessian. -/
lemma skew_hessian_sum (M : Matrix ι ι 𝕜) (hM : ∀ i j,M i j = -M j i)
    (P : MvPolynomial ι 𝕜) [NoZeroSMulDivisors 𝕜 (MvPolynomial ι 𝕜)]
    [CharZero 𝕜] : ∑ i : ι,∑ j : ι,M i j • pderiv i (pderiv j P) = 0 := by
  let S := ∑ i : ι,∑ j : ι,M i j • pderiv i (pderiv j P)
  have h : S = -S := by
    calc
      S = ∑ i : ι,∑ j : ι,M j i • pderiv j (pderiv i P) := Finset.sum_comm
      _ = ∑ i : ι,∑ j : ι,-(M i j • pderiv i (pderiv j P)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        calc
          M j i • pderiv j (pderiv i P) = (-M i j) • pderiv i (pderiv j P) := by
            rw [hM j i,pderiv_commutes P j i]
          _ = _ := neg_smul _ _
      _ = -S := by simp only [Finset.sum_neg_distrib,S]
  have he : (2:𝕜) • S = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 he).resolve_left (by norm_num)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Matrix HarmonicCounterexample.Control
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Preservation of the split Euclidean Laplacian by exactly the split-orthogonal
infinitesimal fields, derived from their polynomial action. -/
lemma mixedLaplacian_linearField (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hM : ∀ i j,M j (Sum.swap i) = -M i (Sum.swap j))
    (P : SplitPolynomial ι) :
    mixedLaplacian (linearField M P) = linearField M (mixedLaplacian P) := by
  rw [mixedLaplacian_apply,mixedLaplacian_apply,map_sum]
  simp only [pderiv_twice_linearField,Finset.sum_add_distrib]
  have hc : (∑ i : ι,∑ k : ι ⊕ ι,M k (.inl i) • pderiv k (pderiv (.inr i) P)) +
      (∑ i : ι,∑ k : ι ⊕ ι,M k (.inr i) • pderiv (.inl i) (pderiv k P)) = 0 := by
    have hs := skew_hessian_sum (fun i j : ι ⊕ ι => M j (Sum.swap i)) hM P
    rw [Fintype.sum_sum_type] at hs
    simp only [Sum.swap_inl,Sum.swap_inr] at hs
    have he : (∑ i : ι,∑ k : ι ⊕ ι,M k (.inl i) • pderiv k (pderiv (.inr i) P)) =
        ∑ i : ι,∑ k : ι ⊕ ι,M k (.inl i) • pderiv (.inr i) (pderiv k P) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun Q : SplitPolynomial ι => M k (.inl i) • Q)
        (pderiv_commutes P k (.inr i))
    rw [he,add_comm]
    exact hs
  rw [add_assoc,hc,add_zero]

lemma linearField_harmonic {l : ℕ} (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hM : ∀ i j,M j (Sum.swap i) = -M i (Sum.swap j))
    {P : SplitPolynomial ι} (hP : P ∈ harmonicSpace ι l) :
    linearField M P ∈ harmonicSpace ι l := by
  refine ⟨linearField_homogeneous hP.1 M,?_⟩
  change mixedLaplacian (linearField M P) = 0
  rw [mixedLaplacian_linearField M hM,hP.2,map_zero]

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 V W : Type*} [Field 𝕜] [CharZero 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- A matrix acts on the genuine subspace with trace-free restriction in L.
The witness is an operator, not the desired controllability conclusion. -/
def liftedTraceLie (i : W →ₗ[𝕜] V) (L : LieSubalgebra 𝕜 (Module.End 𝕜 W)) :
    LieSubalgebra 𝕜 (Module.End 𝕜 V) where
  carrier := {A | ∃ B : Module.End 𝕜 W,A.comp i = i.comp B ∧ traceFreeEnd B ∈ L}
  zero_mem' := ⟨0,by ext x; simp,by simpa only [map_zero] using L.zero_mem⟩
  add_mem' := by
    rintro A C ⟨B,hB,hBL⟩ ⟨D,hD,hDL⟩
    refine ⟨B+D,?_,?_⟩
    · rw [LinearMap.add_comp,LinearMap.comp_add,hB,hD]
    · simpa only [map_add] using L.add_mem hBL hDL
  smul_mem' := by
    rintro c A ⟨B,hB,hBL⟩
    refine ⟨c • B,?_,?_⟩
    · rw [LinearMap.smul_comp,LinearMap.comp_smul,hB]
    · simpa only [map_smul] using L.smul_mem c hBL
  lie_mem' := by
    rintro A C ⟨B,hB,hBL⟩ ⟨D,hD,hDL⟩
    refine ⟨⁅B,D⁆,?_,?_⟩
    · change (A*C-C*A).comp i = i.comp (B*D-D*B)
      simp only [LinearMap.sub_comp,LinearMap.comp_sub,Module.End.mul_eq_comp,
        LinearMap.comp_assoc,hB,hD]
      rw [← LinearMap.comp_assoc,hB,← LinearMap.comp_assoc,hD]
      simp only [LinearMap.comp_assoc]
    · rw [traceFreeEnd_lie]
      exact L.lie_mem hBL hDL

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial HarmonicCounterexample.Control
open HarmonicCounterexample.Berger HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators

lemma X_pow_ne_zero_complex {σ : Type*} (i : σ) (l : ℕ) :
    (X i : MvPolynomial σ ℂ)^l ≠ 0 := pow_ne_zero l (X_ne_zero i)

instance harmonicSpace_nontrivial (l : ℕ) : Nontrivial (harmonicSpace (Fin 8) l) := by
  let a : (Fin 8 ⊕ Fin 8) → ℂ := Pi.single (.inl 0) 1
  have ha : MvPolynomial.eval a (quadric (Fin 8)) = 0 := by
    simp [quadric,a,Pi.single_apply]
  have he : linearForm a = X (Sum.inl (0 : Fin 8)) := by
    simp [linearForm,a]
  refine ⟨⟨isotropicPower l ⟨a,ha⟩,0,?_⟩⟩
  intro h
  have hz := congrArg (fun P : harmonicSpace (Fin 8) l => (P : SplitPolynomial (Fin 8))) h
  change linearForm a^l=0 at hz
  rw [he] at hz
  exact X_pow_ne_zero_complex (σ := Fin 8 ⊕ Fin 8) (.inl 0) l hz

def harmonicEmbedding (l : ℕ) : harmonicSpace (Fin 8) l →ₗ[ℂ]
    homogeneousSubmodule (Fin 8 ⊕ Fin 8) ℂ l := Submodule.inclusion inf_le_left

/-- The genuine harmonic restriction of an orthogonal angular field. -/
def harmonicField (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    Module.End ℂ (harmonicSpace (Fin 8) l) where
  toFun P := ⟨linearField (splitFieldMatrix J.matrix) P.1,
    linearField_harmonic _ (splitFieldMatrix_skew _ J.skew) P.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (Derivation.map_smul _ _ _)

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Exactly the trace-free squared angular-field Lie algebra on genuine harmonic
polynomials. No irreducibility or controllability assumption is used. -/
def harmonicAngularLie (l : ℕ) : LieSubalgebra ℂ
    (Module.End ℂ (harmonicSpace (Fin 8) l)) :=
  LieSubalgebra.lieSpan ℂ _ (Set.range fun J : ComplexStructure (Fin 8 ⊕ Fin 8) =>
    traceFreeEnd (harmonicField l J*harmonicField l J))

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieSaturation
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStar _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStarModule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def skewUnit (i j : ι) : Matrix ι ι ℂ := single i j 1-single j i 1

def symmetricUnit (i j : ι) : Matrix ι ι ℂ := single i j 1+single j i 1

def diagonalDifference (i j : ι) : Matrix ι ι ℂ := single i i 1-single j j 1

def nullRank (i j : ι) : Matrix ι ι ℂ := diagonalDifference i j+Complex.I • symmetricUnit i j

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Module
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma quadric_eval_single_inl (i : ι) :
    MvPolynomial.eval (Pi.single (.inl i) (1:ℂ)) (quadric ι) = 0 := by
  simp [quadric,Pi.single_apply]

def coordinatePower (l : ℕ) (i : ι) : harmonicSpace ι l :=
  isotropicPower l ⟨Pi.single (.inl i) 1,quadric_eval_single_inl i⟩

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*}

def conjugatedBasis (b : Basis ι ℂ V) (e : V ≃ₗ⋆[ℂ] V) : Basis ι ℂ V :=
  Basis.ofRepr ((e.symm.trans b.repr).trans (Finsupp.mapRange.linearEquiv (starLinearEquiv ℂ)))

lemma conjugatedBasis_repr (b : Basis ι ℂ V) (e : V ≃ₗ⋆[ℂ] V) (v : V) (i : ι) :
    (conjugatedBasis b e).repr v i = star (b.repr (e.symm v) i) := rfl

lemma conjugatedBasis_apply (b : Basis ι ℂ V) (e : V ≃ₗ⋆[ℂ] V) (i : ι) :
    conjugatedBasis b e i = e (b i) := by
  classical
  apply (conjugatedBasis b e).repr.injective
  ext j
  rw [Basis.repr_self,conjugatedBasis_repr,e.symm_apply_apply,Basis.repr_self]
  simp [Finsupp.single_apply]

lemma trace_conj_semilinear [FiniteDimensional ℂ V] (e : V ≃ₗ⋆[ℂ] V) (X : Module.End ℂ V) :
    LinearMap.trace ℂ V (e.conj X) = star (LinearMap.trace ℂ V X) := by
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ (conjugatedBasis b e),
    LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjugatedBasis_repr,conjugatedBasis_apply,LinearEquiv.conj_apply_apply,
    e.symm_apply_apply,e.symm_apply_apply]

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]
attribute [local instance 100] LieRing.ofAssociativeRing

def realEndConjugation (e : V ≃ₗ⋆[ℂ] V) : Module.End ℂ V →ₗ[ℝ] Module.End ℂ V where
  toFun := e.conj
  map_add' := e.conj.map_add
  map_smul' r X := by
    change e.conj (r • X) = r • e.conj X
    rw [← IsScalarTower.algebraMap_smul ℂ r X, map_smulₛₗ]
    simpa using IsScalarTower.algebraMap_smul ℂ r (e.conj X)

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial HarmonicCounterexample.Control
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma realConjugatePolynomial_pderiv (P : SplitPolynomial ι) (i : ι ⊕ ι) :
    realConjugatePolynomial (pderiv i P) =
      pderiv (Sum.swap i) (realConjugatePolynomial P) := by
  change conjugate (swapPolynomial (pderiv i P)) = _
  rw [swapPolynomial_pderiv,conjugate_pderiv]
  rfl

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix

lemma splitFieldMatrix_conjugate {s : ℕ}
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) (a b) :
    star (splitFieldMatrix M a b) = splitFieldMatrix M (Sum.swap a) (Sum.swap b) := by
  rw [splitFieldMatrix_apply,splitFieldMatrix_apply]
  rcases a with a | a <;> rcases b with b | b
  all_goals
    simp only [Sum.swap_inl,Sum.swap_inr,coordinatePlane,coordinateSign,Sum.elim_inl,Sum.elim_inr,id_eq]
    simp
    <;> ring

end HarmonicCounterexample.Berger.ComplexStructure

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial HarmonicCounterexample.Control HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure

lemma realConjugatePolynomial_linearField {s : ℕ}
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) (P : SplitPolynomial (Fin s)) :
    realConjugatePolynomial (linearField (splitFieldMatrix M) P) =
      linearField (splitFieldMatrix M) (realConjugatePolynomial P) := by
  simp only [linearField_apply,map_sum,map_smulₛₗ,starRingEnd_apply,
    realConjugatePolynomial_mul,realConjugatePolynomial_X,
    realConjugatePolynomial_pderiv,splitFieldMatrix_conjugate]
  apply Fintype.sum_equiv (Equiv.sumComm (Fin s) (Fin s))
  intro i
  apply Fintype.sum_equiv (Equiv.sumComm (Fin s) (Fin s))
  intro j
  rfl

lemma spaceRealConjugation_harmonicField (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8))
    (P : harmonicSpace (Fin 8) l) :
    spaceRealConjugation l (harmonicField l J P) =
      harmonicField l J (spaceRealConjugation l P) := by
  apply Subtype.ext
  exact realConjugatePolynomial_linearField J.matrix P.1

lemma spaceRealConjugation_conj_harmonicField (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    (spaceRealConjugation l).conj (harmonicField l J) = harmonicField l J := by
  ext P : 1
  rw [LinearEquiv.conj_apply_apply,spaceRealConjugation_harmonicField,
    LinearEquiv.apply_symm_apply]

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Module MvPolynomial HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

lemma traceFreeEnd_conj {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : V ≃ₗ⋆[ℂ] V) (X : Module.End ℂ V) :
    e.conj (traceFreeEnd X) = traceFreeEnd (e.conj X) := by
  have h1 : e.conj (1 : Module.End ℂ V) = 1 := e.conjRingEquiv.map_one
  simp only [traceFreeEnd,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_smulₛₗ,
    starRingEnd_apply,star_div₀,star_natCast,h1,trace_conj_semilinear]

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
variable {𝕜 ι : Type*} {L : ι → Type*}

instance piLieAlgebra [CommRing 𝕜] [∀ i, LieRing (L i)] [∀ i, LieAlgebra 𝕜 (L i)] :
    LieAlgebra 𝕜 (∀ i,L i) where
  lie_smul := by intros; funext i; exact lie_smul _ _ _

variable [Field 𝕜] [∀ i,LieRing (L i)] [∀ i,LieAlgebra 𝕜 (L i)]

/-- Coordinate projections of the genuine direct-product Lie algebra. -/
def liePiEval (i : ι) : (∀ j,L j) →ₗ⁅𝕜⁆ L i where
  toLinearMap := LinearMap.proj i
  map_lie' := rfl

def zeroCoordinatesIdeal (S : LieSubalgebra 𝕜 (∀ j,L j))
    (hS : ∀ i (x : L i), ∃ v ∈ S,v i=x) (i : ι) (t : Finset ι) : LieIdeal 𝕜 (L i) where
  carrier := {x | ∃ v ∈ S,v i=x ∧ ∀ j ∈ t,v j=0}
  zero_mem' := ⟨0,S.zero_mem,rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨v,hv,hvi,hvt⟩ ⟨w,hw,hwi,hwt⟩
    exact ⟨v+w,S.add_mem hv hw,by simp [hvi,hwi],fun j hj => by simp [hvt j hj,hwt j hj]⟩
  smul_mem' := by
    rintro a x ⟨v,hv,hvi,hvt⟩
    exact ⟨a • v,S.smul_mem a hv,by simp [hvi],fun j hj => by simp [hvt j hj]⟩
  lie_mem := by
    rintro x y ⟨v,hv,hvi,hvt⟩
    obtain ⟨w,hw,hwi⟩ := hS i x
    exact ⟨⁅w,v⁆,S.lie_mem hw hv,by simp [hvi,hwi],fun j hj => by simp [hvt j hj]⟩

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
variable {𝕜 A B : Type*} [Field 𝕜] [LieRing A] [LieAlgebra 𝕜 A]
  [LieRing B] [LieAlgebra 𝕜 B]

/-- The vertical kernel of a surjective Lie subdirect product. -/
def verticalIdeal (S : LieSubalgebra 𝕜 (A × B))
    (hB : ∀ b : B, ∃ a : A, (a,b) ∈ S) : LieIdeal 𝕜 B where
  carrier := {b | (0,b) ∈ S}
  zero_mem' := S.zero_mem
  add_mem' := fun hx hy => by simpa using S.add_mem hx hy
  smul_mem' := fun t x hx => by simpa using S.smul_mem t hx
  lie_mem := by
    intro b c hc
    obtain ⟨a,ha⟩ := hB b
    simpa using S.lie_mem ha hc

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
open Module LieAlgebra HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual complex harmonic degree l+2, coordinatized only after its
Laplacian kernel and dimension have been proved. -/
abbrev harmonicSL (l : ℕ) :=
  SpecialLinear.sl (Fin (finrank ℂ (harmonicSpace (Fin 8) (l+2)))) ℂ

def harmonicControlMatrix (l : ℕ) (c : ℂ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    harmonicSL l :=
  endSLMatrixHom (Module.finBasis ℂ (harmonicSpace (Fin 8) (l+2)))
    (c • traceFreeEnd (harmonicField (l+2) J*harmonicField (l+2) J))

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} {V : ι → Type*} [∀ i,AddCommGroup (V i)]
  [∀ i,Module ℂ (V i)] [∀ i,FiniteDimensional ℂ (V i)] [∀ i,Nontrivial (V i)]

/-- Coordinate-free trace-zero tuples of actual endomorphisms. -/
def traceFreeTuple : LieSubalgebra ℂ (∀ i,Module.End ℂ (V i)) where
  carrier := {X | ∀ i,LinearMap.trace ℂ (V i) (X i)=0}
  zero_mem' := by intro i; exact map_zero _
  add_mem' := by intro X Y hX hY i; exact (map_add _ _ _).trans (by rw [hX i,hY i,zero_add])
  smul_mem' := by
    intro c X hX i
    change LinearMap.trace ℂ (V i) (c • X i)=0
    rw [map_smul,hX i,smul_zero]
  lie_mem' := by intro X Y _ _ i; exact LinearMap.trace_lie (X i) (Y i)

def endSLTupleHom : (∀ i,Module.End ℂ (V i)) →ₗ⁅ℂ⁆
    (∀ i,LieAlgebra.SpecialLinear.sl (Fin (finrank ℂ (V i))) ℂ) where
  toLinearMap := LinearMap.pi (fun i =>
    (endSLMatrixHom (Module.finBasis ℂ (V i))).toLinearMap.comp (LinearMap.proj i))
  map_lie' := by intro X Y; funext i; exact (endSLMatrixHom (Module.finBasis ℂ (V i))).map_lie _ _

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control.VectorRealDescent
variable {A : Type*} [LieRing A] [LieAlgebra ℂ A] [LieAlgebra ℝ A] [IsScalarTower ℝ ℂ A]

lemma complex_smul_real_parts (c : ℂ) (x : A) :
    c • x = c.re • x + Complex.I • (c.im • x) := by
  rw [← IsScalarTower.algebraMap_smul ℂ c.re x,← IsScalarTower.algebraMap_smul ℂ c.im x]
  rw [smul_smul,← add_smul]
  congr 1
  change c=(c.re:ℂ)+Complex.I*(c.im:ℂ)
  simpa only [mul_comm] using (Complex.re_add_im c).symm

/-- The complex scalar envelope of an actual real Lie algebra, with explicit
real and imaginary witnesses. -/
def complexLieEnvelope (L : LieSubalgebra ℝ A) : LieSubalgebra ℂ A where
  carrier := {x | ∃ a ∈ L,∃ b ∈ L,x=a+Complex.I • b}
  zero_mem' := ⟨0,L.zero_mem,0,L.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,L.add_mem ha hc,b+d,L.add_mem hb hd,by simp only [smul_add]; abel⟩
  smul_mem' := by
    rintro z x ⟨a,ha,b,hb,rfl⟩
    refine ⟨z.re • a-z.im • b,L.sub_mem (L.smul_mem _ ha) (L.smul_mem _ hb),
      z.im • a+z.re • b,L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb),?_⟩
    rw [complex_smul_real_parts z]
    simp only [smul_add]
    rw [show (z.re:ℝ) • (Complex.I • b) = Complex.I • (z.re • b) by module,
      show Complex.I • ((z.im:ℝ) • (Complex.I • b)) = -(z.im • b) by
        rw [smul_comm (z.im:ℝ) Complex.I,smul_smul,Complex.I_mul_I,neg_one_smul]]
    abel
  lie_mem' := by
    rintro x y ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨⁅a,c⁆-⁅b,d⁆,L.sub_mem (L.lie_mem ha hc) (L.lie_mem hb hd),
      ⁅a,d⁆+⁅b,c⁆,L.add_mem (L.lie_mem ha hd) (L.lie_mem hb hc),?_⟩
    simp only [add_lie,lie_add,smul_lie,lie_smul,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
    abel

end HarmonicCounterexample.Control.VectorRealDescent

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
open Module HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Shared weighted angular generators as ACTUAL endomorphisms, not just
coordinate matrices. Positive source weights are allowed in particular. -/
def harmonicTupleGenerator (L : ℕ) (c : Fin L → ℂ)
    (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    ∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2)) :=
  fun l => c l • traceFreeEnd (harmonicField (l.val+2) J*harmonicField (l.val+2) J)

def harmonicTupleConjugation (L : ℕ) :
    (∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2))) →ₗ[ℝ]
      (∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2))) :=
  LinearMap.pi (fun l => (realEndConjugation (spaceRealConjugation (l.val+2))).comp
    (LinearMap.proj l))

lemma harmonic_weighted_generator_real (l : ℕ) (c : ℝ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    (spaceRealConjugation l).conj ((c:ℂ) • traceFreeEnd (harmonicField l J*harmonicField l J)) =
      (c:ℂ) • traceFreeEnd (harmonicField l J*harmonicField l J) := by
  rw [map_smulₛₗ,show starRingEnd ℂ (c:ℂ) = (c:ℂ) by simp,traceFreeEnd_conj]
  have he : (spaceRealConjugation l).conj (harmonicField l J*harmonicField l J) =
      (spaceRealConjugation l).conj (harmonicField l J)*
      (spaceRealConjugation l).conj (harmonicField l J) :=
    (spaceRealConjugation l).conjRingEquiv.map_mul _ _
  rw [he,spaceRealConjugation_conj_harmonicField]

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_RealForms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.RealForm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

variable {ι : Type*} [Fintype ι]

def complexCoordinates (b : Basis ι ℝ (selfAdjoint V)) : V →ₗ[ℂ] (ι → ℂ) where
  toFun x i := (b.repr (realPart x) i:ℂ)+Complex.I*(b.repr (imaginaryPart x) i:ℂ)
  map_add' x y := by ext i; simp <;> ring
  map_smul' c x := by
    ext i
    simp only [realPart_smul,imaginaryPart_smul,map_sub,map_add,map_smul,
      Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Pi.smul_apply,
      RingHom.id_apply]
    apply Complex.ext <;> simp

omit [Fintype ι] in
lemma complexCoordinates_injective (b : Basis ι ℝ (selfAdjoint V)) :
    Function.Injective (complexCoordinates b) := by
  intro x y h
  apply ComplexStarModule.ext
  · apply b.repr.injective
    ext i
    have hi := congrArg (fun f : ι → ℂ => (f i).re) h
    simpa [complexCoordinates] using hi
  · apply b.repr.injective
    ext i
    have hi := congrArg (fun f : ι → ℂ => (f i).im) h
    simpa [complexCoordinates] using hi

lemma complexCoordinates_surjective (b : Basis ι ℝ (selfAdjoint V)) :
    Function.Surjective (complexCoordinates b) := by
  intro z
  let u : selfAdjoint V := b.equivFun.symm (fun i => (z i).re)
  let v : selfAdjoint V := b.equivFun.symm (fun i => (z i).im)
  refine ⟨(u:V)+Complex.I • (v:V),?_⟩
  ext i
  have hu : b.repr u i=(z i).re := congrFun (b.equivFun.apply_symm_apply _) i
  have hv : b.repr v i=(z i).im := congrFun (b.equivFun.apply_symm_apply _) i
  change (b.repr (realPart ((u:V)+Complex.I • (v:V))) i:ℂ)+
    Complex.I*(b.repr (imaginaryPart ((u:V)+Complex.I • (v:V))) i:ℂ)=z i
  simp only [map_add,selfAdjoint.realPart_coe,realPart_I_smul,
    selfAdjoint.imaginaryPart_coe,neg_zero,add_zero,imaginaryPart_I_smul,zero_add,hu,hv]
  rw [mul_comm]
  exact Complex.re_add_im _

def complexCoordinateEquiv (b : Basis ι ℝ (selfAdjoint V)) : V ≃ₗ[ℂ] (ι → ℂ) :=
  LinearEquiv.ofBijective (complexCoordinates b)
    ⟨complexCoordinates_injective b,complexCoordinates_surjective b⟩

/-- A given real basis of the conjugation-fixed space is also a complex basis
of the original complex space. -/
def complexBasis (b : Basis ι ℝ (selfAdjoint V)) : Basis ι ℂ V :=
  (Pi.basisFun ℂ ι).map (complexCoordinateEquiv b).symm

lemma complexBasis_apply (b : Basis ι ℝ (selfAdjoint V)) (i : ι) :
    complexBasis b i=(b i:V) := by
  apply (complexCoordinateEquiv b).injective
  simp only [complexBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
  ext j
  classical
  by_cases h : i=j <;>
    simp [complexCoordinateEquiv,complexCoordinates,Basis.repr_self,
      h,eq_comm]

end HarmonicCounterexample.RealForm

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.RealForm
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

/-- Extension of a real endomorphism on the actual fixed real form. -/
def complexify (T : Module.End ℝ (selfAdjoint V)) : Module.End ℂ V where
  toFun x := (T (realPart x):V)+Complex.I • (T (imaginaryPart x):V)
  map_add' x y := by simp only [map_add,AddSubgroup.coe_add,smul_add]; abel
  map_smul' c x := by
    apply ComplexStarModule.ext <;>
      simp [realPart_smul,imaginaryPart_smul,sub_eq_add_neg,add_comm]


@[simp] lemma complexify_apply_fixed (T : Module.End ℝ (selfAdjoint V)) (x : selfAdjoint V) :
    complexify T (x:V)=(T x:V) := by simp [complexify]

@[simp] lemma complexify_realPart (T : Module.End ℝ (selfAdjoint V)) (x : V) :
    realPart (complexify T x)=T (realPart x) := by simp [complexify]

@[simp] lemma complexify_imaginaryPart (T : Module.End ℝ (selfAdjoint V)) (x : V) :
    imaginaryPart (complexify T x)=T (imaginaryPart x) := by simp [complexify]

lemma complexify_injective : Function.Injective (complexify (V:=V)) := by
  intro S T h
  ext x
  have hh := congrArg (fun X : Module.End ℂ V => X (x:V)) h
  simpa using hh

lemma complexify_mul (S T : Module.End ℝ (selfAdjoint V)) :
    complexify (S*T)=complexify S*complexify T := by
  ext x
  apply ComplexStarModule.ext <;> simp

/-- Complexification respects the REAL vector-space operations. -/
def complexifyLinear : Module.End ℝ (selfAdjoint V) →ₗ[ℝ] Module.End ℂ V where
  toFun := complexify
  map_add' S T := by ext x; simp [complexify]; abel
  map_smul' c T := by
    ext x
    simp only [complexify,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      selfAdjoint.val_smul,smul_add,RingHom.id_apply]
    rw [smul_comm Complex.I c]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma complexBasis_repr (b : Basis ι ℝ (selfAdjoint V)) (x : V) (i : ι) :
    (complexBasis b).repr x i=complexCoordinates b x i := by
  rfl

lemma complexify_matrix (b : Basis ι ℝ (selfAdjoint V)) (T : Module.End ℝ (selfAdjoint V)) :
    LinearMap.toMatrix (complexBasis b) (complexBasis b) (complexify T)=
      (LinearMap.toMatrix b b T).map Complex.ofReal := by
  ext i j
  simp [LinearMap.toMatrix_apply,complexBasis_apply,complexBasis_repr,complexCoordinates]

lemma complexify_trace (b : Basis ι ℝ (selfAdjoint V)) (T : Module.End ℝ (selfAdjoint V)) :
    LinearMap.trace ℂ V (complexify T)=(LinearMap.trace ℝ (selfAdjoint V) T:ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (complexBasis b),
    LinearMap.trace_eq_matrix_trace ℝ b,complexify_matrix]
  simp [Matrix.trace]

end HarmonicCounterexample.RealForm

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.RealForm
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

def restrictReal (T : Module.End ℂ V) : Module.End ℝ (selfAdjoint V) :=
  realPart.comp ((T.restrictScalars ℝ).comp (selfAdjoint.submodule ℝ V).subtype)

lemma complexify_restrictReal (T : Module.End ℂ V)
    (hT : ∀ x,T (star x)=star (T x)) : complexify (restrictReal T)=T := by
  have hfixed (x : selfAdjoint V) : IsSelfAdjoint (T (x:V)) := by
    dsimp [IsSelfAdjoint]
    rw [← hT,x.property]
  have hv (x : selfAdjoint V) : (restrictReal T x:V)=T (x:V) :=
    (hfixed x).coe_realPart
  ext x
  change (restrictReal T (realPart x):V)+Complex.I • (restrictReal T (imaginaryPart x):V)=T x
  rw [hv,hv,← T.map_smul,← T.map_add,realPart_add_I_smul_imaginaryPart]

def complexifyLie : Module.End ℝ (selfAdjoint V) →ₗ⁅ℝ⁆ Module.End ℂ V :=
  { complexifyLinear with
    map_lie' := by
      intro S T
      change complexify (S*T-T*S)=complexify S*complexify T-complexify T*complexify S
      exact (complexifyLinear.map_sub (S*T) (T*S)).trans (by change complexify (S*T)-complexify (T*S)=_; rw [complexify_mul,complexify_mul]) }

variable {κ : Type*} {W : κ → Type*}
  [∀ i,AddCommGroup (W i)] [∀ i,Module ℂ (W i)]
  [∀ i,StarAddMonoid (W i)] [∀ i,StarModule ℂ (W i)]

def complexifyTuple : (∀ i,Module.End ℝ (selfAdjoint (W i))) →ₗ⁅ℝ⁆
    (∀ i,Module.End ℂ (W i)) where
  toFun T i := complexify (T i)
  map_add' S T := funext (fun i => complexifyLinear.map_add (S i) (T i))
  map_smul' c T := funext (fun i => complexifyLinear.map_smul c (T i))
  map_lie' {S T} := funext (fun i => complexifyLie.map_lie (S i) (T i))

end HarmonicCounterexample.RealForm

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.ComplexAngular
open Module
open HarmonicCounterexample.RealForm

lemma harmonicEnd_star_of_conj {l : ℕ} (T : Module.End ℂ (harmonicSpace (Fin 8) l))
    (hT : (spaceRealConjugation l).conj T=T) : ∀ x,T (star x)=star (T x) := by
  intro x
  have h := congrArg (fun A : Module.End ℂ (harmonicSpace (Fin 8) l) => A (star x)) hT
  change (spaceRealConjugation l) (T ((spaceRealConjugation l).symm ((spaceRealConjugation l) x)))=T (star x) at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.Control
open Module HarmonicCounterexample.RealForm HarmonicCounterexample.ComplexAngular
open HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Real generators on the actual real harmonic spaces, not formal matrix
copies with an assumed complexification. -/
def realHarmonicTupleGenerator (L : ℕ) (c : Fin L → ℝ)
    (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    ∀ l : Fin L,Module.End ℝ (realHarmonicSpace (l.val+2)) :=
  fun l => restrictReal (harmonicTupleGenerator L (fun l => (c l:ℂ)) J l)

end HarmonicCounterexample.Control

end

end OAI
end


