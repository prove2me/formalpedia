-- Prove2me | Definitions.hex_78.hex_9a.Def_OAIQ534HG008
-- name    : OAIQ534HG008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:54:13.711685+00:00
-- url     : https://prove2.me/theorems/789aaab4-7122-52cd-9a7e-f0955f46af74
-- title:
--   Definitions bundle OAIQ534HG008 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 332 declarations of OpenAI's Lean: 239 definitions, 4 inductive types or structures and 89 theorems. The definitions and types are `OAI.HarmonicCounterexample.AngularStream.activeIncrement`, `OAI.HarmonicCounterexample.AngularStream.angular`, `OAI.HarmonicCounterexample.AngularStream.base`, `OAI.HarmonicCounterexample.AngularStream.direction`, `OAI.HarmonicCounterexample.AngularStream.increment`, `OAI.HarmonicCounterexample.AngularStream.instNormedAddCommGroupContinuousLinearMapRealId_solutions`, `OAI.HarmonicCounterexample.AngularStream.instNormedSpaceRealContinuousLinearMapId_solutions`, `OAI.HarmonicCounterexample.CausalConstruction.limitChoice`, `OAI.HarmonicCounterexample.CausalConstruction.prefixes`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.MatrixProduct'`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.boundedScalarNeighborhood`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct'_1`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct'_2`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.meanTrace`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.tracefreeProduct'`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.tracefreeProjection`, `OAI.HarmonicCounterexample.FiniteControl.Frobenius.translatedProjection`, `OAI.HarmonicCounterexample.FiniteControl.MatrixProduct'`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.bump`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.coefficient`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.duration`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.extendWord`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.insertWord`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_2`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_3`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_1`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_2`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_3`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.leftWord`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.nonlinearBergerWord`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.nonlinearPacket`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.packetCoefficient`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.packetCoefficientD`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.packetScalar`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.packetScalarD`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.packetStretch`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.state`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.step`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.unitCoefficient` and 203 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: `HarmonicGrowth_AngularStream`, `HarmonicGrowth_Attainment`, `HarmonicGrowth_ControlWords`, `HarmonicGrowth_Damping`, `HarmonicGrowth_EndpointBounds`, `HarmonicGrowth_Flow`, `HarmonicGrowth_GlobalControl`, `HarmonicGrowth_InsertedWord`, `HarmonicGrowth_Profiles`, `HarmonicGrowth_PulseODE`, `HarmonicGrowth_PulseSystem`, `HarmonicGrowth_ScalarODE`, `HarmonicGrowth_SmoothWord`, `HarmonicGrowth_Taylor`, `HarmonicGrowth_Transmission`, `HarmonicGrowth_Variation`.
--
--   **Imports.** It imports the bundles `OAIQ534HG006` and `OAIQ534HG007` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ534HG009` and `OAIQ534HG010`; the statements `OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1`, `OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates` and `OAI.HarmonicCounterexample.LinearODE.global_actual_transmission`; the proofs of `OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1`, `OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates` and `OAI.HarmonicCounterexample.LinearODE.global_actual_transmission`.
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
import Definitions.hex_1a.hex_df.Def_OAIQ534HG006
import Definitions.hex_2f.hex_82.Def_OAIQ534HG007

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Flow
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The exact Peano--Baker iterates, with oriented integrals on the entire real line. -/
def term (A : ℝ → E →L[ℝ] E) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | n+1, t => ∫ s in (0:ℝ)..t, A s (term A x n s)

def flow (A : ℝ → E →L[ℝ] E) (x : E) (t : ℝ) : E := ∑' n, term A x n t



end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def block (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) : E×E →L[ℝ] E×E :=
  (ContinuousLinearMap.snd ℝ E E).prod
    ((A t).comp (ContinuousLinearMap.fst ℝ E E) - b t • ContinuousLinearMap.snd ℝ E E)

def phase (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) (t : ℝ) : E×E :=
  flow (block A b) (x,l • x) t

def value (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) (t : ℝ) : E :=
  (phase A b l x t).1

def velocity (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) (t : ℝ) : E :=
  (phase A b l x t).2

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE

def integratingWeight (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0:ℝ)..t, b s)

open scoped InnerProductSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left composition lifts a bounded coefficient to the Banach space of operators. -/
def leftAction (A : ℝ → E →L[ℝ] E) (t : ℝ) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  ContinuousLinearMap.compL ℝ E E E (A t)

variable [CompleteSpace E]

def operatorValue (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (t : ℝ) : E →L[ℝ] E :=
  value (leftAction A) b l (ContinuousLinearMap.id ℝ E) t

def operatorVelocity (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (t : ℝ) : E →L[ℝ] E :=
  velocity (leftAction A) b l (ContinuousLinearMap.id ℝ E) t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The logarithmic derivative of the actual center-regular value operator. -/
def slope (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l t : ℝ) : E →L[ℝ] E :=
  operatorVelocity A b l t * Ring.inverse (operatorValue A b l t)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Damping
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- An actual orthonormal coordinate map for continuous real endomorphisms. -/
def orthogonalMatrixLinear (b : OrthonormalBasis ι ℝ E) :
    (E →L[ℝ] E) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun T := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  map_add' T U := by rw [ContinuousLinearMap.toLinearMap_add,map_add]
  map_smul' c T := by rw [ContinuousLinearMap.toLinearMap_smul,map_smul]; rfl

def orthogonalMatrix (b : OrthonormalBasis ι ℝ E) :
    (E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
  (orthogonalMatrixLinear b).toContinuousLinearMap

lemma orthogonalMatrix_mul (b : OrthonormalBasis ι ℝ E) (T U : E →L[ℝ] E) :
    orthogonalMatrix b (T*U)=orthogonalMatrix b T*orthogonalMatrix b U := by
  change LinearMap.toMatrix b.toBasis b.toBasis (T*U).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_mul,LinearMap.toMatrix_mul]
  rfl

lemma orthogonalMatrix_one (b : OrthonormalBasis ι ℝ E) :
    orthogonalMatrix b (1:E →L[ℝ] E)=1 := by
  change LinearMap.toMatrix b.toBasis b.toBasis (1:Module.End ℝ E)=1
  exact LinearMap.toMatrix_one b.toBasis

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
variable {ι : Type*} [Fintype ι]

/-- Actual Hilbert--Schmidt coordinates, not the operator norm silently
endowed with a Hilbert inner product. -/
def frobenius (M : Matrix ι ι ℝ) : EuclideanSpace ℝ (ι×ι) :=
  WithLp.toLp 2 (fun p => M p.1 p.2)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frobeniusLinear : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ (ι×ι) where
  toFun := frobenius
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frobeniusCLM : Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ (ι×ι) :=
  frobeniusLinear.toContinuousLinearMap

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Variation
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Actual parameter-jet Peano–Baker terms. -/
def termD (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p : H) : ℕ → ℝ → H →L[ℝ] E
  | 0,_ => 0
  | n+1,t => ∫ s in (0:ℝ)..t,
      (A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def flowD (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p : H) (t : ℝ) : H →L[ℝ] E := ∑' n,termD A A' x p n t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_1 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_1 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_1_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

abbrev OperatorPhase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] E)×(E →L[ℝ] E)

def phaseJet (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p : H) (t : ℝ) : H →L[ℝ] OperatorPhase E :=
  flowD (fun q => block (leftAction (A q)) b) B' (1,l • 1) p t

def valueJet (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p : H) (t : ℝ) : H →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ _ _).comp (phaseJet A b B' l p t)

def velocityJet (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p : H) (t : ℝ) : H →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ _ _).comp (phaseJet A b B' l p t)

def slopeJet (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p : H) (t : ℝ) : H →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) 1
    (Ring.inverse (operatorValue (A p) b l t))).comp (velocityJet A b B' l p t))-
  ((ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (slope (A p) b l t)
    (Ring.inverse (operatorValue (A p) b l t))).comp (valueJet A b B' l p t))

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_2 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_2 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_2 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_2 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_2_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_2 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_4 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_4 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_4 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_4 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_4_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_4 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_5 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_5 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_5 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_5_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_5_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_5 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ScalarODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set

/-- Generic initial data for the actual scalar second-order propagator. -/
def scalarPhase (A p : ℝ → ℝ) (a b t : ℝ) : ℝ×ℝ :=
  flow (block (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) p) (a,b) t

def scalarU (A p : ℝ → ℝ) (t : ℝ) : ℝ := (scalarPhase A p 1 0 t).1
def scalarV (A p : ℝ → ℝ) (t : ℝ) : ℝ := (scalarPhase A p 0 1 t).1

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
/-- The exact parameter-free scalar baseline, produced from the convergent
Peano--Baker solution rather than assumed as a Riccati solution. -/
def scalarBaseline (A p : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  (scalarPhase A p 1 θ t).2/(scalarPhase A p 1 θ t).1

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Taylor
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.PulseTaylor
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact Berger angular coefficient, with b=B_l Id and D=D_J².
Here r=1/m, and the outer scalar a^{-2} is applied separately. -/
def angular (r : ℝ) (b D : E) (q : ℝ) : E :=
  q^r • b+(q^r-q^(r-1)) • D

def angularD (r : ℝ) (b D : E) (q : ℝ) : E :=
  (r*q^(r-1)) • b+(r*q^(r-1)-(r-1)*q^(r-2)) • D

lemma angular_one (r : ℝ) (b D : E) : angular r b D 1=b := by simp [angular]

end HarmonicCounterexample.PulseTaylor

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open HarmonicCounterexample.PulseTaylor
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The source's first-order slow generator, including its precise
Riccati denominator. The angular infinitesimal is r B Id+D. -/
def bergerSlowGenerator (r B β p₀ θ z : ℝ) (D : R) : R :=
  (β/(p₀+2*θ)*z) • (r • (B • (1:R))+D)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E H ι κ : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_7 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_7 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_7 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_7_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_7_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_7 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SmoothWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord

def step (j : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (t-(2*(j:ℝ)+1))
def bump (j : ℕ) (t : ℝ) : ℝ := deriv (step j) t

lemma step_smooth (j : ℕ) : ContDiff ℝ ∞ (step j) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma bump_smooth (j : ℕ) : ContDiff ℝ ∞ (bump j) :=
  (contDiff_infty_iff_deriv.1 (step_smooth j)).2

lemma step_zero {j : ℕ} {t : ℝ} (ht : t ≤ 2*(j:ℝ)+1) : step j t=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma step_one {j : ℕ} {t : ℝ} (ht : 2*(j:ℝ)+2 ≤ t) : step j t=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma bump_zero_after {j : ℕ} {t : ℝ} (ht : 2*(j:ℝ)+2 < t) : bump j t=0 := by
  have he : step j =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact step_one hs.le
  exact he.deriv_eq.trans (deriv_const t 1)

lemma bump_zero_before {j : ℕ} {t : ℝ} (ht : t < 2*(j:ℝ)+1) : bump j t=0 := by
  have he : step j =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    exact step_zero hs.le
  exact he.deriv_eq.trans (deriv_const t 0)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def state (X : ℕ → A) : ℕ → ℝ → A
  | 0,_ => 1
  | n+1,t => NormedSpace.exp (step n t • X n)*state X n t

def coefficient (X : ℕ → A) (n : ℕ) (t : ℝ) : A :=
  ∑ i ∈ Finset.range n,bump i t • X i

def leftWord (X : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => NormedSpace.exp (X n)*leftWord X n

/-- Unit-interval pulses have genuine open round gaps at both endpoints. -/
def duration (n : ℕ) : ℝ := 2*(n:ℝ)+1

lemma duration_pos (n : ℕ) : 0 < duration n := by unfold duration; positivity

def unitState (X : ℕ → A) (n : ℕ) (t : ℝ) : A := state X n (duration n*t)
def unitCoefficient (X : ℕ → A) (n : ℕ) (t : ℝ) : A :=
  duration n • coefficient X n (duration n*t)

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def unitOperator (X : ℕ → A) (n : ℕ) (t : ℝ) : A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A (unitCoefficient X n t)

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set Filter
open scoped Topology BigOperators

lemma bump_deriv_zero_before {j : ℕ} {t : ℝ} (ht : t < 2*(j:ℝ)+1) :
    deriv (bump j) t=0 := by
  have he : bump j =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    exact bump_zero_before hs
  exact he.deriv_eq.trans (deriv_const t 0)

lemma bump_deriv_zero_after {j : ℕ} {t : ℝ} (ht : 2*(j:ℝ)+2 < t) :
    deriv (bump j) t=0 := by
  have he : bump j =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact bump_zero_after hs
  exact he.deriv_eq.trans (deriv_const t 0)

lemma packet_zero_off_interval {i : ℕ} {t : ℝ}
    (ht : t ∉ Icc (2*(i:ℝ)+1) (2*(i:ℝ)+2)) :
    bump i t=0 ∧ deriv (bump i) t=0 := by
  rcases lt_or_ge t (2*(i:ℝ)+1) with h|h
  · exact ⟨bump_zero_before h,bump_deriv_zero_before h⟩
  · have h' : 2*(i:ℝ)+2 < t := lt_of_not_ge (fun hh => ht ⟨h,hh⟩)
    exact ⟨bump_zero_after h',bump_deriv_zero_after h'⟩

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def packetScalar (a : Fin n → ℝ) (t : ℝ) : ℝ := ∑ j,a j*bump j t

def packetScalarD (a : Fin n → ℝ) (t : ℝ) : ℝ := ∑ j,a j*deriv (bump j) t

def packetCoefficient (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) : A :=
  ∑ j,(a j*bump j t) • X j

def packetCoefficientD (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) : A :=
  ∑ j,(a j*deriv (bump j) t) • X j

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set Filter
open scoped Topology BigOperators

lemma wide_packet_intervals_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Icc (2*(i:ℝ)+(3/4:ℝ)) (2*(i:ℝ)+(9/4:ℝ)))
      (Icc (2*(j:ℝ)+(3/4:ℝ)) (2*(j:ℝ)+(9/4:ℝ))) := by
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [hi.2,hj.1]
  · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [hj.2,hi.1]

/-- An angular selector whose jumps lie INSIDE open round gaps. This is
stronger than merely vanishing to infinite order at a packet endpoint and
matches the metric builder's exact local-constancy-or-round hypothesis. -/
theorem exists_round_gap_selector (n : ℕ) [NeZero n] :
    ∃ d : ℝ → Fin n,
      (∀ t i,i ≠ d t → bump i t=0 ∧ deriv (bump i) t=0) ∧
      ∀ t,(∀ᶠ s in 𝓝 t,d s=d t) ∨ (∀ᶠ s in 𝓝 t,∀ i : Fin n,bump i s=0) := by
  classical
  have hex (t : ℝ) : ∃ j : Fin n,∀ i : Fin n,
      t ∈ Icc (2*(i:ℝ)+(3/4:ℝ)) (2*(i:ℝ)+(9/4:ℝ)) → j=i := by
    by_cases ht : ∃ j : Fin n,t ∈ Icc (2*(j:ℝ)+(3/4:ℝ)) (2*(j:ℝ)+(9/4:ℝ))
    · obtain ⟨j,hj⟩ := ht
      refine ⟨j,fun i hi => ?_⟩
      by_contra hij
      exact (Set.disjoint_left.1 (wide_packet_intervals_disjoint (Fin.val_injective.ne hij))) hj hi
    · exact ⟨⟨0,NeZero.pos n⟩,fun i hi => (ht ⟨i,hi⟩).elim⟩
  choose d hd using hex
  have hwide {t : ℝ} {i : Fin n} (hi : t ∈ Icc (2*(i:ℝ)+1) (2*(i:ℝ)+2)) :
      t ∈ Icc (2*(i:ℝ)+(3/4:ℝ)) (2*(i:ℝ)+(9/4:ℝ)) := by constructor <;> linarith [hi.1,hi.2]
  refine ⟨d,?_,?_⟩
  · intro t i hne
    apply packet_zero_off_interval
    intro ht
    exact hne (hd t i (hwide ht)).symm
  · intro t
    by_cases ht : ∃ j : Fin n,t ∈ Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2)
    · obtain ⟨j,hj⟩ := ht
      left
      have he : Ioo (2*(j:ℝ)+(3/4:ℝ)) (2*(j:ℝ)+(9/4:ℝ)) ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith [hj.1]) (by linarith [hj.2])
      filter_upwards [he] with s hs
      rw [hd s j ⟨hs.1.le,hs.2.le⟩,hd t j (hwide hj)]
    · right
      apply Filter.eventually_all.2
      intro j
      have hj : t ∉ Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2) := fun hj => ht ⟨j,hj⟩
      rcases lt_or_ge t (2*(j:ℝ)+1) with h|h
      · filter_upwards [eventually_lt_nhds h] with s hs
        exact bump_zero_before hs
      · have h' : 2*(j:ℝ)+2 < t := lt_of_not_ge (fun hh => hj ⟨h,hh⟩)
        filter_upwards [eventually_gt_nhds h'] with s hs
        exact bump_zero_after hs

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {n : ℕ} {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def unitPacketCoefficient (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) : A :=
  duration n • packetCoefficient a X (duration n*t)

def unitPacketCoefficientD (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) : A :=
  (duration n)^2 • packetCoefficientD a X (duration n*t)

def unitPacketScalar (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  duration n*packetScalar a (duration n*t)

def unitPacketScalarD (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  (duration n)^2*packetScalarD a (duration n*t)

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def extendWord (a : Fin n → ℝ) (X : Fin n → A) (j : ℕ) : A :=
  if h : j < n then a ⟨j,h⟩ • X ⟨j,h⟩ else 0

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators

/-- Fixed global bounds on the actual smooth packets and their time
derivatives. These constants do not depend on the word amplitudes. -/
lemma packet_functions_bounded (j : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ t,|bump j t| ≤ C ∧ |deriv (bump j) t| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (bump_smooth j).continuous.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.1 (bump_smooth j)).2).continuous.continuousOn
  refine ⟨max (max C D) 0,le_max_right _ _,fun t => ?_⟩
  by_cases ht : t ∈ Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2)
  · exact ⟨(show |bump j t| ≤ C by simpa only [Real.norm_eq_abs] using hC t ht).trans
        ((le_max_left C D).trans (le_max_left _ _)),
      (show |deriv (bump j) t| ≤ D by simpa only [Real.norm_eq_abs] using hD t ht).trans
        ((le_max_right C D).trans (le_max_left _ _))⟩
  · obtain ⟨h,h'⟩ := packet_zero_off_interval ht
    simpa only [h,h',abs_zero] using And.intro (le_max_right (max C D) 0) (le_max_right (max C D) 0)

/-- Uniform values and time-derivatives on the normalized unit interval (in
fact globally). The radius is fixed prior to any choice of amplitudes. -/
theorem unitPacketScalar_uniform_bound (n : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (a : Fin n → ℝ) (M : ℝ),
      0 ≤ M → (∀ j,|a j| ≤ M) → ∀ t,
      |unitPacketScalar a t| ≤ C*M ∧ |unitPacketScalarD a t| ≤ C*M := by
  classical
  choose Cs hCs hb using fun j : Fin n => packet_functions_bounded j
  let C := ∑ j : Fin n,Cs j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hCs j)
  have hb₀ (a : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ j,|a j| ≤ M) (t : ℝ) :
      |packetScalar a t| ≤ C*M ∧ |packetScalarD a t| ≤ C*M := by
    constructor
    · calc
        _ ≤ ∑ j : Fin n,|a j*bump j t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n,Cs j*M := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul,mul_comm (Cs j) M]
          exact mul_le_mul (ha j) (hb j t).1 (abs_nonneg _) hM)
        _ = C*M := by rw [← Finset.sum_mul]
    · calc
        _ ≤ ∑ j : Fin n,|a j*deriv (bump j) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n,Cs j*M := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul,mul_comm (Cs j) M]
          exact mul_le_mul (ha j) (hb j t).2 (abs_nonneg _) hM)
        _ = C*M := by rw [← Finset.sum_mul]
  refine ⟨(duration n+(duration n)^2)*C,mul_nonneg (add_nonneg (duration_pos n).le (sq_nonneg _)) hC,?_⟩
  intro a M hM ha t
  have hh := hb₀ a M hM ha (duration n*t)
  have hd := (duration_pos n).le
  constructor
  · calc
      _ = duration n*|packetScalar a (duration n*t)| := by
        rw [unitPacketScalar,abs_mul,abs_of_nonneg hd]
      _ ≤ duration n*(C*M) := mul_le_mul_of_nonneg_left hh.1 hd
      _ ≤ (duration n+(duration n)^2)*C*M := by nlinarith [sq_nonneg (duration n),mul_nonneg hC hM]
  · calc
      _ = (duration n)^2*|packetScalarD a (duration n*t)| := by
        rw [unitPacketScalarD,abs_mul,abs_of_nonneg (sq_nonneg _)]
      _ ≤ (duration n)^2*(C*M) := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)
      _ ≤ (duration n+(duration n)^2)*C*M := by nlinarith [mul_nonneg hC hM]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Transmission
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.LinearODE
open Set Filter
open scoped Topology BigOperators
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {n : ℕ}

/-- The normalized selector is locally constant unless every actual scalar
packet vanishes on a neighborhood. Thus angular changes occur on ROUND gaps. -/
theorem exists_unit_round_gap_selector (n : ℕ) [NeZero n] :
    ∃ d : ℝ → Fin n,
      (∀ t i,i ≠ d t → bump i (duration n*t)=0 ∧ deriv (bump i) (duration n*t)=0) ∧
      ∀ t,(∀ᶠ s in 𝓝 t,d s=d t) ∨
        (∀ᶠ s in 𝓝 t,∀ a : Fin n → ℝ,unitPacketScalar a s=0) := by
  obtain ⟨d,hd,he⟩ := exists_round_gap_selector n
  refine ⟨fun t => d (duration n*t),fun t i hi => hd _ i hi,fun t => ?_⟩
  have hc : Tendsto (fun s : ℝ => duration n*s) (𝓝 t) (𝓝 (duration n*t)) :=
    (continuous_const.mul continuous_id).continuousAt
  rcases he (duration n*t) with h|h
  · exact Or.inl (hc.eventually h)
  · right
    filter_upwards [hc.eventually h] with s hs
    intro a
    simp only [unitPacketScalar,packetScalar,hs,mul_zero,Finset.sum_const_zero]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_9 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_9 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_9 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_9_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_9_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_9 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The exact first-jet coefficient on value/parameter-derivative pairs. -/
def jetBlock (A : E →L[ℝ] E) (A' : H →L[ℝ] E →L[ℝ] E) :
    E×(H →L[ℝ] E) →L[ℝ] E×(H →L[ℝ] E) :=
  (A.comp (ContinuousLinearMap.fst ℝ E (H →L[ℝ] E))).prod
    (((ContinuousLinearMap.compL ℝ H E E) A).comp (ContinuousLinearMap.snd ℝ E (H →L[ℝ] E)) +
      A'.flip.comp (ContinuousLinearMap.fst ℝ E (H →L[ℝ] E)))

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
/-- Exterior extension is by constant coefficients, never by altering the
actual solution on the pulse. -/
def clip01 (t : ℝ) : ℝ := min 1 (max 0 t)
end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def scalarNormalized (v : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  Real.exp (-(∫ s in a..t,v s)) • f t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_10 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_10 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_12 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_12 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_11 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_11 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_11_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_11 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Fintype ι] [Fintype κ] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_13 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_13 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_12 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_12_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_12_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_12 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
open scoped InnerProductSpace
variable {E H ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Fintype ι] [Fintype κ] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_14 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_14 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_13 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_13_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_13_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_13 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_InsertedWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff
variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι]

/-- Actual nonlinear angular coefficients are glued by their deviations from
roundness. This finite sum is smooth without differentiating a discontinuous
angular selector. On disjoint packet supports it is exactly the Berger model. -/
def nonlinearPacket (r : ℝ) (b : E) (D : ι → E) (q : ι → ℝ) : E :=
  b+∑ j,(PulseTaylor.angular r b (D j) (q j)-b)

lemma nonlinearPacket_selected (r : ℝ) (b : E) (D : ι → E) (q : ι → ℝ)
    (d : ι) (hd : ∀ j,j ≠ d → q j=1) :
    nonlinearPacket r b D q=PulseTaylor.angular r b (D d) (q d) := by
  unfold nonlinearPacket
  rw [Finset.sum_eq_single d]
  · abel
  · intro j _ hj
    rw [hd j hj,PulseTaylor.angular_one,sub_self]
  · simp

/-- Smoothness of the actual finite nonlinear coefficient, including all
round gaps. Positivity excludes the sole singularity of real-power calculus. -/
lemma nonlinearPacket_smooth (r : ℝ) (b : E) (D : ι → E) (q : ι → H → ℝ)
    (hq : ∀ j,ContDiff ℝ ∞ (q j)) (hne : ∀ j x,q j x ≠ 0) :
    ContDiff ℝ ∞ (fun x => nonlinearPacket r b D (fun j => q j x)) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro j _
  exact (((hq j).rpow_const_of_ne (hne j)).smul contDiff_const |>.add
    (((hq j).rpow_const_of_ne (hne j)).sub
      ((hq j).rpow_const_of_ne (hne j)) |>.smul contDiff_const)).sub contDiff_const

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Stretch inside one of the disjoint unit-time packets. -/
def packetStretch (a : Fin n → ℝ) (T t : ℝ) (j : Fin n) : ℝ :=
  1+T⁻¹*(duration n)*(a j*bump j (duration n*t))

def nonlinearBergerWord (r : ℝ) (b : E) (D : Fin n → E) (a : Fin n → ℝ)
    (T t : ℝ) : E := nonlinearPacket r b D (packetStretch a T t)

lemma packetStretch_selected (a : Fin n → ℝ) (T t : ℝ) (d : Fin n)
    (hd : ∀ j,j ≠ d → bump j (duration n*t)=0) :
    packetStretch a T t d=1+T⁻¹*unitPacketScalar a t := by
  have hsum : ∑ j : Fin n,a j*bump j (duration n*t)=a d*bump d (duration n*t) := by
    apply Finset.sum_eq_single d
    · intro j _ hj
      rw [hd j hj,mul_zero]
    · simp
  simp only [packetStretch,unitPacketScalar,packetScalar,hsum]
  ring

/-- Exact actual Berger operator on each pulse, with round interpolation
in all gaps. The scalar and angular parts are genuinely the source model. -/
lemma nonlinearBergerWord_selected (r : ℝ) (b : E) (D : Fin n → E) (a : Fin n → ℝ)
    (T t : ℝ) (d : Fin n) (hd : ∀ j,j ≠ d → bump j (duration n*t)=0) :
    nonlinearBergerWord r b D a T t=
      PulseTaylor.angular r b (D d) (1+T⁻¹*unitPacketScalar a t) := by
  unfold nonlinearBergerWord
  rw [nonlinearPacket_selected r b D (packetStretch a T t) d (by
    intro j hj
    simp only [packetStretch,hd j hj,mul_zero,add_zero])]
  rw [packetStretch_selected a T t d hd]

lemma packetStretch_smooth (a : Fin n → ℝ) (T : ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (fun t => packetStretch a T t j) := by
  exact contDiff_const.add (contDiff_const.mul
    (contDiff_const.mul ((bump_smooth j).comp
      (contDiff_const.mul contDiff_id))))

lemma nonlinearBergerWord_smooth (r : ℝ) (b : E) (D : Fin n → E) (a : Fin n → ℝ)
    (T : ℝ) (hne : ∀ j t,packetStretch a T t j ≠ 0) :
    ContDiff ℝ ∞ (nonlinearBergerWord r b D a T) :=
  nonlinearPacket_smooth r b D (fun j t => packetStretch a T t j)
    (packetStretch_smooth a T) hne

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set Filter
open scoped Topology BigOperators ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma nonlinearPacket_round (r : ℝ) (b : E) (D : Fin n → E) :
    nonlinearPacket r b D (fun _ => 1)=b := by
  simp [nonlinearPacket,PulseTaylor.angular_one]

lemma nonlinearBergerWord_round_before (r : ℝ) (b : E) (D : Fin n → E)
    (a : Fin n → ℝ) (T t : ℝ) (ht : duration n*t < 1) :
    nonlinearBergerWord r b D a T t=b := by
  have hq : packetStretch a T t=(fun _ => 1) := by
    funext j
    have hz : bump j (duration n*t)=0 := bump_zero_before (by
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
      linarith)
    simp [packetStretch,hz]
  unfold nonlinearBergerWord
  rw [hq,nonlinearPacket_round]

lemma nonlinearBergerWord_round_after (r : ℝ) (b : E) (D : Fin n → E)
    (a : Fin n → ℝ) (T t : ℝ) (ht : 2*(n:ℝ) < duration n*t) :
    nonlinearBergerWord r b D a T t=b := by
  have hq : packetStretch a T t=(fun _ => 1) := by
    funext j
    have hj : (j:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    have hz : bump j (duration n*t)=0 := bump_zero_after (by linarith)
    simp [packetStretch,hz]
  unfold nonlinearBergerWord
  rw [hq,nonlinearPacket_round]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_1 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_1 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

/-- Positivity of the actual Berger angular operator follows from the
vertical square spectral interval [-B,0], not from a separate positivity hypothesis
on the produced perturbed operator. -/
lemma berger_angular_nonneg (r B q : ℝ) (D : E →L[ℝ] E) (hq : 0 ≤ q)
    (hD : ∀ x,inner ℝ x (D x) ≤ 0)
    (hBD : ∀ x,-(B*‖x‖^2) ≤ inner ℝ x (D x)) (x : E) :
    0 ≤ inner ℝ x (PulseTaylor.angular r (B • (1:E →L[ℝ] E)) D q x) := by
  have h₁ : 0 ≤ q^r*(B*‖x‖^2+inner ℝ x (D x)) :=
    mul_nonneg (Real.rpow_nonneg hq _) (by linarith [hBD x])
  have h₂ : 0 ≤ q^(r-1)*(-inner ℝ x (D x)) :=
    mul_nonneg (Real.rpow_nonneg hq _) (neg_nonneg.2 (hD x))
  have he : inner ℝ x (PulseTaylor.angular r (B • (1:E →L[ℝ] E)) D q x)=
      q^r*(B*‖x‖^2+inner ℝ x (D x))+q^(r-1)*(-inner ℝ x (D x)) := by
    simp only [PulseTaylor.angular,add_apply,
      smul_apply,one_apply_eq_self,
      inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [he]
  exact add_nonneg h₁ h₂

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- Replace only the angular part of an incoming coefficient history on
one new pulse. The formula is global and smooth, with no piecewise selector. -/
def insertWord (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ) : E :=
  history t+α t • (nonlinearBergerWord r b D amps T ((t-a)/T)-b)

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_2 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_2 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_15 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_15 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_14 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_14 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_16 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_16 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_17 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_17 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Profiles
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
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology

namespace HarmonicCounterexample.Schedule

/-- Source period j is indexed here by j-1; no period lengths are changed. -/
def pulse (j : ℕ) : ℝ := (j + 1 : ℝ) ^ 6
def dwell (j : ℕ) : ℝ := (j + 1 : ℝ) ^ 7
def time (j : ℕ) : ℝ := 10 + ∑ i ∈ Finset.range j, (dwell i + 4 * pulse i)
theorem time_succ (j : ℕ) : time (j + 1) = time j + dwell j + 4 * pulse j := by
  simp [time, Finset.sum_range_succ]
  ring

theorem sum_pow_seven (n : ℕ) :
    ∑ j ∈ Finset.range n, (j + 1 : ℝ) ^ 7 =
      (n : ℝ) ^ 8 / 8 + (n : ℝ) ^ 7 / 2 + 7 * (n : ℝ) ^ 6 / 12 -
      7 * (n : ℝ) ^ 4 / 24 + (n : ℝ) ^ 2 / 12 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_pow_six (n : ℕ) :
    ∑ j ∈ Finset.range n, (j + 1 : ℝ) ^ 6 =
      (n : ℝ) ^ 7 / 7 + (n : ℝ) ^ 6 / 2 + (n : ℝ) ^ 5 / 2 -
      (n : ℝ) ^ 3 / 6 + (n : ℝ) / 42 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem time_formula (n : ℕ) :
    time n = (n : ℝ) ^ 8 / 8 + 15 * (n : ℝ) ^ 7 / 14 + 31 * (n : ℝ) ^ 6 / 12 +
      2 * (n : ℝ) ^ 5 - 7 * (n : ℝ) ^ 4 / 24 - 2 * (n : ℝ) ^ 3 / 3 +
      (n : ℝ) ^ 2 / 12 + 2 * (n : ℝ) / 21 + 10 := by
  simp only [time, dwell, pulse, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pow_seven, sum_pow_six]
  ring

theorem time_pos (n : ℕ) : 0 < time n := by
  apply add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 10)
  exact Finset.sum_nonneg fun i _ => by dsimp [dwell, pulse] <;> positivity

theorem tendsto_inv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem time_scaled :
    Tendsto (fun n => time n / (n : ℝ) ^ 8) atTop (𝓝 (1 / 8 : ℝ)) := by
  have h := ((((((((tendsto_const_nhds (x := (1 / 8 : ℝ))).add (tendsto_inv_nat.const_mul (15 / 14))).add
    ((tendsto_inv_nat.pow 2).const_mul (31 / 12))).add
    ((tendsto_inv_nat.pow 3).const_mul 2)).sub
    ((tendsto_inv_nat.pow 4).const_mul (7 / 24))).sub
    ((tendsto_inv_nat.pow 5).const_mul (2 / 3))).add
    ((tendsto_inv_nat.pow 6).div_const 12)).add
    ((tendsto_inv_nat.pow 7).const_mul (2 / 21))).add
    ((tendsto_inv_nat.pow 8).const_mul 10)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [time_formula]
  field_simp

theorem time_strictMono : StrictMono time := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [time_succ]
  have hpos : 0 < dwell n := by dsimp [dwell] <;> positivity
  have hp : 0 ≤ pulse n := by dsimp [pulse] <;> positivity
  linarith

theorem time_atTop : Tendsto time atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 8) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 8 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h := Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hpow time_scaled
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

end HarmonicCounterexample.Schedule

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

/-- A globally smooth, fixed ramp, constant on neighborhoods of both endpoints. -/
def ramp (t : ℝ) : ℝ := Real.smoothTransition (2*t-1/2)

lemma ramp_smooth : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma ramp_zero {t : ℝ} (ht : t ≤ 1/4) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma ramp_one {t : ℝ} (ht : 3/4 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma ramp_range (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma ramp_mono : Monotone ramp := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

lemma pulse_pos (j : ℕ) : 0 < pulse j := by unfold pulse; positivity
lemma dwell_pos (j : ℕ) : 0 < dwell j := by unfold dwell; positivity

/-- Smoothness of this series is LOCAL FINITENESS, not an unproved convergence
claim or an exchange of derivatives and a general infinite sum. -/
theorem smooth_escaping_sum {f : ℕ → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hz : ∀ j t, t ≤ time j → f j t = 0) :
    ContDiff ℝ ∞ (fun t => ∑' j, f j t) := by
  apply contDiff_iff_contDiffAt.2
  intro t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (time_atTop.eventually_gt_atTop (t+1))
  apply (ContDiffAt.sum (s := Finset.range N) (fun j _ => (hf j).contDiffAt)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show t < t+1 by linarith)] with u hu
  apply tsum_eq_sum
  intro j hj
  have hj' : N ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
  exact hz j u (by linarith [hN j hj'])

/-- The upward and downward ramps, with the exact dwell and rest schedule. -/
def window (j : ℕ) (t : ℝ) : ℝ :=
  ramp ((t-time j-pulse j)/pulse j) -
    ramp ((t-time j-2*pulse j-dwell j)/pulse j)

lemma window_smooth (j : ℕ) : ContDiff ℝ ∞ (window j) := by
  apply (ramp_smooth.comp ?_).sub (ramp_smooth.comp ?_) <;>
    fun_prop

lemma window_zero_before {j : ℕ} {t : ℝ} (ht : t ≤ time j + pulse j) :
    window j t = 0 := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  rw [window, ramp_zero, ramp_zero, sub_self]
  · apply (div_le_iff₀ hp).2
    linarith
  · apply (div_le_iff₀ hp).2
    linarith

lemma window_zero_after {j : ℕ} {t : ℝ}
    (ht : time j + 3*pulse j + dwell j ≤ t) : window j t = 0 := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  rw [window, ramp_one, ramp_one, sub_self]
  · apply (le_div_iff₀ hp).2
    linarith
  · apply (le_div_iff₀ hp).2
    linarith

lemma window_range (j : ℕ) (t : ℝ) : 0 ≤ window j t ∧ window j t ≤ 1 := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  have hm := ramp_mono (show (t-time j-2*pulse j-dwell j)/pulse j ≤
      (t-time j-pulse j)/pulse j from (div_le_div_iff_of_pos_right hp).2 (by linarith))
  have ha := ramp_range ((t-time j-pulse j)/pulse j)
  have hb := ramp_range ((t-time j-2*pulse j-dwell j)/pulse j)
  unfold window
  constructor <;> linarith

/-- Controls are arbitrary across periods; only each individual scalar bump is smooth. -/
def increment (z : ℕ → ℝ → ℝ) (qstar : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (pulse j)⁻¹ * z j ((t-time j)/pulse j) + (qstar-1)*window j t

def profile (z : ℕ → ℝ → ℝ) (qstar : ℝ) (j0 : ℕ) (t : ℝ) : ℝ :=
  1 + ∑' j : ℕ, if j0 ≤ j then increment z qstar j t else 0

lemma increment_smooth {z : ℕ → ℝ → ℝ} (hz : ∀ j, ContDiff ℝ ∞ (z j))
    (qstar : ℝ) (j : ℕ) : ContDiff ℝ ∞ (increment z qstar j) := by
  exact (contDiff_const.mul ((hz j).comp
    ((contDiff_id.sub contDiff_const).div_const _))).add
    (contDiff_const.mul (window_smooth j))

lemma increment_zero_before {z : ℕ → ℝ → ℝ}
    (hz : ∀ j u, u ≤ 0 → z j u = 0) {qstar t : ℝ} {j : ℕ}
    (ht : t ≤ time j) : increment z qstar j t = 0 := by
  have hp := pulse_pos j
  rw [increment, hz j _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hp.le),
    window_zero_before (by linarith)]
  ring

lemma increment_zero_after {z : ℕ → ℝ → ℝ}
    (hz : ∀ j u, 1 ≤ u → z j u = 0) {qstar t : ℝ} {j : ℕ}
    (ht : time (j+1) ≤ t) : increment z qstar j t = 0 := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  rw [time_succ] at ht
  rw [increment, hz j _ ((le_div_iff₀ hp).2 (by linarith)),
    window_zero_after (by linarith)]
  ring

lemma profile_smooth {z : ℕ → ℝ → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (z j))
    (hz : ∀ j u, u ≤ 0 → z j u = 0) (qstar : ℝ) (j0 : ℕ) :
    ContDiff ℝ ∞ (profile z qstar j0) := by
  apply contDiff_const.add
  apply smooth_escaping_sum
  · intro j
    split_ifs
    · exact increment_smooth hs _ _
    · exact contDiff_const
  · intro j t ht
    split_ifs
    · exact increment_zero_before hz ht
    · rfl

lemma profile_initial {z : ℕ → ℝ → ℝ}
    (hz : ∀ j u, u ≤ 0 → z j u = 0) {qstar t : ℝ} {j0 : ℕ}
    (ht : t ≤ time j0) : profile z qstar j0 t = 1 := by
  unfold profile
  have he : (fun j : ℕ => if j0 ≤ j then increment z qstar j t else 0) = fun _ => 0 := by
    funext j
    split_ifs with hj
    · exact increment_zero_before hz (ht.trans (time_strictMono.monotone hj))
    · rfl
  rw [he, tsum_zero, add_zero]

lemma profile_period {z : ℕ → ℝ → ℝ}
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j ≤ t) (hhi : t ≤ time (j+1)) :
    profile z qstar j0 t = 1 + increment z qstar j t := by
  unfold profile
  rw [tsum_eq_single j, ite_eq_left hj]
  intro i hi
  split_ifs
  · rcases lt_or_gt_of_ne hi with hij | hij
    · exact increment_zero_after hz1 ((time_strictMono.monotone hij).trans hlo)
    · exact increment_zero_before hz0 (hhi.trans (time_strictMono.monotone hij))
  · rfl

end HarmonicCounterexample.Pulses

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.GlobalGrowth

/-- Every late real time lies between consecutive entries of an unbounded grid.
No interpolation or endpoint-only growth convention is used. -/
lemma grid_bracket {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (N : ℕ) {t : ℝ} (ht : τ N ≤ t) :
    ∃ j ≥ N, τ j ≤ t ∧ t ≤ τ (j+1) := by
  have hshift : Tendsto (fun j => τ (j + N)) atTop atTop :=
    hτ.comp (Filter.tendsto_add_atTop_nat N)
  have hex : ∃ j : ℕ, t < τ (j+N) :=
    (hshift.eventually (eventually_gt_atTop t)).exists
  have hk : Nat.find hex ≠ 0 := by
    intro heq
    have h := Nat.find_spec hex
    simp only [heq, zero_add] at h
    exact h.not_ge ht
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨j + N, Nat.le_add_left _ _, ?_, ?_⟩
  · have h := Nat.find_min hex (show j < Nat.find hex by omega)
    exact le_of_not_gt h
  · have h := (Nat.find_spec hex).le
    simpa only [hj, Nat.succ_eq_add_one, Nat.add_right_comm] using h

end HarmonicCounterexample.GlobalGrowth

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule GlobalGrowth

lemma profile_bounds_on_period {z : ℕ → ℝ → ℝ} {M qstar t : ℝ} {j0 j : ℕ}
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    (hbound : ∀ j u, |z j u| ≤ M) (hq : 1 ≤ qstar)
    (hj : j0 ≤ j) (hlo : time j ≤ t) (hhi : t ≤ time (j+1)) :
    1 - M / pulse j ≤ profile z qstar j0 t ∧
      profile z qstar j0 t ≤ qstar + M / pulse j := by
  rw [profile_period hz0 hz1 hj hlo hhi]
  have hp := pulse_pos j
  have hz := abs_le.1 (hbound j ((t-time j)/pulse j))
  have hw := window_range j t
  have hq0 : 0 ≤ qstar-1 := by linarith
  have hzw := mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.2 hp.le)
  have hzv := mul_le_mul_of_nonneg_left hz.1 (inv_nonneg.2 hp.le)
  have hw0 := mul_nonneg hq0 hw.1
  have hw1 := mul_le_mul_of_nonneg_left hw.2 hq0
  unfold increment
  constructor <;> nlinarith [show M / pulse j = (pulse j)⁻¹ * M by ring]

lemma profile_pulse {z : ℕ → ℝ → ℝ}
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j ≤ t) (hhi : t ≤ time j + pulse j) :
    profile z qstar j0 t = 1 + (pulse j)⁻¹ * z j ((t-time j)/pulse j) := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  rw [profile_period hz0 hz1 hj hlo (by rw [time_succ]; linarith),
    increment, window_zero_before hhi, mul_zero, add_zero]

lemma profile_rest {z : ℕ → ℝ → ℝ}
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j + 3*pulse j + dwell j ≤ t) (hhi : t ≤ time (j+1)) :
    profile z qstar j0 t = 1 := by
  have hp := pulse_pos j
  have hl := dwell_pos j
  rw [profile_period hz0 hz1 hj (by linarith) hhi,
    increment, hz1 j _ ((le_div_iff₀ hp).2 (by linarith)), window_zero_after hlo]
  ring

end HarmonicCounterexample.Pulses

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Schedule

lemma pulse_atTop_limit : Tendsto pulse atTop atTop := by
  exact (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp
    (tendsto_atTop_mono (fun j : ℕ => show (j:ℝ) ≤ (j:ℝ)+1 by linarith)
      tendsto_natCast_atTop_atTop)

end HarmonicCounterexample.Schedule

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_AngularStream
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.CausalConstruction
open Filter Set
open scoped Topology ContDiff

variable {P E : Type*}

/-- Prefixes contain genuine future zero controls, rather than the base point
of an endpoint chart (whose control word need not vanish). -/
def prefixes (zero : P) (choose : ℕ → (ℕ → P) → P) : ℕ → ℕ → P
  | 0 => fun _ => zero
  | n+1 => Function.update (prefixes zero choose n) n (choose n (prefixes zero choose n))

def limitChoice (zero : P) (choose : ℕ → (ℕ → P) → P) (j : ℕ) : P :=
  choose j (prefixes zero choose j)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
open Schedule

/-- Vector-valued local finiteness for the fixed polynomial schedule. -/
theorem smooth_escaping_sum {f : ℕ → ℝ → E} (hf : ∀ j,ContDiff ℝ ∞ (f j))
    (hz : ∀ j t,t ≤ time j → f j t=0) :
    ContDiff ℝ ∞ (fun t => ∑' j,f j t) := by
  apply contDiff_iff_contDiffAt.2
  intro t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (time_atTop.eventually_gt_atTop (t+1))
  apply (ContDiffAt.sum (s:=Finset.range N) (fun j _ => (hf j).contDiffAt)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show t<t+1 by linarith)] with u hu
  apply tsum_eq_sum
  intro j hj
  have hj' : N ≤ j := by simpa only [Finset.mem_range,not_lt] using hj
  exact hz j u (by linarith [hN j hj'])

omit [NormedSpace ℝ E] in
/-- At every actual time in a period there is exactly one possible increment.
Both endpoints have zero increments, so this holds on closed periods. -/
lemma sum_period {f : ℕ → ℝ → E}
    (hz0 : ∀ j t,t ≤ time j → f j t=0)
    (hz1 : ∀ j t,time (j+1) ≤ t → f j t=0)
    {j : ℕ} {t : ℝ} (hlo : time j ≤ t) (hhi : t ≤ time (j+1)) :
    (∑' i,f i t)=f j t := by
  apply tsum_eq_single j
  intro i hi
  rcases lt_or_gt_of_ne hi with hij | hij
  · exact hz1 i t ((time_strictMono.monotone hij).trans hlo)
  · exact hz0 i t (hhi.trans (time_strictMono.monotone hij))

end HarmonicCounterexample.CausalConstruction

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The fixed diagonal leg; initially and during every pulse it is round. -/
def base (qstar : ℝ) (j0 : ℕ) : ℝ → ℝ := Pulses.profile (fun _ _ => 0) qstar j0

lemma base_smooth (qstar : ℝ) (j0 : ℕ) : ContDiff ℝ ∞ (base qstar j0) :=
  Pulses.profile_smooth (fun _ => contDiff_const) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) qstar j0

lemma base_initial {qstar t : ℝ} {j0 : ℕ} (ht : t ≤ time j0) : base qstar j0 t=1 :=
  Pulses.profile_initial (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) ht

lemma base_pulse {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j)
    (hlo : time j ≤ t) (hhi : t ≤ time j+pulse j) : base qstar j0 t=1 := by
  have h := Pulses.profile_pulse (z:=fun _ _ => 0) (qstar:=qstar) (by simp) (by simp) hj hlo hhi
  simpa [base] using h

lemma base_range {qstar : ℝ} (hq : 1 ≤ qstar) (j0 : ℕ) (t : ℝ) :
    base qstar j0 t ∈ Icc 1 qstar := by
  by_cases ht : t ≤ time j0
  · rw [base_initial ht];exact ⟨le_rfl,hq⟩
  · obtain ⟨j,hj,hlo,hhi⟩ := GlobalGrowth.grid_bracket time_atTop j0 (le_of_not_ge ht)
    have h := Pulses.profile_bounds_on_period (z:=fun _ _ => 0) (M:=0) (by simp) (by simp)
      (by simp) hq hj hlo hhi
    simpa [base] using h

/-- Actual angular increment of a period, zero on both open round collars. -/
def increment (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ) (j : ℕ) (t : ℝ) : E :=
  nonlinearBergerWord r b D (s j) (pulse j) ((t-time j)/pulse j)-b

lemma increment_before (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {j : ℕ} {t : ℝ} (ht : t ≤ time j) : increment r b D s j t=0 := by
  have hu : (t-time j)/pulse j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (pulse_pos j).le
  rw [increment,nonlinearBergerWord_round_before r b D (s j) (pulse j) _
    (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (duration_pos n).le hu) (by norm_num)),sub_self]

lemma increment_after (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {j : ℕ} {t : ℝ} (ht : time j+pulse j ≤ t) : increment r b D s j t=0 := by
  have hu : 1 ≤ (t-time j)/pulse j := (le_div_iff₀ (pulse_pos j)).2 (by linarith)
  have hu' : duration n ≤ duration n*((t-time j)/pulse j) := by
    simpa using mul_le_mul_of_nonneg_left hu (duration_pos n).le
  rw [increment,nonlinearBergerWord_round_after r b D (s j) (pulse j) _
    (lt_of_lt_of_le (by simp [duration]) hu'),sub_self]

lemma increment_zero (r : ℝ) (b : E) (D : Fin n → E) {s : ℕ → Fin n → ℝ}
    {j : ℕ} (hj : s j=0) (t : ℝ) : increment r b D s j t=0 := by
  have he : packetStretch (s j) (pulse j) ((t-time j)/pulse j)=(fun _ => 1) := by
    funext i;simp [packetStretch,hj]
  simp only [increment,nonlinearBergerWord,he,nonlinearPacket_round,sub_self]

def activeIncrement (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ) (j0 j : ℕ) : ℝ → E :=
  if j0 ≤ j then increment r b D s j else 0

lemma active_before (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ) (j0 j : ℕ)
    (t : ℝ) (ht : t ≤ time j) : activeIncrement r b D s j0 j t=0 := by
  dsimp [activeIncrement];split_ifs
  · exact increment_before r b D s ht
  · rfl

lemma active_after (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ) (j0 j : ℕ)
    (t : ℝ) (ht : time (j+1) ≤ t) : activeIncrement r b D s j0 j t=0 := by
  dsimp [activeIncrement];split_ifs
  · apply increment_after r b D s
    rw [time_succ] at ht
    linarith [pulse_pos j,dwell_pos j]
  · rfl

/-- Simultaneously smooth infinite angular coefficient. No angular selector is
used in its definition, so discontinuous labels cannot spoil regularity. -/
def angular (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    (qstar : ℝ) (j0 : ℕ) (t : ℝ) : E :=
  PulseTaylor.angular r b D0 (base qstar j0 t)+∑' j,activeIncrement r b D s j0 j t

lemma angular_smooth (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {qstar : ℝ} (hq : 1 ≤ qstar) (j0 : ℕ)
    (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ≠ 0) :
    ContDiff ℝ ∞ (angular r b D0 D s qstar j0) := by
  have hb : ContDiff ℝ ∞ (fun t => PulseTaylor.angular r b D0 (base qstar j0 t)) := by
    have h1 := (base_smooth qstar j0).rpow_const_of_ne (p:=r) (fun t =>
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (base_range hq j0 t).1)))
    have h2 := (base_smooth qstar j0).rpow_const_of_ne (p:=r-1) (fun t =>
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (base_range hq j0 t).1)))
    exact (h1.smul contDiff_const).add ((h1.sub h2).smul contDiff_const)
  apply hb.add (CausalConstruction.smooth_escaping_sum ?_ (active_before r b D s j0))
  intro j
  dsimp [activeIncrement]
  split_ifs with hj
  · exact ((nonlinearBergerWord_smooth r b D (s j) (pulse j) (fun i t => hpos j hj t i)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).sub contDiff_const
  · exact contDiff_const

lemma angular_initial (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {qstar t : ℝ} {j0 : ℕ} (ht : t ≤ time j0) : angular r b D0 D s qstar j0 t=b := by
  have he : (fun j => activeIncrement r b D s j0 j t)=(fun _ => (0:E)) := by
    funext j
    dsimp [activeIncrement]
    split_ifs with hj
    · exact increment_before r b D s (ht.trans (time_strictMono.monotone hj))
    · rfl
  simp only [angular,base_initial ht,PulseTaylor.angular_one,he,tsum_zero,add_zero]

lemma angular_period (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j) (hlo : time j ≤ t) (hhi : t ≤ time (j+1)) :
    angular r b D0 D s qstar j0 t=
      PulseTaylor.angular r b D0 (base qstar j0 t)+increment r b D s j t := by
  rw [angular,CausalConstruction.sum_period (active_before r b D s j0)
    (active_after r b D s j0) hlo hhi]
  simp only [activeIncrement,ite_eq_left hj]

lemma angular_pulse (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j) (hlo : time j ≤ t) (hhi : t ≤ time j+pulse j) :
    angular r b D0 D s qstar j0 t=nonlinearBergerWord r b D (s j) (pulse j) ((t-time j)/pulse j) := by
  rw [angular_period r b D0 D s hj hlo (by rw [time_succ];linarith [pulse_pos j,dwell_pos j]),
    base_pulse hj hlo hhi,PulseTaylor.angular_one,increment]
  abel

lemma angular_leg (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j) (hlo : time j+pulse j ≤ t) (hhi : t ≤ time (j+1)) :
    angular r b D0 D s qstar j0 t=PulseTaylor.angular r b D0 (base qstar j0 t) := by
  rw [angular_period r b D0 D s hj (by linarith [pulse_pos j]) hhi,
    increment_after r b D s hlo,add_zero]

end HarmonicCounterexample.AngularStream

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def direction (D0 : E) (D : Fin n → E) : Option (Fin n) → E
  | none => D0
  | some i => D i

lemma angular_representation [NeZero n] (r : ℝ) (b D0 : E) (D : Fin n → E)
    (s : ℕ → Fin n → ℝ) {qstar : ℝ} (hq : 1 ≤ qstar) (j0 : ℕ)
    (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))
    (t : ℝ) : ∃ (d : Option (Fin n)), ∃ q ∈ Icc (1/2:ℝ) (qstar+1/2),
      angular r b D0 D s qstar j0 t=PulseTaylor.angular r b (direction D0 D d) q := by
  by_cases ht : t ≤ time j0
  · refine ⟨none,1,⟨by norm_num,by linarith⟩,?_⟩
    rw [angular_initial r b D0 D s ht,PulseTaylor.angular_one]
  · obtain ⟨j,hj,hlo,hhi⟩ := GlobalGrowth.grid_bracket time_atTop j0 (le_of_not_ge ht)
    by_cases htp : t ≤ time j+pulse j
    · obtain ⟨d,hd,_⟩ := exists_unit_round_gap_selector n
      let u := (t-time j)/pulse j
      refine ⟨some (d u),packetStretch (s j) (pulse j) u (d u),?_,?_⟩
      · have hh := hpos j hj u (d u)
        exact ⟨hh.1,hh.2.trans (by linarith)⟩
      · rw [angular_pulse r b D0 D s hj hlo htp,
          nonlinearBergerWord_selected r b D (s j) (pulse j) u (d u) (fun i hi => (hd u i hi).1),
          packetStretch_selected (s j) (pulse j) u (d u) (fun i hi => (hd u i hi).1)]
        rfl
    · refine ⟨none,base qstar j0 t,?_,?_⟩
      · have hh := base_range hq j0 t
        exact ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans hh.1,hh.2.trans (by linarith)⟩
      · exact angular_leg r b D0 D s hj (le_of_not_ge htp) hhi

/-- An actual all-time coefficient bound chosen before the entire sequence of
controls and the starting index. Uniformity is compactness of one fixed angular
family, not a bound on a posteriori chosen histories. -/
theorem angular_uniform_bound [NeZero n] (r : ℝ) (b D0 : E) (D : Fin n → E)
    {qstar : ℝ} (hq : 1 ≤ qstar) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (s : ℕ → Fin n → ℝ) (j0 : ℕ),
      (∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2)) →
      ∀ t,‖angular r b D0 D s qstar j0 t‖ ≤ C := by
  classical
  have hc (d : Option (Fin n)) : ContinuousOn (PulseTaylor.angular r b (direction D0 D d))
      (Icc (1/2:ℝ) (qstar+1/2)) := by
    apply ContinuousOn.add
    · exact (continuousOn_id.rpow_const (fun t ht => Or.inl (by change t ≠ 0;linarith [ht.1]))).smul continuousOn_const
    · exact ((continuousOn_id.rpow_const (fun t ht => Or.inl (by change t ≠ 0;linarith [ht.1]))).sub
        (continuousOn_id.rpow_const (fun t ht => Or.inl (by change t ≠ 0;linarith [ht.1])))).smul continuousOn_const
  choose C hC using fun d => isCompact_Icc.exists_bound_of_continuousOn (hc d)
  let M := ∑ d : Option (Fin n),max (C d) 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun d _ => le_max_right _ _)
  refine ⟨M,hM,fun s j0 hpos t => ?_⟩
  obtain ⟨d,q,hq',he⟩ := angular_representation r b D0 D s hq j0 hpos t
  rw [he]
  exact (hC d q hq').trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun i _ => le_max_right (C i) 0) (Finset.mem_univ d)))

end HarmonicCounterexample.AngularStream

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

lemma angular_nonnegative (r B : ℝ) (D0 : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (s : ℕ → Fin n → ℝ) {qstar : ℝ} (hq : 1 ≤ qstar) (j0 : ℕ)
    (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))
    (hD : ∀ d x,inner ℝ x (direction D0 D d x) ≤ 0)
    (hBD : ∀ d x,-(B*‖x‖^2) ≤ inner ℝ x (direction D0 D d x))
    (t : ℝ) (x : E) :
    0 ≤ inner ℝ x (angular r (B • (1:E →L[ℝ] E)) D0 D s qstar j0 t x) := by
  obtain ⟨d,q,hq',he⟩ := angular_representation r (B • (1:E →L[ℝ] E)) D0 D s hq j0 hpos t
  rw [he]
  exact berger_angular_nonneg r B q (direction D0 D d) (by linarith [hq'.1]) (hD d) (hBD d) x

omit [NeZero n] in
lemma angular_zero_pulse (r : ℝ) (b D0 : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (s : ℕ → Fin n → ℝ) {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j) (hz : s j=0)
    (hlo : time j ≤ t) (hhi : t ≤ time j+pulse j) : angular r b D0 D s qstar j0 t=b := by
  rw [angular_period r b D0 D s hj hlo (by rw [time_succ];linarith [pulse_pos j,dwell_pos j]),
    base_pulse hj hlo hhi,PulseTaylor.angular_one,increment_zero r b D hz t,add_zero]

end HarmonicCounterexample.AngularStream

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Attainment
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.FiniteControl
open Matrix
open scoped BigOperators Matrix.Norms.Operator
variable {β : Type*} {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

abbrev MatrixProduct' := ∀ b,Matrix (ι b) (ι b) ℝ

def tracefreeProduct' : Submodule ℝ (MatrixProduct' (ι:=ι)) where
  carrier := {X | ∀ b,(X b).trace=0}
  zero_mem' := by simp
  add_mem' hx hy := by intro b; rw [Pi.add_apply,Matrix.trace_add,hx,hy,add_zero]
  smul_mem' c X hx := by intro b; rw [Pi.smul_apply,Matrix.trace_smul,hx,smul_zero]

def meanTrace (X : MatrixProduct' (ι:=ι)) (b : β) : ℝ :=
  (X b).trace/(Fintype.card (ι b):ℝ)

/-- Linear local SL chart: project away scalar matrices after translating the
exact target to the identity. No abstract manifold chart is assumed. -/
def tracefreeProjection : MatrixProduct' (ι:=ι) →ₗ[ℝ] tracefreeProduct' (ι:=ι) where
  toFun X := ⟨fun b => X b-meanTrace X b • 1,by
    intro b
    have hn : (Fintype.card (ι b):ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,meanTrace]
    rw [div_mul_cancel₀ _ hn,sub_self]⟩
  map_add' X Y := by
    apply Subtype.ext
    funext b
    change (X b+Y b)-meanTrace (X+Y) b • 1=
      (X b-meanTrace X b • 1)+(Y b-meanTrace Y b • 1)
    simp only [Pi.add_apply,Matrix.trace_add,meanTrace,add_div,add_smul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    funext b
    change c • X b-meanTrace (c • X) b • 1=c • (X b-meanTrace X b • 1)
    simp only [Pi.smul_apply,Matrix.trace_smul,meanTrace,smul_eq_mul,
      mul_div_assoc,smul_sub,smul_smul]

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.FiniteControl
open Matrix
open scoped BigOperators Matrix.Norms.Operator Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

def translatedProjection (M : (MatrixProduct' (ι:=ι))ˣ) :
    MatrixProduct' (ι:=ι) →L[ℝ] tracefreeProduct' (ι:=ι) :=
  (tracefreeProjection (ι:=ι)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ (MatrixProduct' (ι:=ι))).flip (↑M⁻¹))

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology

namespace HarmonicCounterexample.Transmission
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

def wholePeriod (K Q B : R) : R := (1+K*Q)*B

def wholePeriodJet {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K Q B : R) (Q' B' : H →L[ℝ] R) : H →L[ℝ] R :=
  (ContinuousLinearMap.mul ℝ R (1+K*Q)).comp B'+
    ((ContinuousLinearMap.mul ℝ R).flip B).comp
      ((ContinuousLinearMap.mul ℝ R K).comp Q')

end HarmonicCounterexample.Transmission

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_EndpointBounds
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_18 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_18 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_16 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_16 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_16 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_16 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

/-- Fixed continuous linear injection from angular coefficients to the
lower-left phase block. It does not depend on histories or parameters. -/
def phaseCoefficientInjection : (E →L[ℝ] E) →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E :=
  (ContinuousLinearMap.compL ℝ (OperatorPhase E) (E →L[ℝ] E) (OperatorPhase E)
      (ContinuousLinearMap.inr ℝ (E →L[ℝ] E) (E →L[ℝ] E))).comp
    (((ContinuousLinearMap.compL ℝ (OperatorPhase E) (E →L[ℝ] E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E))).comp
        (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)))

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} [NeZero n]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_19 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_19 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_17 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_17 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_17 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_17 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter
open scoped Topology

namespace HarmonicCounterexample.LinearODE
open Set Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_20 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_20 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_18 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_18_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_18_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_18 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

open HarmonicCounterexample.FiniteControl.SmoothWord

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_21 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_21 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_19 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_19_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_19_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_19 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set MeasureTheory
open scoped ContDiff BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_3 : NormedAddCommGroup (H →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_3 : NormedSpace ℝ (H →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

/-- The actual Frechet derivative of the ideal packet, retained as a continuous
linear map rather than only its finitely many rays. -/
def unitPacketJet (a' : Fin n → H →L[ℝ] ℝ) (X : Fin n → E) (t : ℝ) : H →L[ℝ] E :=
  duration n • (∑ j,(a' j).smulRight (bump j (duration n*t) • X j))

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_22 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_22 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_20 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_20_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_20_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_20 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} [NeZero n]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_23 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_23 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_21 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_21 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_21_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_21 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_24 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_24 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_22_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_22_rc239ef_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_22_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_22_rc239ef_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_6_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_7 : NormedAddCommGroup (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_25 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_25 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_26 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_26 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_23_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_23_rc239ef_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_23_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_8 : NormedAddCommGroup (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open HarmonicCounterexample.FiniteControl.SmoothWord
open scoped Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_29 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_29 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

def orthogonalMatrixAlgHom (b : OrthonormalBasis ι ℝ E) :
    (E →L[ℝ] E) →ₐ[ℝ] Matrix ι ι ℝ where
  toFun := orthogonalMatrix b
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := orthogonalMatrix_one b
  map_mul' := orthogonalMatrix_mul b
  commutes' c := by simp only [Algebra.algebraMap_eq_smul_one,map_smul,orthogonalMatrix_one]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_30 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_30 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_24_rc239ef_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_24_rc239ef_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_24_rc239ef_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_10 : NormedAddCommGroup (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_24_rc239ef_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_10_rc239ef_1 : NormedSpace ℝ (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_11 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ControlWords
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Topology
open NormedSpace Module Filter
open scoped Topology

namespace HarmonicCounterexample.FiniteControl
open Matrix
open scoped Matrix.Norms.Frobenius ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing
variable {β κ : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]

def tracefreeProduct : Submodule ℝ (MatrixProduct ι) where
  carrier := {X | ∀ b,(X b).trace=0}
  zero_mem' := by simp
  add_mem' hx hy := by intro b; rw [Pi.add_apply,Matrix.trace_add,hx,hy,add_zero]
  smul_mem' c X hx := by intro b; rw [Pi.smul_apply,Matrix.trace_smul,hx,smul_zero]

end HarmonicCounterexample.FiniteControl

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl
open scoped ContDiff
variable {A κ H : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A finite control word with genuine smooth scalar amplitudes. -/
def parameterWord (g : κ → A) (w : List (κ × (H → ℝ))) (x : H) : A :=
  (w.map (fun p => NormedSpace.exp (p.2 x • g p.1))).prod

def constantWord (w : List (κ × ℝ)) : List (κ × (H → ℝ)) :=
  w.map (fun p => (p.1,fun _ => p.2))

def inverseWord (w : List (κ × ℝ)) : List (κ × ℝ) :=
  w.reverse.map (fun p => (p.1,-p.2))

end HarmonicCounterexample.FiniteControl

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius
variable {β : Type*} {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

abbrev MatrixProduct' := ∀ b,Matrix (ι b) (ι b) ℝ

def tracefreeProduct' : Submodule ℝ (MatrixProduct' (ι:=ι)) where
  carrier := {X | ∀ b,(X b).trace=0}
  zero_mem' := by simp
  add_mem' hx hy := by intro b; rw [Pi.add_apply,Matrix.trace_add,hx,hy,add_zero]
  smul_mem' c X hx := by intro b; rw [Pi.smul_apply,Matrix.trace_smul,hx,smul_zero]

def meanTrace (X : MatrixProduct' (ι:=ι)) (b : β) : ℝ :=
  (X b).trace/(Fintype.card (ι b):ℝ)

/-- Linear local SL chart: project away scalar matrices after translating the
exact target to the identity. No abstract manifold chart is assumed. -/
def tracefreeProjection : MatrixProduct' (ι:=ι) →ₗ[ℝ] tracefreeProduct' (ι:=ι) where
  toFun X := ⟨fun b => X b-meanTrace X b • 1,by
    intro b
    have hn : (Fintype.card (ι b):ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,meanTrace]
    rw [div_mul_cancel₀ _ hn,sub_self]⟩
  map_add' X Y := by
    apply Subtype.ext
    funext b
    change (X b+Y b)-meanTrace (X+Y) b • 1=
      (X b-meanTrace X b • 1)+(Y b-meanTrace Y b • 1)
    simp only [Pi.add_apply,Matrix.trace_add,meanTrace,add_div,add_smul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    funext b
    change c • X b-meanTrace (c • X) b • 1=c • (X b-meanTrace X b • 1)
    simp only [Pi.smul_apply,Matrix.trace_smul,meanTrace,smul_eq_mul,
      mul_div_assoc,smul_sub,smul_smul]

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

def translatedProjection (M : (MatrixProduct' (ι:=ι))ˣ) :
    MatrixProduct' (ι:=ι) →L[ℝ] tracefreeProduct' (ι:=ι) :=
  (tracefreeProjection (ι:=ι)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ (MatrixProduct' (ι:=ι))).flip (↑M⁻¹))

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

def boundedScalarNeighborhood (M : (MatrixProduct' (ι:=ι))ˣ) : Set (MatrixProduct' (ι:=ι)) :=
  {X | ∀ b,meanTrace (X*(↑M⁻¹ : MatrixProduct' (ι:=ι))) b ∈ Set.Ioo (1/2:ℝ) (3/2)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct'_1 : NormedAddCommGroup (E →L[ℝ] MatrixProduct' (ι:=ι)) :=
  ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix HarmonicCounterexample.Transmission
open scoped BigOperators Matrix.Norms.Frobenius Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct'_2 : NormedAddCommGroup (E →L[ℝ] MatrixProduct' (ι:=ι)) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.FiniteControl.Frobenius

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseSystem
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ H κ : Type*} [Fintype ξ] [Nonempty ξ]
  {E : ξ → Type*} {ι : ξ → Type*} {n : ℕ} [NeZero n]
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype κ]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_31 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_31 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct : NormedAddCommGroup (H →L[ℝ] MatrixProduct ι) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set
open scoped BigOperators Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixEntry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ((LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.proj i)).toContinuousLinearMap

omit [DecidableEq ι] in
@[simp] lemma matrixEntry_apply (i j : ι) (X : Matrix ι ι ℝ) : matrixEntry i j X=X i j := rfl

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped Matrix.Norms.Frobenius BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions : NormedAddCommGroup ((ι → ℝ) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup

/-- The fixed Frobenius-coordinate norm cost of the diagonal embedding. -/
def diagonalL : (ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
  (Matrix.diagonalLinearMap ι ℝ ℝ).toContinuousLinearMap

@[simp] lemma diagonalL_apply (v : ι → ℝ) : diagonalL v=Matrix.diagonal v := rfl

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.FiniteControl.Frobenius HarmonicCounterexample.Transmission
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_33 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_33 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace

/-- Fixed finite angular and radial constants. -/
structure PulseSystem (E : ξ → Type*) (ι : ξ → Type*) (κ : Type*)
    [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
    [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] where
  basis : ∀ b,OrthonormalBasis (ι b) ℝ (E b)
  r : ℝ
  p₀ : ℝ
  γ : ℝ
  M : ℝ
  B : ξ → ℝ
  β : ξ → ℝ
  θ : ξ → ℝ
  D : ∀ b,κ → E b →L[ℝ] E b
  hD : ∀ b j v,inner ℝ v (D b j v) ≤ 0
  hBD : ∀ b j v,-(B b*‖v‖^2) ≤ inner ℝ v (D b j v)
  hM : 0 ≤ M
  hB : ∀ b,0 ≤ B b
  hθ : ∀ b,0 < θ b
  hγ : 0 < γ
  hden : ∀ b,p₀+2*θ b ≠ 0
  hroot : ∀ b,β b*B b-p₀*θ b-θ b^2=0

variable (S : PulseSystem E ι κ)

def PulseSystem.generator (j : κ) : MatrixProduct ι := fun b =>
  orthogonalMatrix (S.basis b) (bergerSlowGenerator S.r (S.B b) (S.β b) S.p₀ (S.θ b) 1 (S.D b j))

/-- Raw center-regular history plus the quantitative hypotheses used on the
current pulse. This structure contains no transmission conclusion. -/
structure PulseHistory where
  history : ∀ b,ℝ → E b →L[ℝ] E b
  α : ℝ → ℝ
  drift : ℝ → ℝ
  MH : ξ → ℝ
  Mb : ℝ
  l : ξ → ℝ
  B₀ : ℝ
  a : ℝ
  T : ℝ
  δ : ℝ
  ε : ℝ
  smooth : ∀ b,ContDiff ℝ ∞ (history b)
  αsmooth : ContDiff ℝ ∞ α
  driftContinuous : Continuous drift
  MHnonneg : ∀ b,0 ≤ MH b
  Mbnonneg : 0 ≤ Mb
  αbound : ∀ t,|α t| ≤ S.M
  αnonneg : ∀ t,0 ≤ α t
  driftBound : ∀ t,|drift t| ≤ Mb
  bound : ∀ b t,‖history b t‖ ≤ MH b
  nonneg : ∀ b t v,0 ≤ inner ℝ v (history b t v)
  round : ∀ b,∀ t ∈ Icc a (a+T),history b t=α t • (S.B b • (1:E b →L[ℝ] E b))
  lpos : ∀ b,0 < l b
  center : ∀ b,∀ t ≤ 0,∀ v,history b t v=(l b*(l b+B₀)) • v
  driftCenter : ∀ t ≤ 0,drift t=B₀
  apos : 0 ≤ a
  δnonneg : 0 ≤ δ
  εnonneg : 0 ≤ ε
  αclose : ∀ b,∀ t ∈ Icc a (a+T),|α t-S.β b| ≤ δ
  driftClose : ∀ t ∈ Icc a (a+T),|drift t-S.p₀| ≤ δ
  driftLower : ∀ t ∈ Icc a (a+T),S.γ ≤ drift t
  incoming : ∀ b,‖orthogonalMatrix (S.basis b) (slope (history b) drift (l b) a)-S.θ b • (1:Matrix (ι b) (ι b) ℝ)‖ ≤ ε

/-- Fixed chronological smooth control data and a nonempty compact parameter
ball. Slot count is positive; a globally zero family is not substituted. -/
structure PhysicalWord (κ : Type*) where
  d : ℕ
  n : ℕ
  n_ne : n ≠ 0
  slot : Fin n → κ
  amps : Fin n → EuclideanSpace ℝ (Fin d) → ℝ
  smooth : ∀ j,ContDiff ℝ ∞ (amps j)
  radius : ℝ
  radius_pos : 0 < radius

namespace PhysicalWord
variable (w : PhysicalWord κ) (H : PulseHistory S)
abbrev Parameter := EuclideanSpace ℝ (Fin w.d)
def ball : Set w.Parameter := Metric.closedBall 0 w.radius

def coefficient (b : ξ) (x : w.Parameter) : ℝ → E b →L[ℝ] E b :=
  insertWord (H.history b) H.α S.r (S.B b • (1:E b →L[ℝ] E b))
    (fun j => S.D b (w.slot j)) (fun j => w.amps j x) H.a H.T

def baseline (b : ξ) (t : ℝ) : ℝ :=
  scalarBaseline (fun s => H.α (H.a+s)*S.B b) (fun s => H.drift (H.a+s)) (S.θ b) (max 0 (t-H.a))

def value (x : w.Parameter) : MatrixProduct ι := fun b =>
  orthogonalMatrix (S.basis b) (Real.exp (-(∫ t in H.a..H.a+H.T,baseline S H b t)) •
    (operatorValue (w.coefficient S H b x) H.drift (H.l b) (H.a+H.T)*
      Ring.inverse (operatorValue (w.coefficient S H b x) H.drift (H.l b) H.a)))

def defect (x : w.Parameter) : MatrixProduct ι := fun b =>
  orthogonalMatrix (S.basis b) (slope (w.coefficient S H b x) H.drift (H.l b) (H.a+H.T))-
    S.θ b • (1:Matrix (ι b) (ι b) ℝ)

def ideal (x : w.Parameter) : MatrixProduct ι :=
  flow (fun t => ContinuousLinearMap.mul ℝ (MatrixProduct ι)
    (unitPacketCoefficient (fun j => w.amps j x) (S.generator ∘ w.slot) t)) 1 1

end PhysicalWord
end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_GlobalControl
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_34 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_34 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_13 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_35 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_35 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace

/-- Primitive radial coefficients and fixed angular operators. All fields are
scalar/asymptotic or pointwise geometric facts; no transmission/reset/growth
conclusion is part of this data. -/
structure HistoryGeometry (S : PulseSystem E ι κ) where
  D₀ : ∀ b,E b →L[ℝ] E b
  D₀nonpos : ∀ b v,inner ℝ v (D₀ b v) ≤ 0
  BD₀ : ∀ b v,-(S.B b*‖v‖^2) ≤ inner ℝ v (D₀ b v)
  D₀symm : ∀ b x y,inner ℝ (D₀ b x) y=inner ℝ x (D₀ b y)
  Dsymm : ∀ b j x y,inner ℝ (S.D b j x) y=inner ℝ x (S.D b j y)
  qstar : ℝ
  qstar_ge : 1 ≤ qstar
  l : ξ → ℝ
  lpos : ∀ b,0 < l b
  B₀ : ℝ
  B_eq : ∀ b,S.B b=l b*(l b+B₀)
  α : ℝ → ℝ
  drift : ℝ → ℝ
  Mp : ℝ
  Mpnonneg : 0 ≤ Mp
  αsmooth : ContDiff ℝ ∞ α
  driftContinuous : Continuous drift
  αbound : ∀ t,|α t| ≤ S.M
  αnonneg : ∀ t,0 ≤ α t
  driftBound : ∀ t,|drift t| ≤ Mp
  αcenter : ∀ t ≤ 0,α t=1
  driftCenter : ∀ t ≤ 0,drift t=B₀
  αlimit : ∀ b,Tendsto α atTop (𝓝 (S.β b))
  driftLimit : Tendsto drift atTop (𝓝 S.p₀)
  driftLower : ∀ᶠ t in atTop,S.γ ≤ drift t

variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

def HistoryGeometry.coefficient (s : ℕ → Fin n → ℝ) (j0 : ℕ) (b : ξ) (t : ℝ) : E b →L[ℝ] E b :=
  G.α t • angular S.r (S.B b • (1:E b →L[ℝ] E b)) (G.D₀ b) (fun i => S.D b (slot i)) s G.qstar j0 t

def HistoryGeometry.bound (b : ξ) : ℝ := S.M *
  (angular_uniform_bound S.r (S.B b • (1:E b →L[ℝ] E b)) (G.D₀ b)
    (fun i => S.D b (slot i)) G.qstar_ge).choose

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.bound_nonneg (b : ξ) : 0 ≤ G.bound slot b :=
  mul_nonneg S.hM (angular_uniform_bound S.r (S.B b • (1:E b →L[ℝ] E b)) (G.D₀ b)
    (fun i => S.D b (slot i)) G.qstar_ge).choose_spec.1

variable (s : ℕ → Fin n → ℝ) (j0 : ℕ)
  (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))

include hpos

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.coefficient_smooth (b : ξ) : ContDiff ℝ ∞ (G.coefficient slot s j0 b) :=
  G.αsmooth.smul (angular_smooth S.r _ _ _ s G.qstar_ge j0
    (fun j hj t i => by linarith [(hpos j hj t i).1]))

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.coefficient_bound (b : ξ) (t : ℝ) :
    ‖G.coefficient slot s j0 b t‖ ≤ G.bound slot b := by
  rw [HistoryGeometry.coefficient,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul (G.αbound t)
    ((angular_uniform_bound S.r (S.B b • (1:E b →L[ℝ] E b)) (G.D₀ b)
      (fun i => S.D b (slot i)) G.qstar_ge).choose_spec.2 s j0 hpos t)
    (norm_nonneg _) S.hM

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.coefficient_nonnegative (b : ξ) (t : ℝ) (x : E b) :
    0 ≤ inner ℝ x (G.coefficient slot s j0 b t x) := by
  simp only [HistoryGeometry.coefficient,smul_apply,inner_smul_right]
  apply mul_nonneg (G.αnonneg t)
  apply angular_nonnegative S.r (S.B b) (G.D₀ b) (fun i => S.D b (slot i)) s G.qstar_ge j0 hpos
  · intro d x;cases d with
    | none => exact G.D₀nonpos b x
    | some i => exact S.hD b (slot i) x
  · intro d x;cases d with
    | none => exact G.BD₀ b x
    | some i => exact S.hBD b (slot i) x

omit hpos [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.coefficient_center (b : ξ) (t : ℝ) (ht : t ≤ 0) (x : E b) :
    G.coefficient slot s j0 b t x=(G.l b*(G.l b+G.B₀)) • x := by
  rw [HistoryGeometry.coefficient,angular_initial S.r _ _ _ s (ht.trans (time_pos j0).le),
    G.αcenter t ht,one_smul,G.B_eq b]
  rfl

omit hpos [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.coefficient_round (b : ξ) {j : ℕ} (hj : j0 ≤ j) (hz : s j=0)
    (t : ℝ) (ht : t ∈ Icc (time j) (time j+pulse j)) :
    G.coefficient slot s j0 b t=G.α t • (S.B b • (1:E b →L[ℝ] E b)) := by
  rw [HistoryGeometry.coefficient,angular_zero_pulse S.r _ _ _ s hj hz ht.1 ht.2]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.FiniteControl.Frobenius HarmonicCounterexample.Transmission
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_37 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_37 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdEuclideanSpaceFinMatrixProduct (d : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin d) →L[ℝ] MatrixProduct ι) := ContinuousLinearMap.toNormedAddCommGroup


end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped Topology ContDiff BigOperators
variable {κ : Type*} (w : PhysicalWord κ)

/-- Zero belongs to the admissible control space as a genuinely absent pulse,
not as the generally nonzero word at parameter zero. -/
def PhysicalWord.admissible : Set (Fin w.n → ℝ) :=
  {a | a=0 ∨ ∃ x ∈ w.ball,a=(fun i => w.amps i x)}

lemma PhysicalWord.admissible_uniform_bound : ∃ U : ℝ,0 ≤ U ∧
    ∀ a ∈ w.admissible,∀ i,|a i| ≤ U := by
  classical
  choose C hC using fun i : Fin w.n => (isCompact_closedBall (0:w.Parameter) w.radius).exists_bound_of_continuousOn
    (f:=w.amps i) ((w.smooth i).continuous.continuousOn : ContinuousOn (w.amps i) w.ball)
  let U := ∑ i : Fin w.n,max (C i) 0
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  refine ⟨U,hU,fun a ha i => ?_⟩
  rcases ha with rfl | ⟨x,hx,rfl⟩
  · simpa using hU
  · exact (hC i x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ i)))

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.Frobenius
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

def HistoryGeometry.baseline (j : ℕ) (b : ξ) (t : ℝ) : ℝ :=
  scalarBaseline (fun s => G.α (time j+s)*S.B b) (fun s => G.drift (time j+s))
    (S.θ b) (max 0 (t-time j))

def HistoryGeometry.packet (s : ℕ → Fin n → ℝ) (j0 j : ℕ) : MatrixProduct ι := fun b =>
  orthogonalMatrix (S.basis b) (Real.exp (-(∫ t in time j..time j+pulse j,G.baseline j b t)) •
    (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j)*
      Ring.inverse (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j))))

def HistoryGeometry.defect (s : ℕ → Fin n → ℝ) (j0 j : ℕ) : MatrixProduct ι := fun b =>
  orthogonalMatrix (S.basis b) (slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j))-
    S.θ b • (1:Matrix (ι b) (ι b) ℝ)

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)
variable (s : ℕ → Fin n → ℝ) (j0 j : ℕ) (δ ε : ℝ)
  (hpos : ∀ k,j0 ≤ k → ∀ t i,packetStretch (s k) (pulse k) t i ∈ Icc (1/2:ℝ) (3/2))
  (hj : j0 ≤ j) (hz : s j=0) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
  (hr : ∀ t,time j ≤ t → (∀ b,|G.α t-S.β b| ≤ δ) ∧ |G.drift t-S.p₀| ≤ δ ∧ S.γ ≤ G.drift t)
  (hi : ∀ b,‖orthogonalMatrix (S.basis b) (slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j))-
    S.θ b • (1:Matrix (ι b) (ι b) ℝ)‖ ≤ ε)

/-- This is a constructor from the actual stream. All nontrivial input facts
are supplied by the single history-independent threshold theorem. -/
def HistoryGeometry.pulseHistory : PulseHistory S where
  history := G.coefficient slot s j0
  α := G.α
  drift := G.drift
  MH := G.bound slot
  Mb := G.Mp
  l := G.l
  B₀ := G.B₀
  a := time j
  T := pulse j
  δ := δ
  ε := ε
  smooth := G.coefficient_smooth slot s j0 hpos
  αsmooth := G.αsmooth
  driftContinuous := G.driftContinuous
  MHnonneg := G.bound_nonneg slot
  Mbnonneg := G.Mpnonneg
  αbound := G.αbound
  αnonneg := G.αnonneg
  driftBound := G.driftBound
  bound := G.coefficient_bound slot s j0 hpos
  nonneg := G.coefficient_nonnegative slot s j0 hpos
  round := fun b t ht => G.coefficient_round slot s j0 b hj hz t ht
  lpos := G.lpos
  center := G.coefficient_center slot s j0
  driftCenter := G.driftCenter
  apos := (time_pos j).le
  δnonneg := hδ
  εnonneg := hε
  αclose := fun b t ht => (hr t ht.1).1 b
  driftClose := fun t ht => (hr t ht.1).2.1
  driftLower := fun t ht => (hr t ht.1).2.2
  incoming := hi

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_41 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_41 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_42 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_42 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_14 (b : ξ) : NormedAddCommGroup ((E b →L[ℝ] E b) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_15 (b : ξ) : NormedAddCommGroup (Matrix (ι b) (ι b) ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions_1 (b : ξ) : NormedAddCommGroup ((ι b → ℝ) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedAddCommGroup

variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n]

local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_14_rc239ef_1 (b : ξ) : NormedSpace ℝ ((E b →L[ℝ] E b) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_15_rc239ef_1 (b : ξ) : NormedSpace ℝ (Matrix (ι b) (ι b) ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealContinuousLinearMapIdForallMatrix_solutions_1_rc239ef_1 (b : ξ) : NormedSpace ℝ ((ι b → ℝ) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
/-- Background diagonal coefficient, independent of all control choices. -/
def HistoryGeometry.baseCoefficient (j0 : ℕ) (b : ξ) (t : ℝ) : E b →L[ℝ] E b :=
  G.α t • PulseTaylor.angular S.r (S.B b • (1:E b →L[ℝ] E b)) (G.D₀ b) (base G.qstar j0 t)

/-- The genuine fixed diagonal scalar coefficient. -/
def HistoryGeometry.legLambda (d₀ : ∀ b,ι b → ℝ) (j0 : ℕ) (b : ξ) (i : ι b) (t : ℝ) : ℝ :=
  G.α t*((base G.qstar j0 t)^S.r*S.B b+
    ((base G.qstar j0 t)^S.r-(base G.qstar j0 t)^(S.r-1))*d₀ b i)

/-- ACTUAL complete-leg columns with the physical schedule. -/
def HistoryGeometry.legU (d₀ : ∀ b,ι b → ℝ) (j0 j : ℕ) (b : ξ) : Matrix (ι b) (ι b) ℝ :=
  Matrix.diagonal (fun i => scalarU (fun t => G.legLambda d₀ j0 b i (time j+pulse j+t))
    (fun t => G.drift (time j+pulse j+t)) (time (j+1)-(time j+pulse j)))
def HistoryGeometry.legV (d₀ : ∀ b,ι b → ℝ) (j0 j : ℕ) (b : ξ) : Matrix (ι b) (ι b) ℝ :=
  Matrix.diagonal (fun i => scalarV (fun t => G.legLambda d₀ j0 b i (time j+pulse j+t))
    (fun t => G.drift (time j+pulse j+t)) (time (j+1)-(time j+pulse j)))

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_43 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_43 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

/-- Actual center-regular value transmission, including the complete diagonal
leg and with no pulse scalar normalization. -/
def HistoryGeometry.transmission (s : ℕ → Fin n → ℝ) (j0 j : ℕ) (b : ξ) : Matrix (ι b) (ι b) ℝ :=
  orthogonalMatrix (S.basis b)
    (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time (j+1))*
      Ring.inverse (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j)))

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
local instance instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions_2 (b : ξ) : NormedAddCommGroup ((ι b → ℝ) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedAddCommGroup

end HarmonicCounterexample.LinearODE

end

end OAI
end


