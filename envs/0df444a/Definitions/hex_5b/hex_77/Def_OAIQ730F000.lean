-- Prove2me | Definitions.hex_5b.hex_77.Def_OAIQ730F000
-- name    : OAIQ730F000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T09:09:13.324481+00:00
-- url     : https://prove2.me/theorems/5b77c596-0249-511c-bb55-767b6167aa6a
-- title:
--   Definitions bundle OAIQ730F000: OpenAI's finite Fourier definitions rebased onto the sunflower split's bundles (result families 130 and 379)
-- statement:
--   A definitions bundle of OpenAI's proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of finite Fourier transforms (result families 130 and 379)*, OpenAI Math Release, November 24, 2026, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **What it is.** It replaces the bundle `Def_OAIQ556S000` (3b58dd0c). That bundle and the bundles of the split of the sunflower result (`Def_OAIQ552S000`, `Def_OAIQ682SF000`, `Def_OAIQ682EF000`, `Def_OAIQ682EF001`) declare many of the same OpenAI declarations (site tensors, crossings, normalized spectra, spectral placement prices, ...), so no statement could import both. This bundle imports those four sunflower bundles and `Def_FiniteFourierExponent`, and declares only the declarations of `Def_OAIQ556S000` that none of them declares: 184 declarations (150 definitions and instances, 3 structures, 28 theorems), mostly from OpenAI's `FiniteFourier`, `SpectralBooks` and `MatrixMultiplication/AuxiliarySeparation` modules. Every declaration of `Def_OAIQ556S000` is therefore available, under the same name, from this bundle and its imports; the declarations shared with the sunflower bundles were compared after elaboration and agree in type and, for every definition, structure and instance, in value.
--
--   **Imports.** `Def_FiniteFourierExponent`, `Def_OAIQ552S000`, `Def_OAIQ682SF000`, `Def_OAIQ682EF000`, `Def_OAIQ682EF001`.
--
--   **Imported by.** The statement `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_q730`, and the proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms (result families 130 and 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf; Apache License 2.0), definitions carved from lean/OAI at commit 3344da5 (the Fourier-only part of Def_OAIQ556S000, rebased onto Def_OAIQ552S000, Def_OAIQ682SF000, Def_OAIQ682EF000, Def_OAIQ682EF001)

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
import Definitions.hex_af.hex_00.Def_OAIQ552S000
import Definitions.hex_2f.hex_2e.Def_OAIQ682SF000
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000
import Definitions.hex_dc.hex_e2.Def_OAIQ682EF001

section
-- module Solutions.OAIQ556.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

section Y
end Y

section OAIVecLookup
variable {α : Type _}
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
end OAIVecTail
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Circuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted binary linear circuits

Inputs and earlier registers may be reused. Each gate computes one linear combination
of two available scalars. Output wires have free scaling, and zero outputs are free.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Existence

variable {K I O : Type*} [Semiring K]

/-- A row obtainable from the current registers by a free readout. -/
def HasRow {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = (f x)

end Existence

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitComposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and shared inputs for binary linear circuits

Readouts, including zero readouts, can be substituted into later gates.
The old registers remain available throughout the simulation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P : Type*}

section Semiring

variable [Semiring K]

/-- A freely readable scalar-valued function of the inputs. -/
def Available {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = f x

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free reindexing and diagonal scalings

A scaled input can be absorbed into the coefficient of each incident wire. A scaled
output uses the circuit's free readout. In particular a change of order on either
index and multiplication of any input or output by a unit preserve complexity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

/-- Substitute a scaled wire at both sources of a gate. -/
def BinaryGate.rewire (g : BinaryGate K W) (f : W → K × W') : BinaryGate K W' where
  left := (f g.left).2
  right := (f g.right).2
  leftCoeff := g.leftCoeff * (f g.left).1
  rightCoeff := g.rightCoeff * (f g.right).1

/-- Substitute at the source of a free readout and multiply its coefficient. -/
def Readout.rewire (r : Readout K W) (z : K) (f : W → K × W') : Readout K W' :=
  match r with
  | .zero => .zero
  | .scaled c w => .scaled (z * c * (f w).1) (f w).2

/-- A substitution on inputs acts identically on internal state wires. -/
def Program.wireMap {r : ℕ} (f : I → K × I') : I ⊕ Fin r → K × (I' ⊕ Fin r)
  | .inl i => ((f i).1, .inl (f i).2)
  | .inr j => (1, .inr j)

/-- Relabel and scale input wires, at identical gate count. -/
def Program.rewire (f : I → K × I') : {r : ℕ} → Program K I r → Program K I' r
  | _, .nil => .nil
  | _, .step p g => .step (p.rewire f) (g.rewire (wireMap f))

/-- A circuit with relabeled, scaled inputs and relabeled, scaled outputs. -/
def Circuit.rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O) :
    Circuit K I' O' s where
  program := p.program.rewire f
  output o := (p.output (g o).2).rewire (g o).1 (Program.wireMap f)

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitParallel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel copies of binary linear circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P T : Type*}

section Semiring

variable [Semiring K]

def liftInputs {s : ℕ} (p : Circuit K I O s) (f : I → J) : Circuit K J O s :=
  p.rewire (fun i => (1, f i)) (fun o => (1, o))

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary feedback systems

Each state reads two wires from the disjoint union of the inputs and all states.
Repeated wires and zero coefficients are allowed. The inverse matrix formula
agrees with the unique solution of the simultaneous scalar equations.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
noncomputable section

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

variable (F : Feedback K I O s)

variable [Fintype I]

/-- The state equation for an input `x` and a candidate state vector `v`. -/
def IsState (x : I → K) (v : Fin s → K) : Prop :=
  v = F.stateMatrix *ᵥ v + F.inputMatrix *ᵥ x

/-- The solution of the feedback equations at a regular point. -/
def state (x : I → K) : Fin s → K :=
  (1 - F.stateMatrix)⁻¹ *ᵥ (F.inputMatrix *ᵥ x)

end Feedback
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_FeedbackBorder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric border of binary feedback systems

We take the affine Zariski closure of all regular binary feedback systems of bounded
size over the algebraic closure. Equivalently, every polynomial that vanishes on
the locus of their transfer matrices must also vanish on the candidate matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

def mapReadout {W : Type*} (f : K →+* L) : Readout K W → Readout L W
  | .zero => .zero
  | .scaled c w => .scaled (f c) w

namespace Feedback

/-- Keep all wires and extend their weights along a field embedding. -/
def mapCoeffs (F : Feedback K I O s) (f : K →+* L) : Feedback L I O s where
  equation i :=
    let g := F.equation i
    ⟨g.left, g.right, f g.leftCoeff, f g.rightCoeff⟩
  output o := mapReadout f (F.output o)

end Feedback

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Transform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character transforms over splitting fields

The character table has characters as rows and group elements as columns.
The inverse uses the negative group element and divides by the group order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable (G K : Type*) [AddCommGroup G] [Field K]

variable [Fintype G]

/-- Under the splitting hypothesis the character group has the same order as the group. -/
theorem card_character (h : Admissible G K) : Fintype.card (Character G K) = Fintype.card G := by
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  simpa [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) K

variable {G K}

theorem character_orthogonality (χ ψ : Character G K) [Decidable (χ = ψ)] :
    ∑ g : G, (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) =
      if χ = ψ then (Fintype.card G : K) else 0 := by
  classical
  let f : Multiplicative G →* K := (Units.coeHom K).comp (χ / ψ)
  have hsum := sum_hom_units f
  have heval (g : G) : f (Multiplicative.ofAdd g) =
      (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) := by
    change (↑(χ (Multiplicative.ofAdd g) / ψ (Multiplicative.ofAdd g)) : K) =
      _ * ↑(ψ (Multiplicative.ofAdd g)⁻¹)
    simp [div_eq_mul_inv]
  have hequiv : f = 1 ↔ χ = ψ := by
    constructor
    · intro hf
      apply DFunLike.ext
      intro g
      apply Units.ext
      have hval := DFunLike.congr_fun hf g
      change (↑(χ g / ψ g) : K) = 1 at hval
      exact (div_eq_one_iff_eq (Units.ne_zero (ψ g))).mp (by simpa using hval)
    · rintro rfl
      ext g
      simp [f]
  convert hsum using 1
  · rw [← Multiplicative.ofAdd.sum_comp f]
    exact Finset.sum_congr rfl (fun g _ => (heval g).symm)
  · by_cases h : χ = ψ <;> simp [h, hequiv]

variable (G K)

theorem fourier_mul_inverse_of_card_ne_zero [DecidableEq (Character G K)]
    (hN : (Fintype.card G : K) ≠ 0) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 := by
  ext χ ψ
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [fourierMatrix, inverseFourierMatrix, Matrix.of_apply,
    mul_left_comm (↑(χ _) : K), ← Finset.mul_sum, character_orthogonality]
  split <;> simp_all

theorem fourier_mul_inverse [DecidableEq (Character G K)] (h : Admissible G K) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 :=
  fourier_mul_inverse_of_card_ne_zero G K h.1

theorem inverse_mul_fourier [DecidableEq G] (h : Admissible G K) :
    inverseFourierMatrix G K * fourierMatrix G K = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_character G K h))).mp
    (fourier_mul_inverse G K h)

/-- Applying the character transform to the coefficient vector of a group function. -/
def transform (x : G → K) : Character G K → K := (fourierMatrix G K).mulVec x

/-- Applying the normalized negative-character transform. -/
def inverseTransform (y : Character G K → K) : G → K := (inverseFourierMatrix G K).mulVec y

theorem inverseTransform_transform (h : Admissible G K) (x : G → K) :
    inverseTransform G K (transform G K x) = x := by
  classical
  rw [inverseTransform, transform, Matrix.mulVec_mulVec, inverse_mul_fourier _ _ h, Matrix.one_mulVec]

theorem transform_inverseTransform (h : Admissible G K) (y : Character G K → K) :
    transform G K (inverseTransform G K y) = y := by
  classical
  rw [transform, inverseTransform, Matrix.mulVec_mulVec, fourier_mul_inverse _ _ h, Matrix.one_mulVec]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character bases for translations

The positive Fourier transform diagonalizes every additive translation of a finite abelian
group. A symmetric identification of a group with its character group lets the same character
table act with either register as control in the two-phase construction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable (G K : Type*) [AddCommGroup G] [Field K] [Fintype G]

/-- Fourier change of coordinates between the standard basis and the character basis. -/
def fourierEquiv (h : Admissible G K) : (G → K) ≃ₗ[K] (Character G K → K) :=
  { (fourierMatrix G K).mulVecLin with
    invFun := inverseTransform G K
    left_inv := inverseTransform_transform G K h
    right_inv := transform_inverseTransform G K h }

/-- In coordinates the translation sending the standard vector at `y` to the vector at
`y + x` pulls a coefficient function back along subtraction of `x`. -/
def translate (x : G) : (G → K) ≃ₗ[K] (G → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.subRight x)

omit [Fintype G] in
@[simp] theorem translate_apply (x : G) (v : G → K) (y : G) :
    translate G K x v y = v (y - x) := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Swap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two character-table phases implement a weighted swap

A state is its coefficient function on the ordered pair of register labels.
Each local map below is a product of two invertible changes of coordinates.
The controlled phase acts diagonally by the entries of its matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {G K : Type*} [Field K]

/-- Apply a change of coordinates to the first register. -/
def onFirst (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun x ↦ v (x, p.2)) p.1

/-- Apply a change of coordinates to the second register. -/
def onSecond (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun y ↦ v (p.1, y)) p.2

/-- The product of independent maps on the two registers. -/
def localProduct (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) : G × G → K :=
  onSecond B (onFirst A v)

/-- The controlled diagonal phase of a matrix. -/
def controlledPhase (M : Matrix G G K) (v : G × G → K) (p : G × G) : K :=
  M p.1 p.2 * v p

/-- Two occurrences of the indicated phase, interleaved with local products,
send each standard basis vector to a nonzero multiple of its swapped vector. -/
def TwoPhasesGiveWeightedSwap (M : Matrix G G K) : Prop :=
  ∃ (A₀ B₀ A₁ B₁ A₂ B₂ : (G → K) ≃ₗ[K] (G → K)) (w : G × G → Kˣ),
    ∀ (v : G × G → K) (p : G × G),
      localProduct A₂ B₂ (controlledPhase M
        (localProduct A₁ B₁ (controlledPhase M (localProduct A₀ B₀ v)))) p =
        (w p : K) * v p.swap

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_Tensor_ComplexTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation


namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]



end Algebra

section Pullback
variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]


end Pullback

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Endpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two collapsed rectangles of a controlled phase

At height zero the two copies of each register are at the same site, so
its flattening is the original matrix on the two diagonal subspaces. At
width zero it is a diagonal matrix indexed by pairs of register values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {O I K : Type*} [Field K]

/-- The four-leg coefficient with its output pair and input pair written
separately. The left label is repeated at both left sites, and the right
label is repeated at both right sites. -/
def phaseEntry (M : Matrix O I K) (x : O) (y : I) (x' : O) (y' : I) : K :=
  if x = x' ∧ y = y' then M x y else 0

/-- Width zero groups both input legs and both output legs. -/
def phaseWidthZero (M : Matrix O I K) : Matrix (O × I) (O × I) K :=
  fun p q ↦ phaseEntry M p.1 p.2 q.1 q.2

open MatrixMultiplication.Foundation

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Geometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral prices at rectangle placements

The four sites are the top left, top right, bottom left and bottom right
corners. The row label joins the two left corners and the column label joins
the two right corners. The two-triangle upper bound and the four-leg
first-phase lower bound coincide on every rectangle. Splitting a rectangle
at a collapsed width or height gives the rank and sparsity estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The four-site price for a family of controlled diagonal operators. -/
abbrev PhasePrice (T : Type*) := T → (Fin 4 → Plane) → ℝ

/-- Four corners in the order of the input legs and then their output partners. -/
def rectangleSites (L W : ℝ) : Fin 4 → Plane :=
  ![WithLp.toLp 2 ![-W/2, L/2], WithLp.toLp 2 ![W/2, L/2],
    WithLp.toLp 2 ![-W/2, -L/2], WithLp.toLp 2 ![W/2, -L/2]]

def rectanglePrice {T : Type*} (P : PhasePrice T) (M : T) (L W : ℝ) : ℝ :=
  P M (rectangleSites L W)

def rectangleDiagonal (L W : ℝ) := Real.sqrt (L^2 + W^2)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Spectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness of the normalized spectrum

The direct sum and tensor product of restriction classes give a semiring. It suffices here that
each class is a restriction of a natural number, represented by a diagonal tensor. We view a
point as a function into the nonnegative reals with the topology of pointwise convergence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set NNReal

variable {S : Type*} [Semiring S]






end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}




end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Crossing
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]




end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Restriction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and reindexing of tensor restrictions
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]
variable {A B C : I → Type*} [∀ i, Fintype (A i)]




end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Raw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite coefficient tensors and local restriction

The coordinate type at each site is arbitrary and finite. Keeping the local
types in the format lets the tensor product use pairs of basis indices and the
direct sum use disjoint unions. Mutual restriction identifies changes of basis
and redundant local dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w


attribute [instance] Raw.finiteLeg

namespace Raw

variable {I : Type u} {K : Type w}

noncomputable section
open scoped Classical









end
end Raw

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]



end Crossing

namespace SiteTensor.Raw

universe v



end SiteTensor.Raw

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_SumDef
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums in coordinates

The direct sum of tensors extends their coefficient functions by zero along the
two summand inclusions at every site and adds the resulting coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {X Y Z K : Type*} [Fintype X]






variable {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [AddCommMonoid K]





end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_AddLaws
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling laws for direct sums of site tensors
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I K : Type*} [Fintype I] [AddCommMonoid K]
variable {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]







end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Distrib
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor product distributes over the direct sum

The relabeling at each site sends a paired index with a left (respectively,
right) tag to a left (respectively, right) tagged pair. All sites must choose
the same tag for a coefficient of the direct sum to contribute.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]


end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_MulLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication laws for finite tensors up to mutual restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I K : Type*} [Fintype I] [CommSemiring K]





end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Product
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Products preserve tensor restriction

The site matrices for two restrictions act on paired basis indices by their
Kronecker products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I F : Type*} [Fintype I] [CommSemiring F]
  {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]


end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Ops
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sum of finite coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe v u w

variable {I : Type u} {K : Type w} [Fintype I]



end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Quotient
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor classes ordered by restriction

Mutual restriction identifies precisely those tensors with the same upper and lower
bounds in the local restriction preorder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w


variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]






end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Sum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums preserve tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]
variable {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]



end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorSemiring
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section












variable [Nonempty I]




end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Nonzero
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]




end Semiring


end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RawLogPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))


end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_DiagonalRaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal tensors and their direct sums -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [Fintype I] [CommSemiring K]






end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Diagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural numbers in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [CommSemiring K]



end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Push
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padding the local coordinate spaces with zeros -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I K : Type*} [Fintype I] [CommSemiring K]
variable {A B : I → Type*} [∀ i, Fintype (A i)]



end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralSpace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of tensors placed in a metric space

Each tensor has one finite-dimensional coordinate space per index. A map of the
indices groups all factors in each fiber at one site, including the scalar slot
of an empty fiber. Thus prices indexed by arbitrary lists of sites also handle
collisions, relabelings and insertion of trivial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

namespace SiteTensor.Raw

variable {I J K : Type*} [Fintype I]



end SiteTensor.Raw

open SiteTensor


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorGroupRaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping local indices along a placement

A matrix acting at an occupied site is the tensor product of the matrices
on its preimages. This makes grouping monotone for arbitrary placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical




namespace Raw

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]





end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorGroupAdd
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping a direct sum over occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

namespace SiteTensor.Raw

universe v

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]




end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_TensorGrouping
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping placed tensors on restriction classes

Even with unoccupied sites, grouping commutes with tensor products and is
monotone for restriction. Applied to a diagonal of arbitrary label dimension,
any normalized spectral point therefore evaluates a power of that dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

universe v u u' w
variable {I : Type u} {J : Type u'} {K : Type w} [Fintype I] [Fintype J] [CommSemiring K]







end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhasePrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral placement of a controlled phase

The input and output copies of the row label occupy legs 0 and 2.
The two copies of the column label occupy legs 1 and 3. At coincident
positions the spectral placement groups the corresponding coordinate spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

/-- Input row, input column, output row, output column. -/
def phaseLeg (R C : Type) : Fin 4 → Type := ![R, C, R, C]

def fourLegs {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i ↦ i.elim0))))

instance phaseLegFintype (R C : Type) [Fintype R] [Fintype C] (i : Fin 4) :
    Fintype (phaseLeg R C i) := by
  exact fourLegs (F := fun j ↦ Fintype (phaseLeg R C j)) (inferInstance : Fintype R) (inferInstance : Fintype C)
    (inferInstance : Fintype R) (inferInstance : Fintype C) i

variable {K : Type*} [Field K] {R C S D : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype D]

/-- The four-leg tensor associated with an ordinary operator on two registers. -/
def operatorRaw (T : Matrix (R × C) (R × C) K) : Raw (Fin 4) K where
  Leg := phaseLeg R C
  finiteLeg := phaseLegFintype R C
  coeff z := T (z 2, z 3) (z 0, z 1)

/-- The tensor of the diagonal operator associated with `M`. -/
def phaseRaw (M : Matrix R C K) : Raw (Fin 4) K := operatorRaw (phaseWidthZero M)

/-- The manuscript's price `P_M(A,B,A',B')`. -/
def fourierPhasePrice (P : SpectralPlacementPrices K Plane) : PhasePrice (Matrix R C K) :=
  fun M x ↦ P.price (phaseRaw M) x

/-- An assignment in the four chosen coordinate bases. -/
def phaseCoordinates (r : R) (c : C) (s : R) (d : C) (i : Fin 4) : phaseLeg R C i :=
  fourLegs r c s d i

open scoped Kronecker

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ZariskiCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of polynomial tensor coordinates

Each polynomial equation vanishing on a punctured affine polynomial curve
over an infinite field also vanishes at its specialization to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K]


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PowerSpan
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K]


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GroupedPower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor powers in a fixed coordinate representation

Grouping the `n` copies of each local leg identifies a coordinate tensor
power with the `n`th power in the tensor semiring of finite-site tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]


end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceOrdinary
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral price of an ordinary sum

For a normalized spectral point on the occupied sites, restriction
monotonicity and direct-sum additivity bound the value of the sum by the
sum of the values. Taking logarithms selects one nonzero summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal

namespace SiteTensor

universe v
noncomputable section

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {A : I → Type v} [∀ i, Fintype (A i)]



variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))



end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseSublevels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed sublevels of the controlled-phase rectangle value

The four-leg lift is polynomial in matrix coordinates: each coefficient is
either zero or one matrix entry. The closed-sublevel theorem for a normalized
spectral point therefore applies in each fixed matrix format. The rectangle
value assigns zero to the zero matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

/-- Matrices in affine coordinates indexed by a row-column pair. -/
abbrev matrixPoint (M : Matrix R C K) (q : R × C) : K := M q.1 q.2

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binary diagonal price on occupied sites

A finite site set is enumerated by `Fin S.card` to allow arbitrary ambient
universes. Grouping repeated labels onto their occupied sites preserves its
binary diagonal class because surjective grouping is a semiring homomorphism.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)



end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral tests on the doubled list

The two column-index legs are distinct tensor sites with the same label. Pairing
the vector legs of two lists gives the four-terminal phase tensor of their Gram
matrix. The list value is subadditive, bounded by the number of columns, and has
Zariski-closed sublevels.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical BigOperators Matrix NNReal
noncomputable section

abbrev listLeg (R C : Type) : Fin 3 → Type := ![R,C,C]

def triple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

instance listLegFintype (R C : Type) [Fintype R] [Fintype C] (i : Fin 3) :
    Fintype (listLeg R C i) :=
  triple (F := fun j => Fintype (listLeg R C j)) (inferInstance : Fintype R)
    (inferInstance : Fintype C) (inferInstance : Fintype C) i

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

/-- The list tensor with coefficients of ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ. -/
def listRaw (U : Matrix R C K) : Raw (Fin 3) K where
  Leg := listLeg R C
  finiteLeg := listLegFintype R C
  coeff z := if (z 1 : C) = z 2 then U (z 0) (z 1) else 0

def listCoordinates (r : R) (a b : C) : ∀ i, listLeg R C i :=
  triple r a b

abbrev listCoeffs (U : Matrix R C K) : ((i : Fin 3) → listLeg R C i) → K :=
  (listRaw U).coeff

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

/-- Evaluation of the list at a normalized spectral point on its three sites. -/
def listValue (U : Matrix R C K) : ℝ≥0 := φ.val (ofRaw (listRaw U))

def listCoordinatesEquiv (R C : Type) : ((i : Fin 3) → listLeg R C i) ≃ R × C × C where
  toFun z := (z 0, z 1, z 2)
  invFun p := listCoordinates p.1 p.2.1 p.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_TriangleLabelPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common label on a triangle

The price of an arbitrary finite label is the binary price multiplied by
its base-two logarithmic dimension. This computation applies when sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

noncomputable local instance triangleLabelPriceDecidableEq : DecidableEq Plane := Classical.decEq _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of the vector leg of a list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]
variable (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)

variable {x a b : Plane} {δ : ℝ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def PricesListsAt (x a b : Plane) (δ : ℝ) : Prop :=
  ∀ (R C : Type) [Fintype R] [Fintype C] (U : Matrix R C K),
    P.price (listRaw U) ![x,a,b] = δ * Real.logb 2 (listValue φ U : ℝ)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedValuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Valuative specialization of affine coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks MvPolynomial
open scoped Classical

universe u v
variable {K : Type u} [Field K] {S : Type v} {ι κ : Type}

/-- Evaluate a polynomial simultaneously at a family of affine points. -/
noncomputable def familyEval (x : S → ι → K) : MvPolynomial ι K →+* (S → K) :=
  RingHom.pi (fun s => eval (x s))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ProgramEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous equations for a straight-line program

The register numbered zero is the newest register. When a gate is appended,
the source registers of each equation are therefore shifted by one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Program

variable {K I : Type*}

def shiftGate {s : ℕ} (g : BinaryGate K (I ⊕ Fin s)) :
    BinaryGate K (I ⊕ Fin (s + 1)) where
  left := Sum.map id Fin.succ g.left
  right := Sum.map id Fin.succ g.right
  leftCoeff := g.leftCoeff
  rightCoeff := g.rightCoeff

/-- The gate defining each register, with all sources indexed in the completed program. -/
def equations : {s : ℕ} → Program K I s → Fin s → BinaryGate K (I ⊕ Fin s)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (shiftGate g) (fun j => shiftGate (p.equations j))

end Program

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitToFeedback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acyclic circuits as uniquely solvable feedback systems

Each gate supplies its own equation. Evaluating gates in order gives the unique
state vector. The same readouts therefore realize exactly the circuit matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K I O : Type*} [Field K] {s : ℕ}

/-- Regard each gate of the program as one simultaneous state equation. -/
def Circuit.toFeedback (p : Circuit K I O s) : Feedback K I O s where
  equation := p.program.equations
  output := p.output

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedTwoMinors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-minor obstruction with simultaneous errors

Restrict to common rows and two disjoint column lists. Each direct input readout
can contribute to at most one of the two restricted ranks. A single product of
determinants makes this obstruction valid on the joint Zariski closure.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open Matrix MvPolynomial
open scoped Classical
noncomputable section

def minorPolynomial {L I O Q : Type*} [Field L] [Fintype Q] [DecidableEq Q]
    (row : Q → O) (col : Q → I) : MvPolynomial (O × I) L :=
  (Matrix.of fun i j => (X (row i, col j) : MvPolynomial (O × I) L)).det

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBorderQuotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of the sparse dictionary bound through successive row quotients -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Matrix MvPolynomial
open scoped Classical NNReal
noncomputable section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

def rowElimination (i : R) (z : R → K) : Matrix R R K :=
  1 - vecMulVec z (Pi.single i 1)

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def rankListLocus (R C : Type) [Fintype R] [Fintype C] (r : ℕ) (b : ℝ≥0) :
    Set (Matrix R C K) :=
  {A | ∃ B U : Matrix R C K, B.rank ≤ r ∧ listValue φ U ≤ b ∧ A = B + U}

def rankSparseLocus (R C K : Type*) [Field K] [Fintype R] [Fintype C] (r : ℕ) (T : ℝ) :
    Set (Matrix R C K) :=
  {A | ∃ B U : Matrix R C K, B.rank ≤ r ∧ (matrixEntryCount U : ℝ) ≤ T ∧ A = B + U}

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedQuotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Block pivots in a quotient of independent lists

Reading the coordinate blocks of a single row space in order produces pivots
whose dimensions telescope. A rank correction can involve every block.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module LinearMap
variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K W]

/-- Row vectors whose first `t` blocks vanish. -/
def blockKernel (f : ℕ → W →ₗ[K] V) : ℕ → Submodule K W
  | 0 => ⊤
  | t + 1 => blockKernel f t ⊓ LinearMap.ker (f t)

/-- The pivot space in block `t` after all earlier blocks have been eliminated. -/
def blockPivots (f : ℕ → W →ₗ[K] V) (t : ℕ) : Submodule K V :=
  (blockKernel f t).map (f t)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additivity of list values across independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D E : Type}
    [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def legTriple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

def splitFirstBlock (R : Type) (J : ℕ) : R ⊕ (R × Fin J) ≃ R × Fin (J+1) where
  toFun := Sum.elim (fun r => (r, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv p := by rcases p with r | ⟨r,j⟩ <;> simp
  right_inv p := by rcases p with ⟨r,j⟩; cases j using Fin.cases <;> simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterExtension
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Character tables after extending a splitting field -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G K L : Type*} [AddCommGroup G] [Fintype G] [Field K] [Field L]

/-- A field extension preserves both splitting assumptions on `G`. -/
theorem Admissible.map (h : Admissible G K) (f : K →+* L) : Admissible G L := by
  obtain ⟨hN, z, hz⟩ := h
  exact ⟨by simpa only [map_natCast, map_zero] using (f.injective.ne hN), ⟨f z, hz.map_of_injective f.injective⟩⟩

/-- Extending a character means applying the field embedding to each of its unit values. -/
def extendCharacter (f : K →+* L) (χ : Character G K) : Character G L :=
  (Units.map f.toMonoidHom).comp χ

omit [Fintype G] in
theorem injective_extendCharacter (f : K →+* L) : Function.Injective (extendCharacter (G := G) f) := by
  intro a b h
  apply DFunLike.ext
  intro x
  apply Units.map_injective (f := f.toMonoidHom) f.injective
  exact DFunLike.congr_fun h x

/-- In a splitting field all the characters are already present. -/
noncomputable def characterExtensionEquiv (h : Admissible G K) (f : K →+* L) :
    Character G K ≃ Character G L :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective_extendCharacter f, (card_character G K h).trans (card_character G L (h.map f)).symm⟩)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_GroupReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of a finite Fourier problem along a group isomorphism -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K]

/-- Reindex the characters by precomposing with the inverse group isomorphism. -/
def characterGroupEquiv (e : G ≃+ H) : Character G K ≃ Character H K :=
  (AddEquiv.toMultiplicative e).monoidHomCongrLeftEquiv

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairing two triangle lists at the center of the rectangle -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix
noncomputable section

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

def leftSites : Fin 3 → Fin 5 := ![4,0,2]
def rightSites : Fin 3 → Fin 5 := ![4,1,3]
def corners : Fin 4 → Fin 5 := ![0,1,2,3]

abbrev pairedLeg (R C : Type) (s : Fin 3 → Fin 5) (j : Fin 5) :=
  (i : {i // s i = j}) → listLeg R C i.val

abbrev cornerLeg (C D : Type) (j : Fin 5) :=
  (i : {i // corners i = j}) → phaseLeg C D i.val

def eqWeight {A : Type} (a b : A) : K := if a = b then 1 else 0

def pairMap (K : Type*) [Field K] (R C D : Type) (j : Fin 5) :
    cornerLeg C D j → pairedLeg R C leftSites j × pairedLeg R D rightSites j → K := by
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))))
  · exact fun x t => eqWeight (A := C) (x ⟨0,rfl⟩) (t.1 ⟨1,rfl⟩)
  · exact fun x t => eqWeight (A := D) (x ⟨1,rfl⟩) (t.2 ⟨1,rfl⟩)
  · exact fun x t => eqWeight (A := C) (x ⟨2,rfl⟩) (t.1 ⟨2,rfl⟩)
  · exact fun x t => eqWeight (A := D) (x ⟨3,rfl⟩) (t.2 ⟨2,rfl⟩)
  · exact fun _ t => eqWeight (A := R) (t.1 ⟨0,rfl⟩) (t.2 ⟨0,rfl⟩)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseValueLaws
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral values of sums and scalar multiples of controlled phases -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

/-- The real-valued evaluation of a controlled phase by a normalized point. -/
def phasePointValue (M : Matrix R C K) : ℝ := φ.val (ofRaw (phaseRaw M))

abbrev phaseCoeffs (M : Matrix R C K) : ((i : Fin 4) → phaseLeg R C i) → K :=
  (phaseRaw M).coeff

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGramValue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Detecting the two Fourier phases in the paired lists -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix Kronecker NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

def legs {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0))))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform thin-rectangle parameters -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

def batchHeight (m : ℝ) := (16/5) / Real.sqrt m
def batchTriangle (L : ℝ) := (L + Real.sqrt (L^2 + 1)) / 2
def batchHubTriangle (L : ℝ) := L/2 + Real.sqrt (1/16 + L^2/4)

structure BatchScaleBounds (m L δ τ : ℝ) : Prop where
  height_pos : 0 < L
  height_le : L ≤ 1/100
  half_le : 1/2 ≤ δ
  triangle_le : δ ≤ 1
  ratio : δ / (L+1) ≤ 51/100
  gap : 5 * (L+1) ≤ (2*δ - (L+1)) * m
  hub_le : τ ≤ 1
  excess : (τ + 1/4 - δ) * m ≤ 11

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common triangle and rectangle placements for the batch -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical
noncomputable section

def batchCenter : Plane := WithLp.toLp 2 ![0,0]
def batchHub : Plane := WithLp.toLp 2 ![-1/4,0]

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBlockDetection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous detection of arbitrary Fourier blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal Matrix
noncomputable section

variable {K F : Type*} [Field K] [Field F] {n J : ℕ}

def blockInputOutput (f : K →+* F) (B : FourierBlock K n) :=
  Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) (B.matrix.map f)ᵀ

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback_FeedbackTransfer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rational transfer and its specializations

The common denominator is the determinant of the delayed state pencil. Its
value is one at zero, and is nonzero at one precisely for regular systems.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Feedback

open Matrix Polynomial
noncomputable section

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

/-- The polynomial state pencil. -/
def statePencil : Matrix (Fin s) (Fin s) K[X] :=
  1 - (X : K[X]) • F.stateMatrix.map C

/-- A common denominator, equal to one when the delays vanish. -/
def transferDenom : K[X] := F.statePencil.det

/-- The common-denominator numerator for the rational input-output matrix. -/
def transferNumer : Matrix O I K[X] :=
  F.transferDenom • F.readInput.map C +
    F.readState.map C * F.statePencil.adjugate * ((X : K[X]) • F.inputMatrix.map C)

/-- The rational transfer matrix over the one-variable function field. -/
def rationalTransfer : Matrix O I (RatFunc K) := fun i j =>
  algebraMap K[X] (RatFunc K) (F.transferNumer i j) /
    algebraMap K[X] (RatFunc K) F.transferDenom

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback_WalkCount
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short-walk supports in a binary feedback system

All tensor slots share one delay variable. A first slot that has reached an input
fixes its column label and disappears without consuming a bit. Visiting a state
consumes one bit and selects one of two predecessors. Induction on total degree
and number of slots therefore counts endpoints without encoding the individual
walk lengths, even when the state graph has cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators Classical

namespace Feedback

noncomputable section

open PowerSeries

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

/-- Coefficient of the signal on a wire, with one delay charged at every state. -/
def signalCoeff : ℕ → I ⊕ Fin s → I → K
  | 0, .inl a, x => if a = x then 1 else 0
  | 0, .inr _, _ => 0
  | _ + 1, .inl _, _ => 0
  | n + 1, .inr a, x => (F.equation a).eval (fun w => signalCoeff n w x)

/-- Formal transfer to an individual input or state wire. -/
def signalSeries (p : I ⊕ Fin s) (x : I) : PowerSeries K :=
  PowerSeries.mk (fun n => F.signalCoeff n p x)

@[simp] theorem signalSeries_input (a x : I) :
    F.signalSeries (.inl a) x = if a = x then 1 else 0 := by
  ext n
  cases n <;> by_cases h : a = x <;> simp [signalSeries, signalCoeff, h, PowerSeries.coeff_one]

/-- The output transfer as a matrix of power series at delay zero. -/
def delaySeries (o : O) (x : I) : PowerSeries K :=
  match F.output o with
  | .zero => 0
  | .scaled c p => C c * F.signalSeries p x

/-- Tensor entry of the signals selected in a tuple, in the common variable. -/
def signalProduct {j : ℕ} (p : Fin j → I ⊕ Fin s) (x : Fin j → I) : PowerSeries K :=
  ∏ a, F.signalSeries (p a) (x a)

variable [Fintype I]

/-- Input tuples supporting one total degree at the indicated tuple of signals. -/
def walkSupport (n : ℕ) {j : ℕ} (p : Fin j → I ⊕ Fin s) : Finset (Fin j → I) :=
  Finset.univ.filter fun x => PowerSeries.coeff n (F.signalProduct p x) ≠ 0

/-- Columns where the degree-`n` coefficient of the tensor power is nonzero
in this row of output selections. -/
def outputSupport (n : ℕ) {j : ℕ} (row : Fin j → O) : Finset (Fin j → I) :=
  Finset.univ.filter fun x => PowerSeries.coeff n (∏ t, F.delaySeries (row t) (x t)) ≠ 0

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDelay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Delay dilation in a Vandermonde basis

Evaluate the polynomial transfer numerator at distinct scalar delays. In the
monomial basis on the time slots, truncate the walks just before degree d.
All tails factor through the same s states. Clearing the denominator before
evaluation keeps the family polynomial when the delays coalesce at one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I O : Type} {s : ℕ} (F : Feedback K I O s)

def delayNumerator (z : K) : Matrix O I K :=
  (F.transferDenom.eval 1)⁻¹ • F.transferNumer.map (evalRingHom z)

def delayWeight (z : K) := (F.transferDenom.eval 1)⁻¹ * F.transferDenom.eval z

def delayState (z : K) :=
  (F.transferDenom.eval 1)⁻¹ • (F.readState * (1 - z • F.stateMatrix).adjugate)

def walkCoeff (k : ℕ) : Matrix O I K :=
  fun o i => PowerSeries.coeff k (F.delaySeries o i)

variable {d : ℕ} (t : Fin d → K)

def delayLeft (o : O) : Matrix (Fin d) (Fin s) K :=
  fun a k => (t a)^d * delayState F (t a) o k

def delayRight (d : ℕ) (i : I) : Matrix (Fin s) (Fin d) K :=
  fun k j => (F.stateMatrix ^ (d - 1 - j.val) * F.inputMatrix) k i

def delayShort (o : O) (i : I) : Matrix (Fin d) (Fin d) K :=
  fun a j => (delayWeight F (t a) •
    (∑ k ∈ Finset.range (d - 1 - j.val + 1), (t a)^k • walkCoeff F k)) o i * (t a)^j.val

variable [Fintype I]

def walkInputs (d : ℕ) (o : O) : Finset I :=
  (Finset.range d).biUnion fun k =>
    (F.outputSupport k (fun _ : Fin 1 => o)).image (fun x => x 0)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_KroneckerRank
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Kronecker


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedRepetition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repetition of a joint geometric border point -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker
noncomputable section

variable {K : Type*} [Field K] {I O : Type} [Fintype O] [Fintype I]

def repeatTime {R : Type*} [Zero R] (d : ℕ) (A : Matrix O I R) :=
  Matrix.blockDiagonal (fun _ : Fin d => A)

def repeatSupportBudget (h d : ℕ) (t : ℝ) :=
  ((h:ℝ)*d) * ((d:ℝ) * 2^d * d) + t*d

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedAugment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from repeated joint errors to the list of inputs and outputs -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I R C : Type} [Fintype I] [Fintype R] [Fintype C]

variable [DecidableEq I]

variable {n J : ℕ}

def timeRows (n J d : ℕ) :
    (Fin n × Fin (J*d)) ≃ ((Fin n × Fin J) × Fin d) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm

def timeCols (n J d : ℕ) :
    ((Fin n ⊕ Fin n) × Fin (J*d)) ≃
      (((Fin n × Fin J) × Fin d) ⊕ ((Fin n × Fin J) × Fin d)) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (timeRows n J d) (timeRows n J d))

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDelayBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single choice of delay length and error fractions for every batch size -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

def batchDelays (l : ℝ) := ⌊l / 64⌋₊

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelContraction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local maps controlled by an existing basis index

At each occupied site, retain the old basis index and act on every auxiliary
leg in its fiber using a matrix selected by that index.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor.Raw

variable {H J : Type} {K : Type*} [Fintype H] [Fintype J] [CommSemiring K]

/-- Apply the auxiliary matrices, retaining the controlling coordinate. -/
def controlledContraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ z, U.coeff z * ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) (z h)

/-- Retain the old labels and apply local matrices to a common auxiliary label. -/
def controlledDiagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ l, ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) l

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelTensor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Appending a shared basis label

The extra index at its receiving site is given by the fiber of a one-element
placement. This keeps the original tensor format visible even when two
designated sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

/-- Append at `s` the specified label of each old coefficient. -/
def appendLabel (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({_u : Unit // s = i} → D)
  finiteLeg _ := inferInstance
  coeff x := if (x s).2 ⟨(), rfl⟩ = label (fun i => (x i).1)
    then T.coeff (fun i => (x i).1) else 0

/-- The output of the copying degeneration: an independent equal pair of
labels at the first two sites, with a copy of the old label at the third. -/
def copyOutput (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ} (hA : T.Leg (σ 0) → Fin q) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({r : Fin 3 // σ r = i} → Fin q)
  finiteLeg _ := inferInstance
  coeff x := T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0, rfl⟩ = (x (σ 1)).2 ⟨1, rfl⟩ ∧
        (x (σ 2)).2 ⟨2, rfl⟩ = hA (x (σ 0)).1 then 1 else 0)

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Increment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Intersecting submodularity of diagonal prices

The proof of Lemma `lem:submod` in the manuscript uses two integer weight
specializations to obtain a one-site inequality. We verify the weights on
their specified supports and the telescoping argument for finite sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)



end Increments

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_InterpolationSupport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer support of the coefficient extraction

For the proof of intersecting submodularity, `k` indexes the sites of the
intersection other than its first site. At the first site the labels are `h`
and `a`, the other labels are `v`, and the newly adjoined site has label `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {q k : ℕ}


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SourceRestrictions
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coefficient maps for the common-label restriction

The diagonal on the original sites supplies `h`. Of these sites, `k + 1`
also receive a leg of an auxiliary diagonal, and `m` sites carry only `h`.
The final leg of the auxiliary diagonal supplies the new site with `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks





end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_DiagonalRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degenerating to the product of independent diagonals

In the coordinate format for the increment lemma, the old label `h` is
copied to the new site and an independent label `a` is shared among the
intersection sites. The construction works over every infinite field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section


end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelOutput
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the output of label copying

The free equal pair of labels forms a wire. The third label augments the old
tensor at its receiving site. Separating the marked factors in each fiber
gives this factorization even when several marked sites agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

def copyLegEquiv {D : Type} (σ : Fin 3 → I) (i : I) :
    ({t : Fin 3 // σ t = i} → D) ≃
      ({_u : Unit // σ 2 = i} → D) × ({r : Fin 2 // ![σ 0, σ 1] r = i} → D) where
  toFun x := (fun u => x ⟨2, u.property⟩, fun r =>
    x ⟨r.val.castSucc, (show σ r.val.castSucc = ![σ 0, σ 1] r.val by
      obtain ⟨k,hk⟩ := r
      fin_cases k <;> rfl).trans r.property⟩)
  invFun y t := by
    obtain ⟨k,hk⟩ := t
    by_cases h₀ : k = 0
    · exact y.2 ⟨0, h₀ ▸ hk⟩
    by_cases h₁ : k = 1
    · exact y.2 ⟨1, h₁ ▸ hk⟩
    have h₂ : k = 2 := by omega
    exact y.1 ⟨(), h₂ ▸ hk⟩
  left_inv x := by
    funext ⟨k,hk⟩
    fin_cases k <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext u
      rfl
    · funext ⟨k,hk⟩
      fin_cases k <;> rfl

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RawPriceTransport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport and collapse for an actual spectral point

A move of one index uses one wire of the appropriate dimension. Adding such
moves gives the transport inequality for any two placements in the finite
site set. Moving indices across wires of price zero preserves the price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)


end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ClassComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict comparison on the nonzero tensor classes

The ground-field comparison theorem is isolated as `StrictSpectralComparison`.
From a restriction to a sum of classes we extract local images in the target's
own format. Distributing powers over the direct sum and retaining its nonzero
images gives the expanded comparison used by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]



variable {I K}





end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ConcreteSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]



end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_StretchClassPrice
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]




end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Prices
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]


end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelPower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a coefficient label in a tensor power

Grouping the powers of a tensor with a copied label gives the same restriction
class as copying the entire label word after grouping.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.Raw

open scoped Classical

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

def wordCopyEquiv {A B D E : Type} {m : ℕ} (e : (Fin m → D) ≃ E) :
    (Fin m → A × (B → D)) ≃ (Fin m → A) × (B → E) where
  toFun x := (fun j => (x j).1, fun u => e (fun j => (x j).2 u))
  invFun x := fun j => (x.1 j, fun u => e.symm (x.2 u) j)
  left_inv x := by simp
  right_inv x := by simp

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ComparisonPreorder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]



variable [IsOrderedAddMonoid S]


variable [IsOrderedMonoid S]


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

/- q556: OpenAI imports `brouwer_fixed_point` from the foreign package fixed-point-theorems.
Here it is derived from the published `AGT.brouwer_fixed_point` (prove2.me 1b8811e5, Proved);
the import of that statement is added by a port patch. -/


end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Compact convex spaces of normalized additive states

These are the closed linear constraints in Appendix A. The nonemptiness of
this state space, and its instantiation by the tensor restriction semiring,
are separate statements.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]


end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Multiplicative states obtained by normalizing translates of additive states. -/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]




end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real solution have a
nonnegative rational solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation



end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Extending a finite coordinate functional

A linear functional on a finite coordinate set determines a state on the
whole index type by evaluating coordinate indicators. Its value on any
finitely supported integral vector depends only on those finite coordinates.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation



end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Finite obstructions to normalized additive states

The state equations are homogeneous integer inequalities, except for the
normalization at the unit. Their finite certificates are interpreted in the
additive group completion, preserving catalysts in the original semiring.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]








end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ScalarExtensionSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting spectral points along scalar extension

Scalar extension applies the field homomorphism to every coefficient and every
local restricting matrix. It therefore induces an order-preserving semiring
homomorphism on tensor classes. A normalized spectral point over an extension
field restricts to a normalized spectral point on the ground tensors, with
simultaneous agreement on all their evaluations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [CommSemiring K] [CommSemiring L]




variable [Nonempty I]






end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_Tensor_ComplexTensorBatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z U V W : Type*} [CommSemiring K]


end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_Tensor_ComplexMatrixTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K A B C D E F : Type*} [CommSemiring K]


end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rectangular matrix multiplication over a field

We use the finite coefficient tensors and Kronecker powers from the matrix
multiplication library. The dimensions are the shared wire sizes, in the
paper's order `12, 23, 31`. The first site's coordinates are consequently
indexed by `Fin n31 × Fin n12`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators

section


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RestrictionProfiles
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]





end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPFormat
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three wires and the progression support

The three edges carry the labels `i`, `j`, and `k`. At each site the two
incident labels form a local basis index. On arithmetic-progression support
those indices determine the entire term.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks



end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPDegeneration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical


end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MaskDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]




end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]







variable [Nonempty I]


end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPDiagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The diagonal inside the arithmetic-progression tensor

The triples `(2s, s+t, 2t)` for `s,t < r` are arithmetic progressions in
`Fin (2*r)`. At each of the three sites the incident pair determines both
parameters. Selecting those local pairs therefore leaves an independent
common label of size `r²`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor




end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralPoint
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral evaluation and tensor rank

We record the properties of a normalized spectral point needed for a rank lower
bound. All local maps act on actual three-site coefficient tensors. The
comparison with asymptotic rank follows by applying the exact rank comparison
to every positive tensor power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_WireProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication as a product of wires

Each shared wire is an identity matrix at its two endpoints and has a
one-dimensional slot at the remaining site. After grouping the two nontrivial
legs at each site in cyclic order, the three wires give the coefficient tensor
of rectangular matrix multiplication.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section







end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteRankFunctional
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating three-site tensors at a finite-site spectral point

The site-indexed coefficient convention and the curried convention used by
matrix multiplication describe the same three-index arrays. In particular,
their products, diagonals, and three local restricting maps agree after
relabeling coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal
noncomputable section



variable {F : Type*} [CommSemiring F] {X Y Z U V W : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]







end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteWireClasses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three-site wire classes as partial diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical




end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PlaneCopying
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a common basis label in the spectral plane

A label present on two legs can be appended at a third site at a cost bounded
by half the extra path length times the logarithm of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K : Type*} [Field K]

/-- The common-label copying law of Theorem `geo:spectrum`, on arbitrary finite lists
of sites, including repeated positions. -/
def PlaneCopying (P : SpectralPlacementPrices K Plane) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K) (x : I → Plane) (σ : Fin 3 → I)
    {q : ℕ} (_hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q),
    (∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1))) →
    P.price (T.appendLabel (σ 2) (Fin q) (fun z ↦ hA (z (σ 0)))) x ≤ P.price T x +
      ((dist (x (σ 0)) (x (σ 2)) + dist (x (σ 1)) (x (σ 2)) - dist (x (σ 0)) (x (σ 1))) / 2) *
        Real.logb 2 q

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four-leg tensor of a weighted swap

The extra basis coordinate at the center records the pair of output
labels. When these two labels have been copied there, a single local
functional changes all nonzero swap weights to one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} {K : Type*} [Field K] [Fintype G]

/-- The four-leg coefficient of a weighted swap, with the weight indexed by
the pair of output labels as in the two-phase construction. -/
def weightedSwapEntry (w : G × G → K) (i j i' j' : G) : K :=
  if i = j' ∧ j = i' then w (i',j') else 0

/-- The corresponding two-register operator matrix. -/
def weightedSwapMatrix (w : G × G → K) : Matrix (G × G) (G × G) K :=
  fun y x ↦ weightedSwapEntry w x.1 x.2 y.1 y.2

/-- The four-site tensor of the weighted swap. -/
def swapRaw (w : G × G → K) : Raw (Fin 4) K := operatorRaw (weightedSwapMatrix w)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price of the unweighted swap

The swap of two independent registers is the product of identity wires from
the first input to the second output and from the second input to the first
output. Its price therefore counts these two distances with the logarithm of
the register dimension as their common weight.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {G : Type} [Fintype G]

def leftWireLeg {I : Type} {A B : Finset I} {i : I} (ha : i ∈ A) (hb : i ∉ B) :
    G ≃ MaskLeg A G i × MaskLeg B G i where
  toFun g := (fun _ ↦ g, fun h ↦ (hb h).elim)
  invFun z := z.1 ha
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun h ↦ (hb h).elim)

def rightWireLeg {I : Type} {A B : Finset I} {i : I} (ha : i ∉ A) (hb : i ∈ B) :
    G ≃ MaskLeg A G i × MaskLeg B G i where
  toFun g := (fun h ↦ (ha h).elim, fun _ ↦ g)
  invFun z := z.2 hb
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun h ↦ (ha h).elim) rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapReweight
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reweighting two copied swap labels at a common site -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I G : Type} {K : Type*} [Field K] [Fintype I] [Fintype G]

/-- A tensor with one extra label at an extra site. -/
def withCentralLabel (A : I → Type) [∀ i, Fintype (A i)] (C : Type) [Fintype C]
    (coeff : C → (∀ i, A i) → K) : Raw (Option I) K where
  Leg := fun i ↦ i.elim C A
  finiteLeg := fun i ↦ by
    cases i with
    | none => exact inferInstanceAs (Fintype C)
    | some i => exact inferInstanceAs (Fintype (A i))
  coeff b := coeff (b none) (fun i ↦ b (some i))

/-- Both output labels have been copied to the central site. -/
def copiedSwapRaw (w : G × G → K) : Raw (Option (Fin 4)) K :=
  withCentralLabel (phaseLeg G G) (G × G) fun j z ↦
    if j = (z 2, z 3) then (swapRaw w).coeff z else 0

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CopySwapCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates of the two successive label copies on a weighted swap -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} [Fintype G] {K : Type*} [Field K]

/-- Encode the fourth coordinate of the original swap. -/
def thirdSwapLabel (w : G × G → K) (b : ((swapRaw w).group some).Leg (some 3)) :
    Fin (Fintype.card G) := Fintype.equivFin G (b ⟨3,rfl⟩)

/-- Copy the fourth coordinate to the center. -/
def firstSwapCopy (w : G × G → K) : Raw (Option (Fin 4)) K :=
  ((swapRaw w).group some).appendLabel none (Fin (Fintype.card G))
    (fun x ↦ thirdSwapLabel w (x (some 3)))

/-- Encode the third coordinate of the original swap after the first copy. -/
def secondSwapLabel (w : G × G → K) (b : (firstSwapCopy w).Leg (some 2)) :
    Fin (Fintype.card G) := Fintype.equivFin G (b.1 ⟨2,rfl⟩)

/-- Copy the third coordinate to the same center. -/
def secondSwapCopy (w : G × G → K) : Raw (Option (Fin 4)) K :=
  (firstSwapCopy w).appendLabel none (Fin (Fintype.card G))
    (fun x ↦ secondSwapLabel w (x (some 2)))

def swapCopyLegEquiv (w : G × G → K) (i : Option (Fin 4)) :
    (secondSwapCopy w).Leg i ≃ (copiedSwapRaw w).Leg i := by
  cases i with
  | none =>
    exact {
      toFun := fun b ↦ ((Fintype.equivFin G).symm (b.2 ⟨(),rfl⟩),
        (Fintype.equivFin G).symm (b.1.2 ⟨(),rfl⟩))
      invFun := fun p ↦ ((fun t ↦ (nomatch t.property), fun _ ↦ Fintype.equivFin G p.2),
        fun _ ↦ Fintype.equivFin G p.1)
      left_inv := by
        rintro ⟨⟨a,b⟩,c⟩
        apply Prod.ext
        · apply Prod.ext
          · funext t
            exact nomatch t.property
          · funext ⟨⟨⟩,_⟩
            exact (Fintype.equivFin G).apply_symm_apply _
        · funext ⟨⟨⟩,_⟩
          exact (Fintype.equivFin G).apply_symm_apply _
      right_inv := by
        rintro ⟨p,q⟩
        exact Prod.ext ((Fintype.equivFin G).symm_apply_apply p)
          ((Fintype.equivFin G).symm_apply_apply q) }
  | some i =>
    exact {
      toFun := fun b ↦ b.1.1 ⟨i,rfl⟩
      invFun := fun a ↦ ((fun t ↦ (Option.some.inj t.property).symm ▸ a,
        fun t ↦ (nomatch t.property)), fun t ↦ (nomatch t.property))
      left_inv := by
        rintro ⟨⟨a,b⟩,c⟩
        apply Prod.ext
        · apply Prod.ext
          · funext ⟨k,hk⟩
            cases Option.some.inj hk
            rfl
          · funext t
            exact nomatch t.property
        · funext t
          exact nomatch t.property
      right_inv := fun _ ↦ rfl }

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseCommonLabels
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of a phase from two shared triangle labels

The fifth site receives both labels and evaluates the coefficient `M x y`.
The four terminal maps keep the two prescribed copies of each label. Grouping
permits the center to coincide with any terminal.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

def rowTriangle : Fin 3 ↪ Fin 5 := ⟨![0, 2, 4], by decide⟩
def colTriangle : Fin 3 ↪ Fin 5 := ⟨![1, 3, 4], by decide⟩
def rows : Finset (Fin 5) := {0, 2, 4}
def cols : Finset (Fin 5) := {1, 3, 4}
abbrev PairLeg (O I : Type) (j : Fin 5) := MaskLeg rows O j × MaskLeg cols I j
instance pairLegFintype {O I : Type} [Fintype O] [Fintype I] (j : Fin 5) :
    Fintype (PairLeg O I j) := Fintype.ofFinite _
def pairTerm {O I : Type} (p : O × I) (j : Fin 5) : PairLeg O I j :=
  (fun _ ↦ p.1, fun _ ↦ p.2)
def five {B : Fin 5 → Sort*} (v₀ : B 0) (v₁ : B 1) (v₂ : B 2) (v₃ : B 3) (v₄ : B 4) : ∀ i, B i :=
  Fin.cases v₀ (Fin.cases v₁ (Fin.cases v₂ (Fin.cases v₃ (Fin.cases v₄ (fun i ↦ i.elim0)))))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Force
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First-phase forces of a weighted swap

Positions and forces are ordered by input labels `A,B` and output labels
`A',B'`. A normalized force has been divided by the common leg capacity
`m = log₂ N`. The saturation and disk arguments use only real Euclidean
geometry and the two force properties of grouped, contracted tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A force gives a linear lower bound on the price at every placement. -/
def IsNormalizedForce (m : ℝ) (price : (Fin 4 → E) → ℝ) (g : Fin 4 → E) : Prop :=
  ∀ x, m * (∑ i, ⟪g i, x i⟫_ℝ) ≤ price x

/-- The normalized rank-disk condition on the partial sums `0,u,v` of
the forces in a three-site grouping. -/
def InDiameterOneDisk (u v : E) : Prop :=
  ∃ c : E, ‖c‖ ≤ 1 / 2 ∧ ‖u - c‖ ≤ 1 / 2 ∧ ‖v - c‖ ≤ 1 / 2

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ForceSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Attainment and linear representation of spectral forces -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Submodule

/-- Joint convexity and positive homogeneity of a tensor price in its placements,
written in the equivalent sublinear form used to construct its forces. -/
structure SublinearPrice {V : Type*} [AddCommGroup V] [Module ℝ V] (h : V → ℝ) : Prop where
  hom : ∀ t : ℝ, 0 ≤ t → ∀ x, h (t • x) = t * h x
  add_le : ∀ x y, h (x + y) ≤ h x + h y

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ForceLift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting a force through a two-phase contraction

Hahn–Banach extends the boundary force from pairs of placements agreeing
on both internal wires. Testing the extended functional on one phase at a
time gives forces for both phases, and testing on glued legs gives cancellation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Placement (E : Type*) := Fin 4 → E

def glued (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (Placement E × Placement E) where
  carrier := {x | x.1 2 = x.2 0 ∧ x.1 3 = x.2 1}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun hx hy ↦ ⟨congrArg₂ (· + ·) hx.1 hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
  smul_mem' := fun t _ hx ↦ ⟨congrArg (t • ·) hx.1, congrArg (t • ·) hx.2⟩

def boundary (x : Placement E × Placement E) : Placement E :=
  ![x.1 0, x.1 1, x.2 2, x.2 3]

def boundaryLinear (m : ℝ) (g : Fin 4 → E) :
    (Placement E × Placement E) →ₗ[ℝ] ℝ where
  toFun x := m * (∑ i, ⟪g i, boundary x i⟫_ℝ)
  map_add' x y := by simp [boundary, Fin.sum_univ_four, inner_add_right] <;> ring
  map_smul' t x := by simp [boundary, Fin.sum_univ_four, real_inner_smul_right] <;> ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseKernel
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The kernel of a two-phase construction

The rows index the output registers and the columns index the input registers.
Expanding the two intermediate pairs of labels gives the contraction used
in the first-phase price estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical Kronecker

variable {G K : Type*} [Fintype G] [Field K]

/-- The kernel of the circuit with first phase `H`, second phase `D`, and
three successive pairs of local maps. -/
def twoPhaseKernel (H D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) : Matrix (G × G) (G × G) K :=
  (A₂ ⊗ₖ B₂) * phaseWidthZero D * (A₁ ⊗ₖ B₁) * phaseWidthZero H * (A₀ ⊗ₖ B₀)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local contraction of two controlled phases

The six sites carry the four outer legs and the two internal register wires.
At an internal site the local functional pairs the output of the first
phase with the input of the second through the intermediate basis change.
At an outer site it applies the given input or output matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical BigOperators

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- Sites in the concatenation are input, intermediate, and output pairs. -/
def phaseInputSites : Fin 4 → Fin 6 := ![0,1,2,3]
def phaseOutputSites : Fin 4 → Fin 6 := ![2,3,4,5]
def phaseBoundarySites : Fin 4 → Fin 6 := ![0,1,4,5]

variable {K : Type*} [Field K] {G : Type} [Fintype G]

abbrev Full (G : Type) := (i : Fin 4) → phaseLeg G G i

def fullEquiv (G : Type) : Full G ≃ (G × G) × (G × G) where
  toFun z := ((z 0,z 1),(z 2,z 3))
  invFun z := phaseCoordinates z.1.1 z.1.2 z.2.1 z.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

abbrev matching (p : G × G) : Full G := phaseCoordinates p.1 p.2 p.1 p.2

abbrev GroupLeg (G : Type) (s : Fin 4 → Fin 6) (j : Fin 6) :=
  (t : {i // s i = j}) → phaseLeg G G t.1

def localContraction (A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (j : Fin 6) :
    GroupLeg G phaseBoundarySites j →
      GroupLeg G phaseInputSites j × GroupLeg G phaseOutputSites j → K := by
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0))))))
  · exact fun x t ↦ A₀ (t.1 ⟨0,rfl⟩) (x ⟨0,rfl⟩)
  · exact fun x t ↦ B₀ (t.1 ⟨1,rfl⟩) (x ⟨1,rfl⟩)
  · exact fun _ t ↦ A₁ (t.2 ⟨0,rfl⟩) (t.1 ⟨2,rfl⟩)
  · exact fun _ t ↦ B₁ (t.2 ⟨1,rfl⟩) (t.1 ⟨3,rfl⟩)
  · exact fun x t ↦ A₂ (x ⟨2,rfl⟩) (t.2 ⟨2,rfl⟩)
  · exact fun x t ↦ B₂ (x ⟨3,rfl⟩) (t.2 ⟨3,rfl⟩)

def pairGrouping {I J : Type} [Fintype I] [Fintype J] (σ τ : I → J)
    (T U : Raw.{0} I K) :
    ((∀ i, T.Leg i) × (∀ i, U.Leg i)) ≃
      (∀ j, ((T.group σ).mul (U.group τ)).Leg j) :=
  ((groupIndexEquiv σ T.Leg).prodCongr (groupIndexEquiv τ U.Leg)).trans
    (Equiv.arrowProdEquivProdArrow J (T.group σ).Leg (U.group τ).Leg).symm

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterSaturation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The character-table price on every rectangle

This section applies the spectral plane and copying hypotheses of the
manuscript to the actual full Fourier matrix over the input field. All
aspect ratios, including collapsed sides, are allowed.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

/-- The additional geometric properties of the planar prices in the
spectral-plane and copying theorem. -/
structure FourierPlaneLaws {K : Type*} [Field K] (P : SpectralPlacementPrices K Plane) : Prop where
  sublinear : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), SublinearPrice (P.price T)
  flat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI



section

section

/-!
Finite complexes are standard barycentric realizations of finite abstract
simplicial complexes. Area-counted elementary edge homotopies encode the
usual triangular disk diagrams, allowing spurs and collapsed edges. Null edge
loops (equivalently closed lifts to the universal cover) are those admitting
such a disk, without any area bound. Asphericity is vanishing of all higher
homotopy groups of this finite polyhedron. The CAT conditions use the standard
squared-distance / hyperbolic-cosh comparison formulations.
-/

noncomputable section
open scoped Topology ContinuousMap

namespace HyperbolicObstruction



universe u


end HyperbolicObstruction


end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_CATZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]


end CATZero
end HyperbolicObstruction

end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.Perceptron_Cascade_PoissonWeightedTotal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ556.Perceptron_Cascade_WeightedTotalBiasedLaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial
open scoped ContDiff


end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ556.Perceptron_Variational_FocusedShapeProbability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy



end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PlacementConvexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_EuclideanPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_WidthPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_LocalPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_FlatPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SegmentAdditivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a segment to a polytope

The homogeneous-flat part of the flat diagonal law glues together translated
vertex lists along the direction of a segment. Intersecting submodularity
controls the price of every successive translate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]


end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MinkowskiSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian smoothing of the absolute projections in the triangle-density argument -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section


open scoped RealInnerProductSpace

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MinkowskiDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From triangle support density to the homogeneous flat diagonal law

Subtracting Gaussian mean width from the price leaves a function unchanged by
addition of triangles. Every linear combination of triangle support functions is
the difference of support functions of two finite Minkowski sums of triangles.
The Lipschitz bound in the support norm then determines the price on every
polytope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementFormat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Site coordinates for the one-site increment

The first summand of `IncrementSite` indexes the intersection `I`. The second
indexes the added site (`none`) and the sites of `A ∖ I` (`some j`).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks








end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of the product of common-label diagonals

The two input diagonals have independent labels `h : Fin q` and `l : Fin L`.
Their tensor product at the specified sites is a sum of pure coordinate
tensors indexed by `(h,l)`. We expand the local coefficient maps of the
increment proof into a many-site tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {F : Type*} [Field F]



end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementMasks
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the source and target of the common-label degeneration

In the ambient site set the three masks are the intersection `I`, the old
sites `A`, and `I ∪ {z}`. The fourth mask, `A ∪ {z}`, is the full site set.
The two independent labels in each basis presentation give the product of
the corresponding partially supported diagonal classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor









end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IntersectingSubmodularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]


end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralFlatLaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)


end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_RectangleWidth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common diagonal price of the four rectangle corners

The corner set is the Minkowski sum of its two centered axial segments.
Mean width is additive on that sum and agrees with length on each segment.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Pointwise

local instance rectangleWidthDecidableEq : DecidableEq Plane := Classical.decEq _

def xy (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedLargeOrders
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint geometric-border lower bound in the large-order range -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks
noncomputable section

universe u v

def batchRankFraction : ℝ := (2:ℝ)^(-(100:ℤ)) / 400

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_DirectionalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sublinear prices at the origin of the plane

Joint convexity gives a finite right derivative on every line through the
common origin. The derivatives are positively homogeneous and obey the
same convex interpolation inequalities as the original price.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Set OAI.LinearAlgebra.SpectralBooks
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The price in the tangent plane, evaluated on a placement direction. -/
noncomputable def directionalPrice (f : V → ℝ) (x : V) : ℝ :=
  limUnder (𝓝[>] 0) (fun h : ℝ ↦ f (h • x) / h)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceLimit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint limits of placement prices in a pointed rescaling

The transport bound for the price of a placed tensor controls its rescaled
value by the sum of the rescaled distances of the indices to a single site.
Thus one ultrafilter can be used for every placement and every tensor. The
transport bound and the zero price of a collapsed placement pass to the limit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction








end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceBlowup
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral prices on metric blowups

All placed tensors on all finite site sets use one ultrafilter. A finite
placement of distinct sites stays injective eventually, so compactness of the
normalized spectrum in its original tensor semiring supplies its limiting
spectral point. The completed CAT(0) tangent cone is such a blowup.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction SiteTensor

variable {K X Y L : Type*} [Field K] [PseudoMetricSpace X] [MetricSpace Y]



end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_TangentPlane
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneously homogeneous spectral prices on a Euclidean plane

All tensors, basis dimensions and site configurations use one blowup based
at the origin, with scale `1/(n+1)`. Convexity in the placements identifies
each of these ultralimits with an ordinary one-sided directional derivative.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Filter Set
open scoped Topology

noncomputable section

variable {K E : Type*} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distances are rescaled by `n+1` in the blowup at the origin. -/
def tangentPlaneScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem tangentPlaneScale_pos (n : ℕ) : 0 < tangentPlaneScale n := by
  unfold tangentPlaneScale
  positivity

theorem rescaled_dist_tendsto (p q : E) :
    Tendsto (fun n : ℕ ↦ dist (tangentPlaneScale n • p) (tangentPlaneScale n • q) /
      tangentPlaneScale n) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (dist p q)) := by
  apply tendsto_const_nhds.congr
  intro n
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (tangentPlaneScale_pos n)]
  field_simp [(tangentPlaneScale_pos n).ne']

/-- Spectral placement on the same normed space, obtained by blowing up the
original price assignment at the origin along a single ultrafilter. -/
def tangentPlane (P : SpectralPlacementPrices K E) : SpectralPlacementPrices K E :=
  P.blowup (Ultrafilter.of atTop) tangentPlaneScale tangentPlaneScale_pos
    (fun n p ↦ tangentPlaneScale n • p) 0 rescaled_dist_tendsto

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_BookFlat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distances to the base of the Euclidean tangent hull

If an apex has the distances of a Euclidean model point to an entire flat in
a CAT(0) space, the same is true along every ruling from the apex to the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The squared distance to a point along an affine segment in a real inner product space. -/
theorem euclidean_dist_lineMap_sq (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_BlockDiagRank
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ranks of matrices with two independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks



end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteFlattening
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix flattenings of finite-party coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped BigOperators Classical

namespace Crossing

variable {I : Type*} (s : I → Prop) [DecidablePred s]




variable {K : Type*} [Field K] [Fintype I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]


end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteFlatteningOperations
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additivity of bipartite flattening rank

Rows and columns of a tensor direct sum have tags at each site. Across a proper
cut the two homogeneous tags on each side select a block diagonal submatrix.
All remaining rows and columns vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

noncomputable section

section


namespace SiteTensor




variable {I K : Type*} {A B : I → Type*}
variable (s : I → Prop) [DecidablePred s] [Fintype I] [Field K]
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

open Crossing


namespace Raw

universe v



end Raw

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteFlatteningProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplicativity of matrix rank across a cut of tensor sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical Kronecker
noncomputable section

namespace SiteTensor

open Crossing

variable {I K : Type*} (s : I → Prop) [DecidablePred s]
  {A B : I → Type*}



end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CutSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral points from proper bipartitions of the sites

The flattening rank depends only on the mutual-restriction class. Each proper
bipartition gives a normalized spectral point over any field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal Classical

noncomputable section

namespace SiteTensor

universe v u w

open Crossing

variable {I : Type u} (s : I → Prop) [DecidablePred s] [Fintype I] (K : Type w) [Field K]




variable [Nonempty I] [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]



end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GeodesicExtensionTower
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterating finite midpoint extensions of spectral spaces

Starting from one-point extensions preserving all old prices, insert
midpoints for every pair of sites in a finite configuration. Iterating
these finite enlargements gives a countable system of spectral spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]


attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_OldSiteEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adjoining an unoccupied tensor site

The new leg has a single basis vector, so adjoining it preserves old
restrictions, products and nonvanishing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor

universe v u w
variable {I : Type u} {K : Type w}

namespace Raw




variable [Fintype I] [CommSemiring K]




end Raw

variable [Fintype I] [CommSemiring K]





section Field

variable {I : Type u} {K : Type w} [Fintype I] [Nonempty I] [Field K]




end Field

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IntervalPlacement
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wire generators for inserting an interval point -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]



end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_MetricHexagon
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section


noncomputable section


noncomputable section

noncomputable section


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]


end MetricScale


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_MetricProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal

noncomputable section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)


end MetricLimit
end HyperbolicObstruction

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PrivateProducts
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Private products in the proof of doubling

We keep a coefficient tensor in its actual private format. Multiplication
pairs the local indices on its occupied side and leaves one-dimensional
slots everywhere else. This identifies the private classes with additive
submonoids of the nonzero tensor products on all sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open Foundation
open scoped Classical BigOperators

variable (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O]


attribute [instance] PrivateData.finiteCenter PrivateData.finiteLeg

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GridPriceRealization
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing the selected grid prices as metric spaces

Every selected grid price is realized on a finite metric spectral space over
the same field. A CAT(0) extension preserving all its prices then gives the
spaces and the two grids in the book construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction
section
open SiteTensor

variable {F : Type*} [Field F]

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- d13f23b provides `Nontrivial (α ⊕ β)`; our Mathlib does not. -/
instance instNontrivialSumQ556_p0 {α β : Type*} [Nonempty α] [Nonempty β] :
    Nontrivial (α ⊕ β) :=
  ⟨⟨Sum.inl (Classical.arbitrary α), Sum.inr (Classical.arbitrary β), Sum.inl_ne_inr⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GridCubeExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The geometric hypotheses for opening two cubes

A finite midpoint extension suffices for the complete geodesic enlargement.
When all complete geodesic spectral spaces are CAT(0), this gives the two
charts, and joint convexity gives the flat-law hypothesis of the construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction
section

/-- Real inner product spaces satisfy the squared-distance CAT(0) comparison with equality. -/
theorem innerProductSpace_catZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : CATZero E := by
  intro a b
  refine ⟨AffineMap.lineMap a b, ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, fun z t ht ↦ ?_⟩
  · rw [dist_lineMap_lineMap, Real.dist_eq]
  · rw [dist_comm z, euclidean_dist_lineMap_sq a b z ht, dist_comm a z, dist_comm b z]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedTheorem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Theorem 1.1 of *Batched Fourier transforms and the geometry of linear networks*

For large orders, delay dilation turns a joint border point into a repeated
list of inputs and outputs with one global rank budget and one global support
budget. The spectral plane over the algebraic closure rules out this list
when the state count is too small. A two-minor argument covers the remaining
orders. The cutoff is fixed before choosing the field, order or batch size.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- Lower estimate in the joint geometric border. The budgets apply to the entire
`Jn`-by-`Jn` array. Entries in off-diagonal blocks count in the same support budget. -/
def RobustBatchFourierLower : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n → ∀ S : ℕ,
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb 2 n)
      JointErrorBorderAtMost (batchMatrix B) S (β * h) (η * h * (2 : ℝ) ^ (l / 8)) →
      c * h * l ≤ S

end FiniteFourier
end LinearAlgebra
end OAI
end


