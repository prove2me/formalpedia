-- Prove2me | Definitions.hex_0e.hex_6c.Def_OAIQ540NAGB000
-- name    : OAIQ540NAGB000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T09:56:48.519177+00:00
-- url     : https://prove2.me/theorems/0e6c01fb-0533-5964-b044-4959557cadab
-- title:
--   Definitions bundle OAIQ540NAGB000 of the split of OpenAI, Nagata's conjecture for plane curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Nagata.nagata_conjecture_coordinates` and `OAI.Nagata.nagata_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Nagata's conjecture for plane curves*, OpenAI Math Release, September 23, 2026, result family 39, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 925 declarations of OpenAI's Lean: 390 definitions, 2 inductive types or structures, 23 instances and 510 theorems. The definitions and types are `OAI.Nagata.AffineMultiplicity.PointLocalRing`, `OAI.Nagata.AffineMultiplicity.localOrderAtLeast`, `OAI.Nagata.AffineMultiplicity.residueEval`, `OAI.Nagata.CoefficientSpaces.ambientNormalScalar`, `OAI.Nagata.CoefficientSpaces.coefficientSpace`, `OAI.Nagata.CoefficientSpaces.logarithmicPoints`, `OAI.Nagata.CoefficientSpaces.markedNormalBase`, `OAI.Nagata.CoefficientSpaces.markedNormalFibre`, `OAI.Nagata.CoefficientSpaces.multiplyPower`, `OAI.Nagata.CoefficientSpaces.multiplySection`, `OAI.Nagata.CoefficientSpaces.nineThetaSection`, `OAI.Nagata.CoefficientSpaces.normalMinusMarkedMultiplier`, `OAI.Nagata.CoefficientSpaces.polynomialSections`, `OAI.Nagata.CoefficientSpaces.scalarExpression`, `OAI.Nagata.CoefficientSpaces.sectionNonzeroLocus`, `OAI.Nagata.ExponentEnclosure.enclosingPolygon`, `OAI.Nagata.ExponentEnclosure.exponentPolygon`, `OAI.Nagata.ExponentEnclosure.positivePart`, `OAI.Nagata.ExponentEnclosure.rawExponent`, `OAI.Nagata.FiberCoordinateChange.fibreChart`, `OAI.Nagata.FiniteExponents.Column`, `OAI.Nagata.FiniteExponents.commonDegree`, `OAI.Nagata.FiniteExponents.exponentSet`, `OAI.Nagata.FiniteExponents.firstLower`, `OAI.Nagata.FiniteExponents.liftRow`, `OAI.Nagata.FiniteExponents.openIntegerInterval`, `OAI.Nagata.FiniteExponents.secondLower`, `OAI.Nagata.FiniteExponents.sourceDegree`, `OAI.Nagata.ProjectiveGeometry.ChartLocalRing`, `OAI.Nagata.ProjectiveGeometry.ConfigurationChart`, `OAI.Nagata.ProjectiveGeometry.InConfigurationChart`, `OAI.Nagata.ProjectiveGeometry.affineLinePoint`, `OAI.Nagata.ProjectiveGeometry.affineLineVector`, `OAI.Nagata.ProjectiveGeometry.affinePlanePoint`, `OAI.Nagata.ProjectiveGeometry.affinePlaneVector`, `OAI.Nagata.ProjectiveGeometry.chartCoordinates₂`, `OAI.Nagata.ProjectiveGeometry.chartDehomogenize₂`, `OAI.Nagata.ProjectiveGeometry.chartIndexEquiv`, `OAI.Nagata.ProjectiveGeometry.chartPoint₂`, `OAI.Nagata.ProjectiveGeometry.chartTransitionToLocalRing` and 352 more.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: `PlaneCurves_AffineMultiplicity`, `PlaneCurves_AnalyticScaling`, `PlaneCurves_AssociatedBundles`, `PlaneCurves_Automorphic`, `PlaneCurves_Avoidance`, `PlaneCurves_BasisNoncancellation`, `PlaneCurves_BinaryForms`, `PlaneCurves_ChartJets`, `PlaneCurves_ChartMultiplicityBridge`, `PlaneCurves_CoefficientBlocks`, `PlaneCurves_CoefficientIdeals`, `PlaneCurves_CoefficientSpaces`, `PlaneCurves_CoefficientTransforms`, `PlaneCurves_CollisionBounds`, `PlaneCurves_Configuration`, `PlaneCurves_ConstantSections`, `PlaneCurves_CoverNormal`, `PlaneCurves_CubicEvaluation`, `PlaneCurves_CubicGeometry`, `PlaneCurves_CubicMap`, `PlaneCurves_DividedFamilies`, `PlaneCurves_EffectiveCurves`, `PlaneCurves_Enclosure`, `PlaneCurves_ExponentMatrices`, `PlaneCurves_ExponentSets`, `PlaneCurves_Factorization`, `PlaneCurves_Forms`, `PlaneCurves_Fourier`, `PlaneCurves_FrechetMultiplicity`, `PlaneCurves_GaussianBounds`, `PlaneCurves_Gluing`, `PlaneCurves_GraphOrder`, `PlaneCurves_HomogeneousFamilies`, `PlaneCurves_HomogeneousIdeals`, `PlaneCurves_HomogeneousOrder`, `PlaneCurves_Homogenization`, `PlaneCurves_IdealCycles`, `PlaneCurves_Incidence`, `PlaneCurves_Interpolation`, `PlaneCurves_Intervals`, `PlaneCurves_JetGerms`, `PlaneCurves_LaurentCoefficients`, `PlaneCurves_LineBases`, `PlaneCurves_LineConfigurations`, `PlaneCurves_LineGeometry`, `PlaneCurves_LineIntersections`, `PlaneCurves_LineNormalData`, `PlaneCurves_LineObstructions`, `PlaneCurves_LineRestriction`, `PlaneCurves_LineSmoothness`, `PlaneCurves_LowDegree`, `PlaneCurves_MarkedCubic`, `PlaneCurves_MarkedDisplacements`, `PlaneCurves_MarkedPoints`, `PlaneCurves_MatrixLimits`, `PlaneCurves_MixedDerivatives`, `PlaneCurves_MovingConfigurations`, `PlaneCurves_MovingLines`, `PlaneCurves_MultiplierBundles`, `PlaneCurves_Multipliers`, `PlaneCurves_Nagata`, `PlaneCurves_NecessarySections`, `PlaneCurves_NormalCharts`, `PlaneCurves_NormalCoefficients`, `PlaneCurves_NormalPolynomials`, `PlaneCurves_NormalizedExponents`, `PlaneCurves_Parameters`, `PlaneCurves_PolynomialBases`, `PlaneCurves_PolynomialBlocks`, `PlaneCurves_PolynomialJets`, `PlaneCurves_ProjectiveMultiplicity`, `PlaneCurves_ProjectiveTopology`, `PlaneCurves_QuotientSections`, `PlaneCurves_RelationIdeals`, `PlaneCurves_RowData`, `PlaneCurves_Rows`, `PlaneCurves_SectionBases`, `PlaneCurves_SectionDimensions`, `PlaneCurves_SectionKernels`, `PlaneCurves_SectionOrder`, `PlaneCurves_SquareLinear`, `PlaneCurves_SquareNormal`, `PlaneCurves_ThetaCoefficients`, `PlaneCurves_ThetaEvaluation`, `PlaneCurves_ThetaExponents`, `PlaneCurves_ThetaLimits`, `PlaneCurves_ThetaMatrices`, `PlaneCurves_ThetaPolynomialBases`, `PlaneCurves_ThetaProducts`, `PlaneCurves_ThetaSections`, `PlaneCurves_ThetaSeries`, `PlaneCurves_TorusCharts`, `PlaneCurves_TorusConfigurations`, `PlaneCurves_UniversalFamilies`, `PlaneCurves_UniversalReduction`, `PlaneCurves_UniversalSections`.
--
--   **Imports.** It imports the published bundles `Def_Nagata` and `Def_NagataCurves`.
--
--   **Imported by** (directly, in this split): the statement `OAI.Nagata.W13.fullNagata_of_genuine_source_construction`; the proofs of `OAI.Nagata.W13.fullNagata_of_genuine_source_construction`, `OAI.Nagata.nagata_conjecture` and `OAI.Nagata.nagata_conjecture_coordinates`.
-- source:
--   OpenAI, Nagata's conjecture for plane curves, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 39; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf; Apache License 2.0); definitions carved from lean/OAI/AlgebraicGeometry at commit 3344da5

import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Definitions.hex_e1.hex_88.Def_Nagata
import Definitions.hex_4c.hex_9a.Def_NagataCurves

section
-- module Solutions.OAIQ540NAG.Compat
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
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AffineMultiplicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Affine maximal ideals, local rings, and multiplicity predicates
-/

section

/-!
# Affine polynomial multiplicity lower bounds
-/

namespace Nagata.AffineMultiplicity

variable {σ K : Type*} [CommRing K]

theorem pointIdeal_mem_iff (p : σ → K) (f : MvPolynomial σ K) :
    f ∈ pointIdeal p ↔ MvPolynomial.eval p f = 0 := by
  exact RingHom.mem_ker

@[simp] theorem orderAtLeast_zero (p : σ → K) (f : MvPolynomial σ K) :
    orderAtLeast p 0 f := by
  simp [orderAtLeast]

@[simp] theorem zero_orderAtLeast (p : σ → K) (m : ℕ) :
    orderAtLeast p m 0 := (pointIdeal p ^ m).zero_mem

section Field

variable {F : Type*} [Field F]

/-- Over a field, the ideal used by `orderAtLeast` really is maximal. -/
theorem pointIdeal_isMaximal (p : σ → F) : (pointIdeal p).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval p)
  intro a
  exact ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩

end Field

end Nagata.AffineMultiplicity

end

section

/-!
# Affine polynomial order and the actual local ring

The crucial contraction statement uses primary powers of a maximal ideal.
It is false for arbitrary powers of a prime ideal. All required maximality
hypotheses are proved for the evaluation ideals used here.
-/

namespace Nagata.AffineMultiplicity

section AffinePoint

variable {σ F : Type*} [Field F]

instance pointIdeal_isPrime (p : σ → F) : (pointIdeal p).IsPrime :=
  (pointIdeal_isMaximal p).isPrime

/-- The genuine local ring of affine space at the indicated rational point. -/
abbrev PointLocalRing (p : σ → F) := Localization.AtPrime (pointIdeal p)

/-- Evaluation at the point extends to its actual local ring, because the
allowed denominators have nonzero values in the coefficient field. -/
noncomputable def residueEval (p : σ → F) : PointLocalRing p →+* F :=
  IsLocalization.lift (M := (pointIdeal p).primeCompl)
    (S := PointLocalRing p) (g := MvPolynomial.eval p) (fun s => by
      apply isUnit_iff_ne_zero.mpr
      intro hs
      exact s.property ((pointIdeal_mem_iff p s).mpr hs))

@[simp] theorem residueEval_algebraMap (p : σ → F) (f : MvPolynomial σ F) :
    residueEval p (algebraMap (MvPolynomial σ F) (PointLocalRing p) f) =
      MvPolynomial.eval p f := by
  exact IsLocalization.lift_eq _ f

theorem residueEval_surjective (p : σ → F) : Function.Surjective (residueEval p) := by
  intro a
  refine ⟨algebraMap (MvPolynomial σ F) (PointLocalRing p) (MvPolynomial.C a), ?_⟩
  simp

/-- The kernel of residue evaluation is the actual local maximal ideal. -/
theorem ker_residueEval (p : σ → F) :
    RingHom.ker (residueEval p) = IsLocalRing.maximalIdeal (PointLocalRing p) :=
  IsLocalRing.ker_eq_maximalIdeal (residueEval p) (residueEval_surjective p)

theorem residueEval_isUnit (p : σ → F) (x : PointLocalRing p) :
    IsUnit x ↔ residueEval p x ≠ 0 := by
  have h : residueEval p x = 0 ↔ ¬ IsUnit x := by
    rw [← RingHom.mem_ker, ker_residueEval, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
  simpa only [not_not] using (not_congr h).symm

/-- Multiplicity in the actual local ring uses its maximal ideal. -/
def localOrderAtLeast (p : σ → F) (m : ℕ) (f : MvPolynomial σ F) : Prop :=
  algebraMap (MvPolynomial σ F) (PointLocalRing p) f ∈
    IsLocalRing.maximalIdeal (PointLocalRing p) ^ m

end AffinePoint

end Nagata.AffineMultiplicity

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic jet composition, normal scaling, and normal velocity limits; Preservation of local order by variable analytic units
-/

section

/-!
# Analytic Taylor order and local coordinate changes

`HasAnalyticOrderAtLeast` refers to an actual convergent local multilinear
power-series expansion, with every coefficient of degree below m zero.
The expansion is existential: multilinear expansions need not be
symmetric or unique, unlike their diagonal homogeneous polynomials.
-/

noncomputable section
namespace Nagata.Workers.W28

open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Genuine convergent analytic Taylor vanishing of order at least m. -/
def HasAnalyticOrderAtLeast (f : E → F) (x : E) (m : ℕ) : Prop :=
  ∃ p : FormalMultilinearSeries 𝕜 E F,
    HasFPowerSeriesAt f p x ∧ ∀ n < m, p n = 0

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- The actual rescaling of the normal coordinate. -/
def analyticNormalScale (s : ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (x.1, s * x.2)

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Configuration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ordered distinct plane configurations and product Zariski geometry
-/

section

/-!
# Concrete projective configuration geometry

Source: manuscript §1, definition of `U_r` and the incidence loci.

Projective points are actual one-dimensional complex subspaces, represented by
the library's quotient of nonzero vectors. The product Zariski closed subsets
are defined by simultaneous multihomogeneous equations in all point coordinates.
This is not the topological product of the individual Zariski topologies.
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

open scoped BigOperators

/-- Explicit nonzero homogeneous coordinates `[1 : z : 0]`. -/
def affineLineVector (z : ℂ) : Fin 3 → ℂ :=
  fun j => if j = 0 then 1 else if j = 1 then z else 0

theorem affineLineVector_ne_zero (z : ℂ) : affineLineVector z ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [affineLineVector] at h0

def affineLinePoint (z : ℂ) : PlanePoint :=
  Projectivization.mk ℂ (affineLineVector z) (affineLineVector_ne_zero z)

theorem affineLinePoint_injective : Function.Injective affineLinePoint := by
  intro z w h
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ (affineLineVector z) (affineLineVector w)
      (affineLineVector_ne_zero z) (affineLineVector_ne_zero w)).mp h
  have ha1 : a = 1 := by
    have h0 := congrFun ha 0
    simpa [affineLineVector] using h0
  have hwz : w = z := by
    have h1 := congrFun ha 1
    simpa [affineLineVector, ha1] using h1
  exact hwz.symm

/-- The ordered distinct tuple `[1 : i : 0]`, for `i = 0, ..., r-1`. -/
def standardConfiguration (r : ℕ) : OrderedDistinctPoints r :=
  ⟨fun i => affineLinePoint (i.val : ℂ), by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective (affineLinePoint_injective h)⟩

/-- The standard two-dimensional affine chart `[1 : z₀ : z₁]`. -/
def affinePlaneVector (z : Fin 2 → ℂ) : Fin 3 → ℂ :=
  fun j => if j = 0 then 1 else if j = 1 then z 0 else z 1

theorem affinePlaneVector_ne_zero (z : Fin 2 → ℂ) : affinePlaneVector z ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [affinePlaneVector] at h0

def affinePlanePoint (z : Fin 2 → ℂ) : PlanePoint :=
  Projectivization.mk ℂ (affinePlaneVector z) (affinePlaneVector_ne_zero z)

/-- The constant equation `1 = 0`, of multidegree zero. -/
def oneEquation (r : ℕ) : MultihomogeneousEquation r where
  polynomial := 1
  multidegree := fun _ => 0
  homogeneous := by
    intro a ha i
    have ha0 : a = 0 := by simpa only [MvPolynomial.support_one, Finset.mem_singleton] using ha
    subst a
    simp

end Nagata.ProjectiveGeometry

end
end

section

/-! # Explicit two-coordinate charts on products of projective planes -/

noncomputable section

namespace Nagata.ProjectiveGeometry

/-- Ordered enumeration of the two coordinates different from `c`. -/
def chartIndexEquiv (c : Fin 3) : Fin 2 ≃ ChartVariables c :=
  Equiv.ofBijective (fun j => ⟨c.succAbove j, Fin.succAbove_ne c j⟩) (by
    constructor
    · intro i j h
      exact Fin.succAbove_right_injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨i, Subtype.ext hi⟩)

@[simp] theorem chartIndexEquiv_val (c : Fin 3) (j : Fin 2) :
    (chartIndexEquiv c j).val = c.succAbove j := rfl

@[simp] theorem chartIndexEquiv_symm_succAbove (c : Fin 3) (j : Fin 2) :
    (chartIndexEquiv c).symm ⟨c.succAbove j, Fin.succAbove_ne c j⟩ = j :=
  (chartIndexEquiv c).symm_apply_apply j

def chartCoordinates₂ (c : Fin 3) (p : PlanePoint) : Fin 2 → ℂ :=
  fun j => chartCoordinates c p (chartIndexEquiv c j)

/-- The same genuine affine chart equation with its two variables enumerated
by `Fin 2`, for the finite jet matrix interface. -/
def chartDehomogenize₂ (c : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.rename (chartIndexEquiv c).symm (dehomogenize c F)

def chartVector₂ (c : Fin 3) (z : Fin 2 → ℂ) : Fin 3 → ℂ := c.insertNth 1 z

theorem chartVector₂_ne_zero (c : Fin 3) (z : Fin 2 → ℂ) : chartVector₂ c z ≠ 0 := by
  intro h
  have hc := congrFun h c
  simp [chartVector₂] at hc

def chartPoint₂ (c : Fin 3) (z : Fin 2 → ℂ) : PlanePoint :=
  Projectivization.mk ℂ (chartVector₂ c z) (chartVector₂_ne_zero c z)

abbrev ConfigurationChart (r : ℕ) := Fin r → Fin 3

def InConfigurationChart {r : ℕ} (c : ConfigurationChart r)
    (p : Fin r → PlanePoint) : Prop := ∀ i, (p i).rep (c i) ≠ 0

/-- Explicit affine coordinates in a simultaneous product chart. -/
def configurationChartCoordinates₂ {r : ℕ} (c : ConfigurationChart r)
    (p : Fin r → PlanePoint) : Fin r × Fin 2 → ℂ :=
  fun ij => (p ij.1).rep ((c ij.1).succAbove ij.2) / (p ij.1).rep (c ij.1)

def configurationChartEmbedding {r : ℕ} (c : ConfigurationChart r)
    (z : Fin r × Fin 2 → ℂ) : Fin r → PlanePoint :=
  fun i => chartPoint₂ (c i) (fun j => z (i, j))

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Forms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous polynomial forms and dehomogenization
-/

section

/-!
# Nonzero homogeneous plane forms and products

The polynomial part of the permutation-product and common-multiple
constructions in manuscript §1, Lemma `lem:universal`.
-/

noncomputable section

namespace Nagata.W16

namespace NonzeroHomogeneousForm

theorem totalDegree_eq {d : ℕ} (F : NonzeroHomogeneousForm d) :
    F.polynomial.totalDegree = d :=
  F.homogeneous.totalDegree F.nonzero

end NonzeroHomogeneousForm

open scoped BigOperators

end Nagata.W16

end
end

section

/-! Binary homogeneous equations on `[U:Z]`, restricted to `Z=1`. -/

noncomputable section

namespace Nagata.W16

open scoped BigOperators

def binaryAffine (F : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => if i = 0 then Polynomial.X else 1) F

end Nagata.W16

end
end

section

/-!
# Faithfulness of the simultaneous affine chart in a product of planes

This is the multihomogeneous extension of single-plane dehomogenization.
The affine chart uses exactly `Fin r × Fin 2` coordinates. In particular,
no product-topology replacement for the product's Zariski geometry is used.
-/

noncomputable section

namespace Nagata.W16

open Nagata.ProjectiveGeometry
open scoped BigOperators

/-- Restrict every point block to `[1 : z₀ : z₁]`. -/
def blockDehomogenize {r : ℕ} (F : MultihomogeneousEquation r) :
    MvPolynomial (Fin r × Fin 2) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun ij => if ij.2 = 0 then 1 else
      if ij.2 = 1 then MvPolynomial.X (ij.1, 0) else MvPolynomial.X (ij.1, 1))
    F.polynomial

end Nagata.W16

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AssociatedBundles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Associated line bundles of multiplier actions
-/

section

/-!
# Actual associated bundles over a homogeneous plane curve

For a homogeneous equation `G`, the weight-`k` bundle is the quotient of
pairs `(x,w)` with `x ≠ 0` and `G(x)=0` by
`(x,w) ~ (λx, λ^k w)`, `λ ∈ ℂˣ`. Its base is the actual projectivization.
The quotient and its chart maps contain no section-existence, dimension,
normal-bundle, or degeneration assumptions.
-/

noncomputable section

namespace Nagata.W16.AssociatedBundle

open Nagata.ProjectiveGeometry

variable {n : ℕ} (G : NonzeroHomogeneousForm n)

/-- Actual points on the projective zero locus of `G`. -/
abbrev CurvePoint := {p : PlanePoint // MvPolynomial.eval p.rep G.polynomial = 0}

/-- Representatives of the weight-`k` associated bundle. -/
structure BundleVector (k : ℕ) where
  x : Fin 3 → ℂ
  x_ne_zero : x ≠ 0
  on_curve : MvPolynomial.eval x G.polynomial = 0
  w : ℂ

variable {G}

/-- The orbit relation for `(x,w) ↦ (λx,λ^k w)`. -/
def Equivalent {k : ℕ} (a b : BundleVector G k) : Prop :=
  ∃ u : ℂˣ, a.x = (u : ℂ) • b.x ∧ a.w = (u : ℂ) ^ k * b.w

theorem equivalent_refl {k : ℕ} (a : BundleVector G k) : Equivalent a a := by
  exact ⟨1, by simp, by simp⟩

theorem equivalent_symm {k : ℕ} {a b : BundleVector G k}
    (h : Equivalent a b) : Equivalent b a := by
  obtain ⟨u, hx, hw⟩ := h
  refine ⟨u⁻¹, ?_, ?_⟩
  · rw [hx, smul_smul]
    simp
  · rw [hw, ← mul_assoc, ← mul_pow]
    simp

theorem equivalent_trans {k : ℕ} {a b c : BundleVector G k}
    (hab : Equivalent a b) (hbc : Equivalent b c) : Equivalent a c := by
  obtain ⟨u, hux, huw⟩ := hab
  obtain ⟨v, hvx, hvw⟩ := hbc
  refine ⟨u * v, ?_, ?_⟩
  · rw [hux, hvx, smul_smul]
    rfl
  · rw [huw, hvw]
    simp [mul_pow, mul_assoc]

def bundleSetoid (G : NonzeroHomogeneousForm n) (k : ℕ) : Setoid (BundleVector G k) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

/-- The genuine quotient total space of the associated bundle. -/
def TotalSpace (G : NonzeroHomogeneousForm n) (k : ℕ) := Quotient (bundleSetoid G k)

def mk {k : ℕ} (a : BundleVector G k) : TotalSpace G k := Quotient.mk _ a

def base {k : ℕ} : TotalSpace G k → PlanePoint :=
  Quotient.lift (fun a => Projectivization.mk ℂ a.x a.x_ne_zero) (by
    intro a b h
    obtain ⟨u, hx, _⟩ := h
    exact (Projectivization.mk_eq_mk_iff ℂ a.x b.x a.x_ne_zero b.x_ne_zero).mpr
      ⟨u, by simpa [Units.smul_def] using hx.symm⟩)

@[simp] theorem base_mk {k : ℕ} (a : BundleVector G k) :
    base (mk a) = Projectivization.mk ℂ a.x a.x_ne_zero := rfl

theorem equivalent_fiberCoordinate {k : ℕ} {a b : BundleVector G k}
    (h : Equivalent a b) (c : Fin 3) : a.w / (a.x c) ^ k = b.w / (b.x c) ^ k := by
  obtain ⟨u, hx, hw⟩ := h
  rw [hw, hx]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero k u.ne_zero)

/-- Fiber coordinate `w/x_c^k`; used as a trivialization on the chart `x_c ≠ 0`.
The quotient function itself is defined everywhere. -/
def fiberCoordinate {k : ℕ} (c : Fin 3) : TotalSpace G k → ℂ :=
  Quotient.lift (fun a => a.w / (a.x c) ^ k)
    (fun _ _ h => equivalent_fiberCoordinate h c)

@[simp] theorem fiberCoordinate_mk {k : ℕ} (c : Fin 3) (a : BundleVector G k) :
    fiberCoordinate c (mk a) = a.w / (a.x c) ^ k := rfl

def vectorOfBase {k : ℕ} (p : CurvePoint G) (w : ℂ) : BundleVector G k where
  x := p.val.rep
  x_ne_zero := p.val.rep_nonzero
  on_curve := p.property
  w := w

@[simp] theorem base_vectorOfBase {k : ℕ} (p : CurvePoint G) (w : ℂ) :
    base (mk (vectorOfBase (k := k) p w)) = p.val :=
  Projectivization.mk_rep p.val

@[simp] theorem fiberCoordinate_vectorOfBase {k : ℕ} (c : Fin 3)
    (p : CurvePoint G) (w : ℂ) :
    fiberCoordinate c (mk (vectorOfBase (k := k) p w)) = w / (p.val.rep c) ^ k := rfl

open scoped BigOperators

/-- The actual finite polynomial evaluated on homogeneous base and fiber coordinates. -/
def weightedEval (s : Finset ℕ) (T : ℕ → PlanePolynomial) (j : ℕ → ℕ)
    (x : Fin 3 → ℂ) (w : ℂ) : ℂ :=
  ∑ a ∈ s, MvPolynomial.eval x (T a) * w ^ j a

end Nagata.W16.AssociatedBundle

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Automorphic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Automorphic section spaces, Laurent recurrences, and period freeness
-/

section

/-!
Concrete holomorphic multiplier sections on the punctured complex plane.
The value at zero is fixed to zero, solely to represent functions on `ℂ*`
as ordinary functions `ℂ → ℂ` without introducing an extra free coefficient.
No dimension, spanning, existence, or Nagata conclusion is a structure field.
-/
namespace Nagata.W08

open Filter Topology

/-- Holomorphic functions on `ℂ*` with the multiplier of `D(n,γ)`.
The zero extension at the omitted point is part of the representation. -/
noncomputable def automorphicSections (τ : ℂ) (n : ℤ) (γ : ℂ) :
    Submodule ℂ (ℂ → ℂ) where
  carrier := {f | f 0 = 0 ∧ (∀ z, z ≠ 0 → DifferentiableAt ℂ f z) ∧
    (∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z)}
  zero_mem' := by
    refine ⟨rfl, ?_, ?_⟩
    · intro z _
      exact differentiableAt_const 0
    · intro z _
      simp
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_, ?_⟩
    · change f 0 + g 0 = 0
      rw [hf.1, hg.1, add_zero]
    · intro z hz
      exact (hf.2.1 z hz).add (hg.2.1 z hz)
    · intro z hz
      change f (τ * z) + g (τ * z) = γ * z ^ (-n) * (f z + g z)
      rw [hf.2.2 z hz, hg.2.2 z hz, mul_add]
  smul_mem' := by
    intro a f hf
    refine ⟨?_, ?_, ?_⟩
    · change a * f 0 = 0
      rw [hf.1, mul_zero]
    · intro z hz
      exact (hf.2.1 z hz).const_smul a
    · intro z hz
      change a * f (τ * z) = γ * z ^ (-n) * (a * f z)
      rw [hf.2.2 z hz]
      ac_rfl

@[simp] theorem mem_automorphicSections_iff {τ γ : ℂ} {n : ℤ} {f : ℂ → ℂ} :
    f ∈ automorphicSections τ n γ ↔
      f 0 = 0 ∧ (∀ z, z ≠ 0 → DifferentiableAt ℂ f z) ∧
      (∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z) := Iff.rfl

/-- Agreement on the genuine domain `ℂ*` determines the represented section. -/
theorem automorphicSections_ext {τ γ : ℂ} {n : ℤ}
    (f g : automorphicSections τ n γ)
    (h : ∀ z, z ≠ 0 → f.val z = g.val z) : f = g := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst z
    exact f.property.1.trans g.property.1.symm
  · exact h z hz

/-- Extend the values on `ℂ*` by zero at the omitted point. -/
noncomputable def normalizeAtZero (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else f z

@[simp] theorem normalizeAtZero_zero (f : ℂ → ℂ) : normalizeAtZero f 0 = 0 := by
  simp [normalizeAtZero]

@[simp] theorem normalizeAtZero_of_ne (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    normalizeAtZero f z = f z := by
  simp [normalizeAtZero, hz]

/-- Changing the value at zero changes no germ on the punctured plane. -/
theorem normalizeAtZero_eventuallyEq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    normalizeAtZero f =ᶠ[𝓝 z] f :=
  (eventually_ne_nhds hz).mono fun point hpoint ↦ normalizeAtZero_of_ne f (z := point) hpoint

/-- The zero-extension representation preserves holomorphy at every genuine point. -/
theorem normalizeAtZero_differentiableAt_iff (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (normalizeAtZero f) z ↔ DifferentiableAt ℂ f z :=
  (normalizeAtZero_eventuallyEq f hz).differentiableAt_iff

/-- Construct a concrete section from an actual holomorphic automorphic function.
The assumptions state only holomorphy and the defining multiplier equation. -/
theorem normalizeAtZero_mem_automorphicSections {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (he : ∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z) :
    normalizeAtZero f ∈ automorphicSections τ n γ := by
  refine ⟨normalizeAtZero_zero f, ?_, ?_⟩
  · intro z hz
    exact (normalizeAtZero_differentiableAt_iff f hz).mpr (hf z hz)
  · intro z hz
    rw [normalizeAtZero_of_ne f (mul_ne_zero hτ hz), normalizeAtZero_of_ne f hz]
    exact he z hz

/-- The resulting element of the genuine section space. -/
noncomputable def sectionOfFunction {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (he : ∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z) :
    automorphicSections τ n γ :=
  ⟨normalizeAtZero f, normalizeAtZero_mem_automorphicSections hτ f hf he⟩

@[simp] theorem sectionOfFunction_apply {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (he : ∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z)
    {z : ℂ} (hz : z ≠ 0) :
    (sectionOfFunction hτ f hf he).val z = f z :=
  normalizeAtZero_of_ne f hz

end Nagata.W08

end

section

universe u

namespace Nagata.W08

/-- The integer-valued quadratic appearing in a bi-infinite Laurent orbit. -/
def triangular (p : Int) : Int := p * (p - 1) / 2

@[simp] theorem triangular_zero : triangular 0 = 0 := by decide

/-- This identity is valid also for negative `p`. -/
theorem triangular_add_one (p : Int) : triangular (p + 1) = triangular p + p := by
  unfold triangular
  have h : (p + 1) * (p + 1 - 1) = p * (p - 1) + 2 * p := by
    simp only [Int.add_sub_cancel, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    omega
  rw [h]
  omega

/-- The exact exponent, before distributing the factor `n` inside the quotient. -/
def laurentExponent (n K p : Int) : Int := p * K + n * triangular p

@[simp] theorem laurentExponent_zero (n K : Int) : laurentExponent n K 0 = 0 := by
  simp [laurentExponent]

theorem laurentExponent_add_one (n K p : Int) :
    laurentExponent n K (p + 1) = laurentExponent n K p + (K + n * p) := by
  simp only [laurentExponent, triangular_add_one, Int.add_mul, Int.one_mul, Int.mul_add]
  omega

/-- A recurrence with reversible transitions is determined at every integer by its value at zero. -/
theorem biInfinite_unique {α : Type u} (step : Int → α → α)
    (injective_step : ∀ p x y, step p x = step p y → x = y)
    (a b : Int → α) (ha : ∀ p, a (p + 1) = step p (a p))
    (hb : ∀ p, b (p + 1) = step p (b p)) (hzero : a 0 = b 0) : a = b := by
  have hnat : ∀ k : Nat, a (k : Int) = b (k : Int) := by
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih =>
      have hindex : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hindex, ha, hb, ih]
  have hneg : ∀ k : Nat, a (-(k : Int)) = b (-(k : Int)) := by
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih =>
      apply injective_step (-((k + 1 : Nat) : Int))
      rw [← ha, ← hb]
      have hindex : -((k + 1 : Nat) : Int) + 1 = -(k : Int) := by omega
      rw [hindex]
      exact ih
  funext p
  cases p with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hindex : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
    rw [hindex]
    exact hneg (k + 1)

/-- The division in the triangular exponent is exact, for every integer. -/
theorem two_mul_triangular (p : Int) : 2 * triangular p = p * (p - 1) := by
  have heq : (fun p : Int => 2 * triangular p) = (fun p : Int => p * (p - 1)) := by
    apply biInfinite_unique (fun p x => x + 2 * p)
    · intro p x y h
      omega
    · intro p
      rw [triangular_add_one, Int.mul_add]
    · intro p
      simp only [Int.add_sub_cancel, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
      omega
    · decide
  exact congrFun heq p

end Nagata.W08

end

section

/-!
Global gluing across the principal-logarithm branch cut. An entire function
invariant under the actual exponential deck transformations descends to a
holomorphic function on all of the punctured complex plane.
-/
noncomputable section
namespace Nagata.W08

open Filter Topology

/-- Equality of exponential images identifies values of a deck-invariant function. -/
theorem periodic_eq_of_exp_eq (F : ℂ → ℂ)
    (hperiod : ∀ x (k : ℤ), F (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = F x)
    {x y : ℂ} (hxy : Complex.exp x = Complex.exp y) : F x = F y := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  rw [hk, hperiod]

/-- Use any local logarithm about `z₀`; the value agrees with the principal-log formula. -/
theorem periodic_log_eq_localLog (F : ℂ → ℂ)
    (hperiod : ∀ x (k : ℤ), F (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = F x)
    {z z₀ : ℂ} (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) :
    F (Complex.log z) = F (Complex.log (z / z₀) + Complex.log z₀) := by
  apply periodic_eq_of_exp_eq F hperiod
  rw [Complex.exp_log hz, Complex.exp_add, Complex.exp_log (div_ne_zero hz hz₀),
    Complex.exp_log hz₀, div_mul_cancel₀ _ hz₀]

/-- The expression using principal log is holomorphic even at its branch cut,
because locally it agrees with a holomorphic choice centered at the point. -/
theorem periodic_log_differentiableAt (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hperiod : ∀ x (k : ℤ), F (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = F x)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    DifferentiableAt ℂ (fun z ↦ F (Complex.log z)) z₀ := by
  have hdiv : DifferentiableAt ℂ (fun z : ℂ ↦ z / z₀) z₀ := by
    simp only [div_eq_mul_inv]
    exact differentiableAt_id.mul_const _
  have hslit : z₀ / z₀ ∈ Complex.slitPlane := by
    simp [div_self hz₀]
  have hlocal : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.log (z / z₀) + Complex.log z₀) z₀ :=
    ((Complex.differentiableAt_log hslit).comp z₀ (f := fun z : ℂ ↦ z / z₀) hdiv).add
      (differentiableAt_const (Complex.log z₀))
  have hg := (hF (Complex.log (z₀ / z₀) + Complex.log z₀)).comp z₀ hlocal
  apply hg.congr_of_eventuallyEq
  exact (eventually_ne_nhds hz₀).mono fun z hz ↦
    periodic_log_eq_localLog F hperiod hz hz₀

/-- A shift law on the exponential cover gives the actual multiplicative law on `ℂ*`. -/
theorem periodic_log_automorphy (F : ℂ → ℂ)
    (hperiod : ∀ x (k : ℤ), F (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = F x)
    {τ γ : ℂ} {n : ℤ} (hτ : τ ≠ 0)
    (hshift : ∀ x, F (x + Complex.log τ) =
      γ * Complex.exp (((-n : ℤ) : ℂ) * x) * F x)
    {z : ℂ} (hz : z ≠ 0) :
    F (Complex.log (τ * z)) = γ * z ^ (-n) * F (Complex.log z) := by
  have heq : F (Complex.log (τ * z)) = F (Complex.log z + Complex.log τ) := by
    apply periodic_eq_of_exp_eq F hperiod
    rw [Complex.exp_log (mul_ne_zero hτ hz), Complex.exp_add,
      Complex.exp_log hz, Complex.exp_log hτ, mul_comm]
  rw [heq, hshift, Complex.exp_int_mul, Complex.exp_log hz]

/-- Package the descended actual function as a genuine holomorphic multiplier section.
Entire holomorphy, deck invariance and the scalar shift law remain explicit inputs. -/
def automorphicSectionOfPeriodicFunction (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hperiod : ∀ x (k : ℤ), F (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = F x)
    {τ γ : ℂ} {n : ℤ} (hτ : τ ≠ 0)
    (hshift : ∀ x, F (x + Complex.log τ) =
      γ * Complex.exp (((-n : ℤ) : ℂ) * x) * F x) :
    automorphicSections τ n γ :=
  sectionOfFunction hτ (fun z ↦ F (Complex.log z))
    (fun _ hz ↦ periodic_log_differentiableAt F hF hperiod hz)
    (fun _ hz ↦ periodic_log_automorphy F hperiod hτ hshift hz)

/-- Every exponential-cover value is recovered exactly, independently of branch choices. -/
theorem automorphicSectionOfPeriodicFunction_exp (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hperiod : ∀ x (k : ℤ), F (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = F x)
    {τ γ : ℂ} {n : ℤ} (hτ : τ ≠ 0)
    (hshift : ∀ x, F (x + Complex.log τ) =
      γ * Complex.exp (((-n : ℤ) : ℂ) * x) * F x) (x : ℂ) :
    (automorphicSectionOfPeriodicFunction F hF hperiod hτ hshift).val (Complex.exp x) = F x := by
  change normalizeAtZero (fun z ↦ F (Complex.log z)) (Complex.exp x) = F x
  rw [normalizeAtZero_of_ne _ (Complex.exp_ne_zero x)]
  apply periodic_eq_of_exp_eq F hperiod
  exact Complex.exp_log (Complex.exp_ne_zero x)

end Nagata.W08

end
end

section

/-!
The algebraic iteration part of `lem:torus-sections`, equation
`eq:laurent-recurrence`. This does not assume or establish existence of a
holomorphic Laurent expansion, convergence, or the section-space dimension.
-/
namespace Nagata.W08

variable {F : Type*} [CommGroupWithZero F]

/-- Candidate values along one residue class. The starting coefficient can be zero. -/
def orbitValue (τ γ : F) (n K : ℤ) (c₀ : F) (p : ℤ) : F :=
  γ ^ (-p) * τ ^ (laurentExponent n K p) * c₀

@[simp] theorem orbitValue_zero (τ γ : F) (n K : ℤ) (c₀ : F) :
    orbitValue τ γ n K c₀ 0 = c₀ := by
  simp [orbitValue]

theorem orbitValue_add_one (τ γ : F) (hτ : τ ≠ 0) (hγ : γ ≠ 0)
    (n K : ℤ) (c₀ : F) (p : ℤ) :
    orbitValue τ γ n K c₀ (p + 1) =
      (γ⁻¹ * τ ^ (K + n * p)) * orbitValue τ γ n K c₀ p := by
  unfold orbitValue
  rw [show -(p + 1) = -1 + -p by omega, zpow_add₀ hγ, zpow_neg_one,
    laurentExponent_add_one, zpow_add₀ hτ]
  ac_rfl

/-- The Laurent recurrence iterated through all integers, including negative ones. -/
theorem laurent_recurrence_all_int (τ γ : F) (hτ : τ ≠ 0) (hγ : γ ≠ 0)
    (n : ℤ) (c : ℤ → F)
    (hc : ∀ K, c (K + n) = γ⁻¹ * τ ^ K * c K) (K p : ℤ) :
    c (K + n * p) = c K * γ ^ (-p) * τ ^ (p * K + n * (p * (p - 1) / 2)) := by
  have horbit : (fun p : ℤ => c (K + n * p)) = orbitValue τ γ n K (c K) := by
    apply biInfinite_unique (fun p x => (γ⁻¹ * τ ^ (K + n * p)) * x)
    · intro p
      exact fun _ _ h => mul_left_cancel₀
        (mul_ne_zero (inv_ne_zero hγ) (zpow_ne_zero _ hτ)) h
    · intro p
      have hindex : K + n * (p + 1) = K + n * p + n := by
        simp only [Int.mul_add, Int.mul_one]
        omega
      rw [hindex, hc]
    · exact orbitValue_add_one τ γ hτ hγ n K (c K)
    · simp
  have hvalue := congrFun horbit p
  simpa only [orbitValue, laurentExponent, triangular, mul_assoc, mul_comm, mul_left_comm]
    using hvalue

/-- Rearrangement of the coefficient equality obtained from the functional equation. -/
theorem recurrence_of_coefficient_balance (τ γ : F) (hγ : γ ≠ 0)
    (n : ℤ) (c : ℤ → F)
    (hbalance : ∀ K, τ ^ K * c K = γ * c (K + n)) :
    ∀ K, c (K + n) = γ⁻¹ * τ ^ K * c K := by
  intro K
  calc
    c (K + n) = γ⁻¹ * (γ * c (K + n)) := (inv_mul_cancel_left₀ hγ _).symm
    _ = γ⁻¹ * (τ ^ K * c K) := by rw [← hbalance]
    _ = γ⁻¹ * τ ^ K * c K := (mul_assoc _ _ _).symm

end Nagata.W08

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Avoidance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Countable exceptional closed unions and simultaneous configuration avoidance
-/

section

/-!
The set-theoretic and countability portion of manuscript Lemma `lem:universal`.
The family `A` is arbitrary: the theorems do not assert incidence closedness,
properness, or the existence of a tuple avoiding the exceptional union.
-/
namespace Nagata.Workers.W25

/-- Every positive degree and every nonnegative multiplicity vector, without bounds. -/
abbrev IncidenceIndex (r : ℕ) := {d : ℕ // 0 < d} × (Fin r → ℕ)

instance incidenceIndex_countable (r : ℕ) : Countable (IncidenceIndex r) := by
  infer_instance

/-- Union of exactly the members of `A` which are proper subsets of the ambient type. -/
def exceptionalUnion {ι X : Type*} (A : ι → Set X) : Set X :=
  {x | ∃ i, A i ≠ Set.univ ∧ x ∈ A i}

end Nagata.Workers.W25

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Constructive interpolation on finite horizontal rows
-/

section

noncomputable section
open scoped BigOperators
open Polynomial
namespace Nagata.W01.RowLagrange
variable {F : Type*} [Field F]
local instance instDecidableEq_solutions : DecidableEq F := Classical.decEq F

def basis (s : Finset F) (x : F) : F[X] :=
  C ((∏ y ∈ s.erase x, (x-y))⁻¹) * ∏ y ∈ s.erase x, (X - C y)

def interpolate (s : Finset F) (v : F → F) : F[X] :=
  ∑ x ∈ s, C (v x) * basis s x

end Nagata.W01.RowLagrange

end
end

section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Nagata.W01

abbrev Plane := ℂ × ℂ

def monomial (b l : ℕ) : Plane → ℂ := fun z => z.1 ^ b * z.2 ^ l

def monomialSpace (q m : ℕ) : Submodule ℂ (Plane → ℂ) :=
  Submodule.span ℂ {f | ∃ b < m, ∃ l < q * (m - b), f = monomial b l}

def rowPrefix (K : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range n, (X - C (K i))

/-- Evaluation in two actual polynomial indeterminates. -/
def planeEval (p : MvPolynomial (Fin 2) ℂ) : Plane → ℂ :=
  fun z => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z.1 else z.2) p

/-- The corresponding subspace inside the actual bivariate polynomial ring. -/
def polynomialSpace (q m : ℕ) : Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
  Submodule.span ℂ {p | ∃ b < m, ∃ l < q * (m - b),
    p = MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ l}

end Nagata.W01

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Enclosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Enclosing polygons and real slice profiles
-/

section

/-!
Real-coordinate enclosure in §04, Lemma `exponent-enclosure` of the manuscript
at fd47dd0a0011f54e9e1ca9c45cb9d022f25c2d30. These are finite geometry lemmas;
no assertion identifying a geometric section space with an exponent set is made.
-/
namespace Nagata.ExponentEnclosure

noncomputable def positivePart (x : ℝ) : ℝ := max x 0

def exponentPolygon (ρ a Δ X Y : ℝ) : Prop :=
  0 ≤ X ∧ X ≤ 1 + ρ / 9 ∧
    -a * X + Δ * positivePart (X - 1) ≤ Y ∧
    Y ≤ -a * X + ρ + (Δ - 9) * positivePart (X - 1)

def enclosingPolygon (a lam X Y : ℝ) : Prop :=
  0 ≤ X ∧ -a * X ≤ Y ∧
    Y ≤ -a * X + lam * a - 9 * positivePart (X - lam)

/-- Raw exponent conditions of (exponent-set), using real indices so the numerical
argument does not depend on integrality. `d / 3` replaces its integer floor;
for integral j the bounds are equivalent. -/
def rawExponent (d m h a Δ j K : ℝ) : Prop :=
  (0 ≤ j ∧ j ≤ m ∧
    h / 9 * (a - Δ) + (m - j) * a < K ∧
    K < h / 9 * (a - Δ) + (m - j) * a + h) ∨
  (m < j ∧ j ≤ d / 3 ∧ 0 < d - 3 * j ∧
    (h - 9 * (j - m)) / 9 * (a - Δ) < K ∧
    K < (h - 9 * (j - m)) / 9 * (a - Δ) + (h - 9 * (j - m))) ∨
  (m < j ∧ j ≤ d / 3 ∧ d - 3 * j = 0 ∧ K = 0)

end Nagata.ExponentEnclosure

end

section

noncomputable section

namespace Nagata.W04

/-- Membership in the enclosing polygon D_lambda, with a left explicit. -/
def InPolygon (a lam x y : ℝ) : Prop :=
  0 ≤ x ∧ -a * x ≤ y ∧ y ≤ -a * x + lam * a - 9 * max (x - lam) 0

/-- Canonical width formula; negative values signify an empty slice. -/
def UnitSliceWidth (a y : ℝ) : ℝ :=
  if 0 ≤ y then 1 - y / a else 1 + y / (a * (1 + a / 9))

/-- Left endpoint of the affine horizontal slice. -/
def SliceLower (a y : ℝ) : ℝ := if 0 ≤ y then 0 else -y / a

/-- Right endpoint of the affine horizontal slice. -/
def SliceUpper (a y : ℝ) : ℝ :=
  if 0 ≤ y then 1 - y / a else 1 - y / (a + 9)

/-- Width after positive dilation and arbitrary vertical translation. -/
def ScaledSliceWidth (a scale U y : ℝ) : ℝ :=
  scale * UnitSliceWidth a ((y - U) / scale)

end Nagata.W04

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Counting integers in open intervals; Integral residue classes of theta exponents
-/

section

/-!
# The integer indexing of normalized theta sections
-/

namespace Nagata.W09

/-- The consecutive integers used to index a theta basis. -/
noncomputable def thetaIndices (U : ℝ) (n : ℤ) : Finset ℤ :=
  Finset.Ioc ⌊U⌋ (⌊U⌋ + n)

/-- For a nonintegral left endpoint, these are exactly the integers in `(U,U+n)`. -/
theorem mem_thetaIndices_iff {U : ℝ} {n K : ℤ}
    (hU : U ∉ Set.range (Int.cast : ℤ → ℝ)) :
    K ∈ thetaIndices U n ↔ U < (K : ℝ) ∧ (K : ℝ) < U + (n : ℝ) := by
  rw [thetaIndices, Finset.mem_Ioc]
  constructor
  · rintro ⟨hK, hKn⟩
    refine ⟨Int.floor_lt.mp hK, ?_⟩
    have hfloor : (⌊U⌋ : ℝ) < U := Int.floor_lt_self_iff.mpr hU
    have hcast : (K : ℝ) ≤ (⌊U⌋ : ℝ) + (n : ℝ) := by
      simpa only [Int.cast_add] using
        (show (K : ℝ) ≤ ((⌊U⌋ + n : ℤ) : ℝ) from Int.cast_le.mpr hKn)
    linarith
  · rintro ⟨hK, hKn⟩
    refine ⟨Int.floor_lt.mpr hK, ?_⟩
    have hle : K ≤ ⌊U + (n : ℝ)⌋ := Int.le_floor.mpr hKn.le
    simpa only [Int.floor_add_intCast] using hle

/-- An interval with integral positive length has that many integer indices. -/
theorem card_thetaIndices (U : ℝ) (n : ℤ) :
    (thetaIndices U n).card = n.toNat := by
  simp only [thetaIndices, Int.card_Ioc, add_sub_cancel_left]

end Nagata.W09

end

section

namespace Nagata.W09

/-- Modulo the interval length, two of the chosen consecutive integers cannot agree. -/
theorem thetaIndices_residue_injective {U : ℝ} {n a b : ℤ}
    (ha : a ∈ thetaIndices U n) (hb : b ∈ thetaIndices U n)
    (hab : a % n = b % n) : a = b := by
  simp only [thetaIndices, Finset.mem_Ioc] at ha hb
  have ha0 : 0 ≤ a - (⌊U⌋ + 1) := by omega
  have han : a - (⌊U⌋ + 1) < n := by omega
  have hb0 : 0 ≤ b - (⌊U⌋ + 1) := by omega
  have hbn : b - (⌊U⌋ + 1) < n := by omega
  have h : (a - (⌊U⌋ + 1)) % n = (b - (⌊U⌋ + 1)) % n := by
    conv_lhs => rw [Int.sub_emod]
    conv_rhs => rw [Int.sub_emod]
    rw [hab]
  rw [Int.emod_eq_of_lt ha0 han, Int.emod_eq_of_lt hb0 hbn] at h
  omega

/-- Every integer residue is represented by one of the chosen indices. -/
theorem exists_thetaIndex_modEq (U : ℝ) {n : ℤ} (hn : 0 < n) (z : ℤ) :
    ∃ K ∈ thetaIndices U n, K % n = z % n := by
  let a := ⌊U⌋ + 1
  refine ⟨a + (z - a) % n, ?_, ?_⟩
  · simp only [thetaIndices, Finset.mem_Ioc]
    have h0 := Int.emod_nonneg (z - a) (ne_of_gt hn)
    have hlt := Int.emod_lt_of_pos (z - a) hn
    dsimp [a] at *
    omega
  · have h : (a + (z - a) % n) % n = (a + (z - a)) % n := by
      simp only [Int.add_emod, Int.emod_emod]
    have hz : a + (z - a) = z := by omega
    rw [hz] at h
    exact h

end Nagata.W09

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ExponentSets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite exponent sets for theta coefficient spaces
-/

section

/-!
# The manuscript's actual finite exponent set
-/
namespace Nagata.FiniteExponents

/-- Every integer strictly between two real endpoints, including integral endpoints. -/
noncomputable def openIntegerInterval (U V : ℝ) : Finset ℤ :=
  Finset.Ioo ⌊U⌋ ⌈V⌉

@[simp] theorem mem_openIntegerInterval {U V : ℝ} {K : ℤ} :
    K ∈ openIntegerInterval U V ↔ U < (K : ℝ) ∧ (K : ℝ) < V := by
  simp only [openIntegerInterval, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]

/-- Common degree of the first coefficient blocks. -/
def commonDegree (d m : ℤ) : ℤ := 3 * (d - 3 * m)

/-- Source degree in a second coefficient block. -/
def sourceDegree (d j : ℤ) : ℤ := 3 * (d - 3 * j)

/-- The first branch's lower interval endpoint. -/
noncomputable def firstLower (d m j : ℤ) (a Δ : ℝ) : ℝ :=
  (commonDegree d m : ℝ) / 9 * (a - Δ) + ((m : ℝ) - (j : ℝ)) * a

/-- The second branch's lower interval endpoint. -/
noncomputable def secondLower (d j : ℤ) (a Δ : ℝ) : ℝ :=
  (sourceDegree d j : ℝ) / 9 * (a - Δ)

/-- Lift a finite set of second coordinates to one fixed first coordinate. -/
def liftRow (j : ℤ) (s : Finset ℤ) : Finset (ℤ × ℤ) :=
  s.image (fun K => (j, K))

@[simp] theorem mem_liftRow {j j' K : ℤ} {s : Finset ℤ} :
    (j', K) ∈ liftRow j s ↔ j' = j ∧ K ∈ s := by
  constructor
  · intro h
    obtain ⟨L, hL, heq⟩ := Finset.mem_image.mp h
    have hj : j = j' := congrArg Prod.fst heq
    have hK : L = K := congrArg Prod.snd heq
    exact ⟨hj.symm, hK ▸ hL⟩
  · rintro ⟨rfl, hK⟩
    exact Finset.mem_image.mpr ⟨K, hK, rfl⟩

/-- The complete finite exponent set: positive first blocks, positive-degree
second blocks, and the possible single degree-zero block. -/
noncomputable def exponentSet (d m : ℤ) (a Δ : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 0 m).biUnion fun j =>
    liftRow j (openIntegerInterval (firstLower d m j a Δ)
      (firstLower d m j a Δ + (commonDegree d m : ℝ)))) ∪
  ((Finset.Ioc m (d / 3)).biUnion fun j =>
    if 0 < d - 3 * j then
      liftRow j (openIntegerInterval (secondLower d j a Δ)
        (secondLower d j a Δ + (sourceDegree d j : ℝ)))
    else ∅) ∪
  (((Finset.Ioc m (d / 3)).filter fun j => d - 3 * j = 0).image fun j => (j, 0))

/-- Source-faithful membership, using integer floor division for u₀. -/
theorem mem_exponentSet_iff {d m j K : ℤ} {a Δ : ℝ} :
    (j, K) ∈ exponentSet d m a Δ ↔
      (0 ≤ j ∧ j ≤ m ∧ firstLower d m j a Δ < (K : ℝ) ∧
        (K : ℝ) < firstLower d m j a Δ + (commonDegree d m : ℝ)) ∨
      (m < j ∧ j ≤ d / 3 ∧ 0 < d - 3 * j ∧
        secondLower d j a Δ < (K : ℝ) ∧
        (K : ℝ) < secondLower d j a Δ + (sourceDegree d j : ℝ)) ∨
      (m < j ∧ j ≤ d / 3 ∧ d - 3 * j = 0 ∧ K = 0) := by
  classical
  simp only [exponentSet, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_Icc, Finset.mem_Ioc, mem_liftRow, mem_openIntegerInterval,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ((⟨j', hj', hrow⟩ | ⟨j', hj', hrow⟩) | ⟨j', ⟨hj', hz⟩, heq⟩)
    · rcases hrow with ⟨rfl, hlo, hhi⟩
      exact Or.inl ⟨hj'.1, hj'.2, hlo, hhi⟩
    · split_ifs at hrow with hp
      · rw [mem_liftRow, mem_openIntegerInterval] at hrow
        rcases hrow with ⟨rfl, hlo, hhi⟩
        exact Or.inr (Or.inl ⟨hj'.1, hj'.2, hp, hlo, hhi⟩)
      · simp at hrow
    · cases heq
      exact Or.inr (Or.inr ⟨hj'.1, hj'.2, hz, rfl⟩)
  · rintro (hfirst | hsecond | hzero)
    · rcases hfirst with ⟨hj0, hjm, hlo, hhi⟩
      exact Or.inl (Or.inl ⟨j, ⟨hj0, hjm⟩, rfl, hlo, hhi⟩)
    · rcases hsecond with ⟨hjm, hjd, hp, hlo, hhi⟩
      refine Or.inl (Or.inr ⟨j, ⟨hjm, hjd⟩, ?_⟩)
      simp only [ite_eq_left hp, mem_liftRow, mem_openIntegerInterval]
      exact ⟨True.intro, hlo, hhi⟩
    · rcases hzero with ⟨hjm, hjd, hz, rfl⟩
      exact Or.inr ⟨j, ⟨⟨hjm, hjd⟩, hz⟩, rfl⟩

/-- The source's degree-zero block is retained in the actual finite set. -/
theorem degree_zero_mem {d m j : ℤ} {a Δ : ℝ}
    (hjm : m < j) (hz : d - 3 * j = 0) :
    (j, 0) ∈ exponentSet d m a Δ := by
  apply mem_exponentSet_iff.mpr
  refine Or.inr (Or.inr ⟨hjm, ?_, hz, rfl⟩)
  apply (Int.le_ediv_iff_mul_le (show (0 : ℤ) < 3 by decide)).mpr
  linarith

/-- The actual column type supplied to interpolation is finite by construction. -/
noncomputable def Column (d m : ℤ) (a Δ : ℝ) :=
  {p : ℤ × ℤ // p ∈ exponentSet d m a Δ}

noncomputable instance columnFintype (d m : ℤ) (a Δ : ℝ) :
    Fintype (Column d m a Δ) := by
  unfold Column
  infer_instance

end Nagata.FiniteExponents

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_RowData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

/-!
# Sorted finite row data, column fibres, and cardinality bounds
-/

/-!
# Sorting tuples by their values

## Main declarations

* `Tuple.sort`: given `f : Fin n → α`, produces a permutation on `Fin n`
* `Tuple.monotone_sort`: `f ∘ Tuple.sort f` is `Monotone`
-/

namespace Nagata.Workers.W10.LocalTupleSort

variable {n : ℕ}
variable {α : Type*} [LinearOrder α]

/-- `graph f` produces the finset of pairs `(f i, i)`
equipped with the lexicographic order.
-/
def graph (f : Fin n → α) : Finset (α ×ₗ Fin n) :=
  Finset.univ.image fun i => (f i, i)

/-- Given `p : α ×ₗ (Fin n) := (f i, i)` with `p ∈ graph f`,
`graph.proj p` is defined to be `f i`.
-/
def graph.proj {f : Fin n → α} : graph f → α := fun p => p.1.1
@[simp]
theorem graph.card (f : Fin n → α) : (graph f).card = n := by
  erw [graph, Finset.card_image_of_injective]
  · exact Finset.card_fin _
  · intro i j hij
    exact congrArg (fun p : α ×ₗ Fin n => p.2) hij

/-- `graphEquiv₁ f` is the natural equivalence between `Fin n` and `graph f`,
mapping `i` to `(f i, i)`. -/
def graphEquiv₁ (f : Fin n → α) : Fin n ≃ graph f where
  toFun i := ⟨(f i, i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  invFun p := p.1.2
  left_inv i := by simp
  right_inv entry := by
    apply Subtype.ext
    obtain ⟨index, _, hindex⟩ := Finset.mem_image.mp entry.property
    change (f entry.val.2, entry.val.2) = entry.val
    rw [← hindex]

@[simp]
theorem proj_equiv₁' (f : Fin n → α) : graph.proj ∘ graphEquiv₁ f = f :=
  rfl

/-- `graphEquiv₂ f` is an equivalence between `Fin n` and `graph f` that respects the order.
-/
def graphEquiv₂ (f : Fin n → α) : Fin n ≃o graph f :=
  Finset.orderIsoOfFin _ (by simp)

/-- `sort f` is the permutation that orders `Fin n` according to the order of the outputs of `f`. -/
def sort (f : Fin n → α) : Equiv.Perm (Fin n) :=
  (graphEquiv₂ f).toEquiv.trans (graphEquiv₁ f).symm

end Nagata.Workers.W10.LocalTupleSort

/-!
# Ordered row bounds
-/

namespace Nagata.Workers.W10

section

/-! Finite-index cardinality bounds and permutation invariance for manuscript Section 4. -/

/-! The literal three-branch exponent set is exactly the disjoint union of its
coefficient fibers, retaining the degree-zero column. -/
open Nagata.FiniteExponents

def ColumnFiber (d m : ℤ) (a Δ : ℝ) (j : ℤ) :=
  {K : ℤ // (j, K) ∈ exponentSet d m a Δ}

instance columnFiberDecidableEq (d m : ℤ) (a Δ : ℝ) (j : ℤ) :
    DecidableEq (ColumnFiber d m a Δ j) := by
  unfold ColumnFiber
  infer_instance

instance columnFiberFintype (d m : ℤ) (a Δ : ℝ) (j : ℤ) :
    Fintype (ColumnFiber d m a Δ j) := by
  classical
  apply Fintype.ofInjective
    (fun K : ColumnFiber d m a Δ j => (⟨(j, K.val), K.property⟩ : Column d m a Δ))
  intro K L h
  apply Subtype.ext
  exact congrArg (fun c : Column d m a Δ => c.val.2) h

theorem column_first_bounds {d m : ℤ} {a Δ : ℝ} (hm : 0 ≤ m) (hd : 3 * m < d)
    (c : Column d m a Δ) : 0 ≤ c.val.1 ∧ c.val.1 ≤ d / 3 := by
  have hmd : m ≤ d / 3 :=
    (Int.le_ediv_iff_mul_le (show (0 : ℤ) < 3 by decide)).mpr (by omega)
  rcases mem_exponentSet_iff.mp c.property with h | h | h
  · exact ⟨h.1, h.2.1.trans hmd⟩
  · exact ⟨hm.trans h.1.le, h.2.1⟩
  · exact ⟨hm.trans h.1.le, h.2.1⟩

/-- The finite coefficient-index family is equivalent to the exact literal columns. -/
def columnFiberEquiv (d m : ℤ) (a Δ : ℝ) (hm : 0 ≤ m) (hd : 3 * m < d) :
    (Σ j : Fin ((d / 3).toNat + 1), ColumnFiber d m a Δ (j.val : ℤ)) ≃
      Column d m a Δ where
  toFun c := ⟨(c.1.val, c.2.val), c.2.property⟩
  invFun c :=
    ⟨⟨c.val.1.toNat, by
        have hb := column_first_bounds hm hd c
        have hnat := Int.toNat_le_toNat hb.2
        omega⟩,
      ⟨c.val.2, by
        have hb := column_first_bounds hm hd c
        simpa only [Int.toNat_of_nonneg hb.1] using c.property⟩⟩
  left_inv c := by
    rcases c with ⟨⟨j, hj⟩, ⟨K, hK⟩⟩
    rfl
  right_inv c := by
    apply Subtype.ext
    have hb := column_first_bounds hm hd c
    simp only [Int.toNat_of_nonneg hb.1, Prod.eta]

/-- A degree-zero fiber contains exactly the retained K=0 column. -/
def zeroColumnFiberEquiv (d m j : ℤ) (a Δ : ℝ) (hj : m < j) (hz : d - 3 * j = 0) :
    ColumnFiber d m a Δ j ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨0, degree_zero_mem hj hz⟩
  left_inv K := by
    apply Subtype.ext
    rcases mem_exponentSet_iff.mp K.property with h | h | h
    · omega
    · omega
    · exact h.2.2.2.symm
  right_inv _ := rfl

/-- The first coefficient fiber has exactly the source's theta residue indices. -/
def firstColumnFiberEquiv (d m j : ℤ) (a Δ : ℝ) (hj0 : 0 ≤ j) (hjm : j ≤ m)
    (hU : firstLower d m j a Δ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ColumnFiber d m a Δ j ≃ Nagata.W09.thetaIndices (firstLower d m j a Δ) (commonDegree d m) := by
  apply Equiv.subtypeEquivRight
  intro K
  rw [mem_exponentSet_iff, Nagata.W09.mem_thetaIndices_iff hU]
  constructor
  · rintro (h | h | h)
    · exact h.2.2
    · omega
    · omega
  · intro h
    exact Or.inl ⟨hj0, hjm, h⟩

/-- The positive high coefficient fiber has exactly its source theta indices. -/
def positiveColumnFiberEquiv (d m j : ℤ) (a Δ : ℝ) (hmj : m < j)
    (hjd : j ≤ d / 3) (hn : 0 < d - 3 * j)
    (hU : secondLower d j a Δ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ColumnFiber d m a Δ j ≃ Nagata.W09.thetaIndices (secondLower d j a Δ) (sourceDegree d j) := by
  apply Equiv.subtypeEquivRight
  intro K
  rw [mem_exponentSet_iff, Nagata.W09.mem_thetaIndices_iff hU]
  constructor
  · rintro (h | h | h)
    · omega
    · exact h.2.2.2
    · omega
  · intro h
    exact Or.inr (Or.inl ⟨hmj, hjd, hn, h⟩)

end

/-! Genuine finite Cartesian-product rows; specializes definitionally to plane rows. -/
section
variable {α β : Type*}

/-- The represented heights of a genuine finite plane set. -/
def rowHeights (S : Finset (α × β)) : Finset β := by
  classical
  exact S.image Prod.snd

/-- The first coordinates of a represented horizontal row. -/
def rowXs (S : Finset (α × β)) (K : β) : Finset α := by
  classical
  exact (S.filter fun p => p.2 = K).image Prod.fst

end

/-!
# Sorting finite rows
-/

/-- Sort row sizes in nonincreasing order, with no restriction on ties. -/
def descendingRowPermutation {s : ℕ} (N : Fin s → ℕ) : Equiv.Perm (Fin s) :=
  LocalTupleSort.sort (α := OrderDual ℕ) (fun i => N i)

end Nagata.Workers.W10

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-generator ideal powers, monomial membership, and polynomial jet ideals
-/

section

/-!
# Finite jet-row indices and their cardinality
-/

namespace Nagata.Workers.W30

open scoped BigOperators

/-- A dependent finite type encoding the manuscript's row set without duplicates.
The sigma order is `(b,ell)`; `jetIndexPair` restores the manuscript order. -/
abbrev JetIndex (q m : ℕ) := Σ b : Fin m, Fin (q * (m - b.val))

def jetIndexPair {q m : ℕ} (x : JetIndex q m) : ℕ × ℕ :=
  (x.2.val, x.1.val)

@[simp] theorem jetIndexPair_bounds {q m : ℕ} (x : JetIndex q m) :
    (jetIndexPair x).2 < m ∧ (jetIndexPair x).1 < q * (m - (jetIndexPair x).2) :=
  ⟨x.1.isLt, x.2.isLt⟩

end Nagata.Workers.W30

end

section

/-!
# The monomial exponent arithmetic behind `(x^q,y)^m`
-/

namespace Nagata.Workers.W30

/-- An exponent pair divisible by one of the listed monomial generators. -/
def GeneratorDivides (q m ell b : Nat) : Prop :=
  ∃ k : Nat, k ≤ m ∧ q * (m - k) ≤ ell ∧ k ≤ b

end Nagata.Workers.W30

end

section

namespace Nagata.Workers.W30

/-- Bivariate exponent vector in coordinate order `(X,Y)`. -/
noncomputable def exponentPair (ell b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ell + Finsupp.single 1 b

@[simp] theorem exponentPair_zero (ell b : ℕ) : exponentPair ell b 0 = ell := by
  simp [exponentPair]

@[simp] theorem exponentPair_one (ell b : ℕ) : exponentPair ell b 1 = b := by
  simp [exponentPair]

noncomputable def jetExponent {q m : ℕ} (i : JetIndex q m) : Fin 2 →₀ ℕ :=
  exponentPair i.2.val i.1.val

end Nagata.Workers.W30

end

section

/-! Actual coefficient projection and polynomial section for the finite jet shape.
These maps are defined on genuine bivariate polynomials. -/

namespace Nagata.Workers.W30

open MvPolynomial
open scoped BigOperators

variable (R : Type*) [CommRing R] (q m : ℕ)

/-- Extract the coefficients at the finite collision jet indices. -/
noncomputable def jetCoeffMap :
    MvPolynomial (Fin 2) R →ₗ[R] (JetIndex q m → R) :=
  LinearMap.pi fun i => lcoeff R (jetExponent i)

@[simp] theorem jetCoeffMap_apply (p : MvPolynomial (Fin 2) R) (i : JetIndex q m) :
    jetCoeffMap R q m p i = p.coeff (jetExponent i) := rfl

end Nagata.Workers.W30

end

section

/-! The actual ideal `(X^q,Y)^m` and its finite coefficient conditions. -/

namespace Nagata.Workers.W30

open MvPolynomial

variable {R : Type*} [CommRing R]

abbrev Bivariate (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

/-- `(X^q,Y)^m` in the genuine bivariate polynomial ring. -/
noncomputable def collisionIdeal (R : Type*) [CommRing R] (q m : ℕ) : Ideal (Bivariate R) :=
  (Ideal.span {X (0 : Fin 2) ^ q, X (1 : Fin 2)}) ^ m

/-- Exact set of the exponent vectors of the standard generators of `(X^q,Y)^m`. -/
def collisionGenerators (q m : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {a | ∃ k ≤ m, a = exponentPair (q * (m - k)) k}

end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientSpaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coefficient spaces of restricted normal polynomials
-/

section

/-!
# Actual automorphic coefficient spaces in §02
-/
namespace Nagata.CoefficientSpaces

/-- Multiplication by a fixed function power is a linear map on actual functions. -/
noncomputable def multiplyPower (P : ℂ → ℂ) (e : ℕ) :
    (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f z := P z ^ e * f z
  map_add' f g := by funext z; simp [mul_add]
  map_smul' a f := by funext z; simp <;> ring

@[simp] theorem multiplyPower_apply (P f : ℂ → ℂ) (e : ℕ) (z : ℂ) :
    multiplyPower P e f z = P z ^ e * f z := rfl

/-- Multiplication by a genuine holomorphic automorphic section has exactly
the tensor-product transition multiplier and degree. -/
theorem multiplyPower_mem_sections {τ γ δ : ℂ} {n s : ℤ} {P f : ℂ → ℂ}
    (hP : P ∈ Nagata.W08.automorphicSections τ s δ)
    (hf : f ∈ Nagata.W08.automorphicSections τ n γ) (e : ℕ) :
    multiplyPower P e f ∈ Nagata.W08.automorphicSections τ
      (n + (e : ℤ) * s) (γ * δ ^ e) := by
  refine ⟨?_, ?_, ?_⟩
  · change P 0 ^ e * f 0 = 0
    rw [hf.1, mul_zero]
  · intro z hz
    exact ((hP.2.1 z hz).pow e).mul (hf.2.1 z hz)
  · intro z hz
    change P (τ * z) ^ e * f (τ * z) =
      (γ * δ ^ e) * z ^ (-(n + (e : ℤ) * s)) * (P z ^ e * f z)
    rw [hP.2.2 z hz, hf.2.2 z hz]
    have he : -(n + (e : ℤ) * s) = -n + (-s) * (e : ℤ) := by ring
    rw [he, zpow_add₀ hz, zpow_mul, zpow_natCast]
    simp only [mul_pow]
    ring

/-- The multiplier of A=L^3⊗O(-P), in fixed covering-space frames. -/
noncomputable def normalMinusMarkedMultiplier (γL γP : ℂ) : ℂ := γL ^ 3 / γP

/-- Coefficient block V_j of the actual polynomial space W_tau. Parameters d,m,j
are integers, so tensor exponents remain integer powers as in the source. -/
noncomputable def coefficientSpace (τ γL γP : ℂ) (d m j : ℤ) (P : ℂ → ℂ) :
    Submodule ℂ (ℂ → ℂ) :=
  if j ≤ m then
    Nagata.W08.automorphicSections τ (3 * (d - 3 * m))
      (γL ^ (d - 3 * m) * normalMinusMarkedMultiplier γL γP ^ (m - j))
  else
    (Nagata.W08.automorphicSections τ (3 * (d - 3 * j)) (γL ^ (d - 3 * j))).map
      (multiplyPower P (j - m).toNat)

/-- Membership in the second block means an actual section multiplied by P^(j-m). -/
theorem mem_coefficientSpace_second {τ γL γP : ℂ} {d m j : ℤ} {P g : ℂ → ℂ}
    (hj : m < j) :
    g ∈ coefficientSpace τ γL γP d m j P ↔
      ∃ f ∈ Nagata.W08.automorphicSections τ (3 * (d - 3 * j))
        (γL ^ (d - 3 * j)), multiplyPower P (j - m).toNat f = g := by
  rw [coefficientSpace, ite_eq_right (not_le.mpr hj)]
  exact Submodule.mem_map

/-- Every coefficient is genuinely holomorphic off zero. The positive-index
branch inherits this from its source section and the marked product. -/
theorem coefficientSpace_differentiableAt {τ γL γP : ℂ} {d m j : ℤ}
    {P f : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z)
    (hf : f ∈ coefficientSpace τ γL γP d m j P) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ f z := by
  by_cases hj : j ≤ m
  · rw [coefficientSpace, ite_eq_left hj] at hf
    exact hf.2.1 z hz
  · obtain ⟨g, hg, rfl⟩ := (mem_coefficientSpace_second (lt_of_not_ge hj)).mp hf
    exact ((hP z hz).pow (j - m).toNat).mul (hg.2.1 z hz)

/-- Actual finite-degree polynomials in the fibre coordinate with coefficients
in the above spaces. The degree bound is imposed coefficientwise and therefore
includes the zero polynomial without a special degree convention. -/
noncomputable def polynomialSections (τ γL γP : ℂ) (d m : ℤ) (P : ℂ → ℂ) :
    Submodule ℂ (Polynomial (ℂ → ℂ)) where
  carrier := {F | (∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0) ∧
    ∀ j : ℕ, F.coeff j ∈ coefficientSpace τ γL γP d m (j : ℤ) P}
  zero_mem' := by
    constructor
    · intro j _; simp
    · intro j; simp
  add_mem' := by
    intro F G hF hG
    constructor
    · intro j hj
      simp only [Polynomial.coeff_add, hF.1 j hj, hG.1 j hj, add_zero]
    · intro j
      simpa only [Polynomial.coeff_add] using
        (coefficientSpace τ γL γP d m (j : ℤ) P).add_mem (hF.2 j) (hG.2 j)
  smul_mem' := by
    intro a F hF
    constructor
    · intro j hj
      simp only [Polynomial.coeff_smul, hF.1 j hj, smul_zero]
    · intro j
      simpa only [Polynomial.coeff_smul] using
        (coefficientSpace τ γL γP d m (j : ℤ) P).smul_mem a (hF.2 j)

/-- The scalar expression of an actual polynomial section in the covering frame. -/
noncomputable def scalarExpression (F : Polynomial (ℂ → ℂ)) (z v : ℂ) : ℂ :=
  F.sum fun j f => f z * v ^ j

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CollisionBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coefficient convergence, collision estimates, and compactness
-/

section

/-! Explicit distinct configurations approaching the origin inside any prescribed
open neighborhood. All choices are made at a fixed parameter value. -/

namespace Nagata.W20
open Filter Metric
open scoped Topology

/-- Distinct real points in the complex disk, scaled to zero. -/
noncomputable def collisionCenters (q : ℕ) (r : ℝ) (n : ℕ) (i : Fin q) : ℂ :=
  ((r * (i.val : ℝ) / ((q + 1 : ℝ) * (n + 1 : ℝ)) : ℝ) : ℂ)

end Nagata.W20

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_FrechetMultiplicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frechet derivatives, transverse jets, and analytic multiplicity
-/

section

/-!
# Analytic Taylor-derivative form of multiplicity descent

The hypotheses use the total Fréchet derivatives. Their vanishing implies
the univariate jet condition after restriction to a transverse line.
-/
namespace Nagata.W19

open scoped Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Repeated constant directional differentiation as a genuine derivative operator. -/
noncomputable def directionalIterate (v : E) : ℕ → (E → ℂ) → E → ℂ
  | 0, H => H
  | b + 1, H => directionalIterate v b (fun z => fderiv ℂ H z v)

end Nagata.W19

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionKernels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Necessary sections, actual expressions, jets, and kernels
-/

section

namespace Nagata.W20
open scoped Topology BigOperators
open Nagata.CoefficientSpaces
noncomputable section

abbrev ActualSection (τ γL γP : ℂ) (d : ℤ) (m : ℕ) (P : ℂ → ℂ) :=
  polynomialSections τ γL γP d (m : ℤ) P

/-- The actual fixed local covering-space expression in logarithmic coordinates. -/
def localScalar {τ γL γP : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (F : ActualSection τ γL γP d m P) (z₀ x y : ℂ) : ℂ :=
  scalarExpression F.val (z₀ * Complex.exp x) (Complex.exp y)

/-- The finite coefficient formula for the b-th transverse derivative at y=0. -/
def actualTransverse {τ γL γP : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (F : ActualSection τ γL γP d m P) (z₀ : ℂ) (b : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range ((d / 3).toNat + 1),
    F.val.coeff j (z₀ * Complex.exp x) * (j : ℂ) ^ b

/-- Each coefficient is holomorphic after the actual common logarithmic
coordinate change; z₀≠0 guarantees the chart remains in the punctured plane. -/
theorem logarithmicCoefficient_differentiable {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F : ActualSection τ γL γP d m P)
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (j : ℕ) :
    Differentiable ℂ (fun x => F.val.coeff j (z₀ * Complex.exp x)) := by
  intro x
  apply (coefficientSpace_differentiableAt hP (F.property.2 j)
    (mul_ne_zero hz₀ (Complex.exp_ne_zero x))).comp x
  exact Complex.differentiableAt_exp.const_mul z₀

/-- The transverse expressions needed in collision are genuine entire
holomorphic functions, proved from the actual coefficient-space definition. -/
theorem actualTransverse_differentiable {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F : ActualSection τ γL γP d m P)
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (b : ℕ) :
    Differentiable ℂ (actualTransverse F z₀ b) := by
  apply Differentiable.fun_sum
  intro j _
  exact (logarithmicCoefficient_differentiable F hP hz₀ j).mul_const ((j : ℂ) ^ b)

@[simp] theorem actualTransverse_add {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F G : ActualSection τ γL γP d m P) (z₀ x : ℂ) (b : ℕ) :
    actualTransverse (F + G) z₀ b x =
      actualTransverse F z₀ b x + actualTransverse G z₀ b x := by
  simp only [actualTransverse, Submodule.coe_add, Polynomial.coeff_add,
    Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem actualTransverse_smul {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F : ActualSection τ γL γP d m P) (a z₀ x : ℂ) (b : ℕ) :
    actualTransverse (a • F) z₀ b x = a * actualTransverse F z₀ b x := by
  simp only [actualTransverse, Submodule.coe_smul, Polynomial.coeff_smul,
    Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A transverse expression is a linear function of the actual polynomial
section, before any choice of basis. -/
def actualTransverseLinear {τ γL γP : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (z₀ : ℂ) (b : ℕ) : ActualSection τ γL γP d m P →ₗ[ℂ] (ℂ → ℂ) where
  toFun F := actualTransverse F z₀ b
  map_add' F G := funext (fun x => actualTransverse_add F G z₀ x b)
  map_smul' a F := funext (fun x => actualTransverse_smul F a z₀ x b)

end
end Nagata.W20

end

section

namespace Nagata.W20
open scoped Topology BigOperators
open Nagata.CoefficientSpaces
noncomputable section

/-- The actual manuscript jet map on the concrete polynomial section space.
Its linearity follows from proved holomorphicity and differentiation rules. -/
def actualJetMap {τ γL γP : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (q : ℕ) :
    ActualSection τ γL γP d m P →ₗ[ℂ] (Nagata.Workers.W30.JetIndex q m → ℂ) where
  toFun F row := iteratedDeriv row.2.val (actualTransverse F z₀ row.1.val) 0
  map_add' F G := by
    funext row
    have hfun : actualTransverse (F + G) z₀ row.1.val =
        actualTransverse F z₀ row.1.val + actualTransverse G z₀ row.1.val :=
      funext (fun x => actualTransverse_add F G z₀ x row.1.val)
    rw [hfun, iteratedDeriv_add
      ((actualTransverse_differentiable F hP hz₀ row.1.val).analyticAt 0).contDiffAt
      ((actualTransverse_differentiable G hP hz₀ row.1.val).analyticAt 0).contDiffAt]
    rfl
  map_smul' a F := by
    funext row
    have hfun : actualTransverse (a • F) z₀ row.1.val =
        fun x => a * actualTransverse F z₀ row.1.val x :=
      funext (fun x => actualTransverse_smul F a z₀ x row.1.val)
    rw [hfun, iteratedDeriv_const_mul_field]
    rfl

end
end Nagata.W20

end

section

/-! The collision jet map on a genuine finite coefficient space. Matrix
entries are actual complex derivatives of fixed local basis expressions.
No injectivity, existence of geometric sections, or collision conclusion is
included in the definitions. Instantiation with the Wτ basis is separate. -/

namespace Nagata.W20

open Filter Metric
open scoped Topology BigOperators

noncomputable section

/-- The local scalar expression of the b-th transverse derivative, written
in a fixed finite family of actual holomorphic functions. -/
def transverseExpression {ι : Type*} [Fintype ι] {m : ℕ}
    (basis : ι → Fin m → ℂ → ℂ) (c : ι → ℂ) (b : Fin m) (z : ℂ) : ℂ :=
  ∑ i, c i * basis i b z

@[simp] theorem transverseExpression_smul {ι : Type*} [Fintype ι] {m : ℕ}
    (basis : ι → Fin m → ℂ → ℂ) (c : ι → ℂ) (a : ℂ) (b : Fin m) (z : ℂ) :
    transverseExpression basis (a • c) b z = a * transverseExpression basis c b z := by
  simp only [transverseExpression, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The manuscript's actual finite row shape, with entries obtained by
complex differentiation of the local basis functions. -/
def coefficientJetMap {ι : Type*} [Fintype ι] (q m : ℕ)
    (basis : ι → Fin m → ℂ → ℂ) :
    (ι → ℂ) →ₗ[ℂ] (Nagata.Workers.W30.JetIndex q m → ℂ) where
  toFun c row := ∑ i, c i * iteratedDeriv row.2.val (basis i row.1) 0
  map_add' c d := by
    funext row
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext row
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

end
end Nagata.W20

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LaurentCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic Laurent coefficients, integral transforms, and recurrences
-/

section

/-!
# Genuine analytic Laurent coefficients
-/

namespace Nagata.W09

open Complex Real Metric
open scoped Topology

/-- The actual kth Laurent coefficient obtained on the circle of radius r. -/
noncomputable def analyticLaurentCoeff (r : ℝ) (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ z in C(0, r), z ^ (-k - 1) * f z

theorem differentiableAt_laurentIntegrand {f : ℂ → ℂ}
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w => w ^ (-k - 1) * f w) z :=
  (differentiableAt_zpow.mpr (Or.inl hz)).mul (hf z hz)

theorem circleIntegrable_laurentIntegrand {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z) (k : ℤ) :
    CircleIntegrable (fun z => z ^ (-k - 1) * f z) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    exact hr.ne (by simpa [Metric.mem_sphere] using hz)
  exact (differentiableAt_laurentIntegrand hf k hz0).continuousAt.continuousWithinAt

theorem analyticLaurentCoeff_add {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (hg : ∀ z, z ≠ 0 → DifferentiableAt ℂ g z) (k : ℤ) :
    analyticLaurentCoeff r (f + g) k = analyticLaurentCoeff r f k + analyticLaurentCoeff r g k := by
  unfold analyticLaurentCoeff
  simp only [Pi.add_apply, mul_add]
  rw [circleIntegral.integral_add (circleIntegrable_laurentIntegrand hr hf k)
    (circleIntegrable_laurentIntegrand hr hg k), mul_add]

theorem analyticLaurentCoeff_smul (r : ℝ) (a : ℂ) (f : ℂ → ℂ) (k : ℤ) :
    analyticLaurentCoeff r (a • f) k = a * analyticLaurentCoeff r f k := by
  unfold analyticLaurentCoeff
  simp only [Pi.smul_apply, smul_eq_mul]
  have heq : (fun z : ℂ => z ^ (-k - 1) * (a * f z)) =
      (fun z => a * (z ^ (-k - 1) * f z)) := by
    funext z
    ring
  rw [heq, circleIntegral.integral_const_mul]
  ring

/-- Actual Laurent-coefficient extraction at radius one is a linear map on the
existing analytic automorphic-section space. -/
noncomputable def laurentCoefficientMap (τ : ℂ) (n : ℤ) (γ : ℂ) :
    Nagata.W08.automorphicSections τ n γ →ₗ[ℂ] (ℤ → ℂ) where
  toFun f k := analyticLaurentCoeff 1 f.val k
  map_add' f g := by
    funext k
    exact analyticLaurentCoeff_add zero_lt_one f.property.2.1 g.property.2.1 k
  map_smul' a f := by
    funext k
    exact analyticLaurentCoeff_smul 1 a f.val k

@[simp] theorem laurentCoefficientMap_apply (τ : ℂ) (n : ℤ) (γ : ℂ)
    (f : Nagata.W08.automorphicSections τ n γ) (k : ℤ) :
    laurentCoefficientMap τ n γ f k = analyticLaurentCoeff 1 f.val k := rfl

end Nagata.W09

end

section

namespace Nagata.W09

open Complex Metric MeasureTheory Filter
open scoped Topology

/-- Countable circle-integral exchange under an actual summable bound on the
circle. This is dominated convergence applied to the literal parametrization. -/
theorem hasSum_circleIntegral_of_summable_bound
    {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (F : ι → ℂ → ℂ) (f : ℂ → ℂ) (B : ι → ℝ)
    (hB : Summable B)
    (hcont : ∀ i, ContinuousOn (F i) (sphere 0 r))
    (hbound : ∀ i z, z ∈ sphere 0 r → ‖F i z‖ ≤ B i)
    (hsum : ∀ z, z ∈ sphere 0 r → HasSum (fun i => F i z) (f z)) :
    HasSum (fun i => ∮ z in C(0, r), F i z) (∮ z in C(0, r), f z) := by
  unfold circleIntegral
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => r * B i)
  · intro i
    exact ((hcont i).circleIntegrable hr.le).out.aestronglyMeasurable_restrict_uIoc
  · intro i
    exact ae_of_all _ fun θ _ => by
      simp only [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I,
        mul_one, norm_circleMap_zero, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hbound i _ (circleMap_mem_sphere 0 hr.le θ)) hr.le
  · exact ae_of_all _ fun _ _ => hB.mul_left r
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun θ _ =>
      (hsum _ (circleMap_mem_sphere 0 hr.le θ)).const_smul _

/-- Actual Laurent coefficients commute with a pointwise series whose weighted
terms have a summable uniform bound on the integration circle. -/
theorem hasSum_analyticLaurentCoeff_of_summable_bound
    {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (F : ι → ℂ → ℂ) (f : ℂ → ℂ) (k : ℤ) (B : ι → ℝ)
    (hB : Summable B)
    (hcont : ∀ i, ContinuousOn (F i) (sphere 0 r))
    (hbound : ∀ i z, z ∈ sphere 0 r → ‖z ^ (-k - 1) * F i z‖ ≤ B i)
    (hsum : ∀ z, z ∈ sphere 0 r → HasSum (fun i => F i z) (f z)) :
    HasSum (fun i => analyticLaurentCoeff r (F i) k) (analyticLaurentCoeff r f k) := by
  have hpow : ContinuousOn (fun z : ℂ => z ^ (-k - 1)) (sphere 0 r) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hr.ne (by simpa [Metric.mem_sphere] using hz)
    exact (differentiableAt_zpow.mpr (Or.inl hz0)).continuousAt.continuousWithinAt
  exact (hasSum_circleIntegral_of_summable_bound hr
    (fun i z => z ^ (-k - 1) * F i z) (fun z => z ^ (-k - 1) * f z) B hB
    (fun i => hpow.mul (hcont i)) hbound
    (fun z hz => (hsum z hz).mul_left _)).mul_left _

/-- The convenient unweighted version: a summable uniform bound for the original
series suffices for every fixed Laurent coefficient. -/
theorem hasSum_analyticLaurentCoeff_of_bound
    {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (F : ι → ℂ → ℂ) (f : ℂ → ℂ) (k : ℤ) (B : ι → ℝ)
    (hB : Summable B)
    (hcont : ∀ i, ContinuousOn (F i) (sphere 0 r))
    (hbound : ∀ i z, z ∈ sphere 0 r → ‖F i z‖ ≤ B i)
    (hsum : ∀ z, z ∈ sphere 0 r → HasSum (fun i => F i z) (f z)) :
    HasSum (fun i => analyticLaurentCoeff r (F i) k) (analyticLaurentCoeff r f k) := by
  apply hasSum_analyticLaurentCoeff_of_summable_bound hr F f k
    (fun i => r ^ (-k - 1) * B i) (hB.mul_left _) hcont
  · intro i z hz
    have hnorm : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    rw [norm_mul, norm_zpow, hnorm]
    exact mul_le_mul_of_nonneg_left (hbound i z hz) (zpow_pos hr _).le
  · exact hsum

/-- Every point on a positive-radius circle has an angle in one fixed compact
period; this permits the fixed-disk theta majorant to control the whole circle. -/
theorem exists_circle_angle_of_mem_sphere {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ sphere 0 r) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), circleMap 0 r θ = z := by
  have hmem : z ∈ circleMap 0 r '' Set.Ioc (0 : ℝ) (2 * Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_pos hr]
    exact hz
  exact hmem

end Nagata.W09

end

section

namespace Nagata.W09

open Complex Real Metric

/-- Agreement on the actual integration circle gives agreement of coefficients. -/
theorem analyticLaurentCoeff_congr {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ}
    (h : Set.EqOn f g (Metric.sphere 0 r)) (k : ℤ) :
    analyticLaurentCoeff r f k = analyticLaurentCoeff r g k := by
  unfold analyticLaurentCoeff
  congr 1
  apply circleIntegral.integral_congr hr
  intro z hz
  dsimp only
  rw [h hz]

/-- Change of parametrization for dilation by a real scalar. -/
theorem circleIntegral_scale_real (a r : ℝ) (f : ℂ → ℂ) :
    (∮ z in C(0, a * r), f z) =
      (a : ℂ) * ∮ z in C(0, r), f ((a : ℂ) * z) := by
  unfold circleIntegral
  calc
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi,
        (a : ℂ) * (deriv (circleMap 0 r) θ * f ((a : ℂ) * circleMap 0 r θ)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [deriv_circleMap, circleMap, zero_add,
        Complex.ofReal_mul, smul_eq_mul, mul_assoc]
    _ = _ := by
      simpa only [smul_eq_mul] using intervalIntegral.integral_const_mul (a : ℂ)
        (fun θ => deriv (circleMap 0 r) θ * f ((a : ℂ) * circleMap 0 r θ))

/-- Multiplication by z^(-n) shifts the actual Laurent coefficient index by n. -/
theorem analyticLaurentCoeff_zpow_mul {r : ℝ} (hr : 0 < r)
    (f : ℂ → ℂ) (n k : ℤ) :
    analyticLaurentCoeff r (fun z => z ^ (-n) * f z) k =
      analyticLaurentCoeff r f (k + n) := by
  unfold analyticLaurentCoeff
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    exact hr.ne (by simpa [Metric.mem_sphere] using hz)
  dsimp only
  rw [← mul_assoc, ← zpow_add₀ hz0]
  congr 2
  omega

/-- Dilation transforms the genuine circle coefficient by the corresponding
integer power. This identity itself does not require holomorphy. -/
theorem analyticLaurentCoeff_comp_pos_mul {a : ℝ} (ha : 0 < a)
    (r : ℝ) (f : ℂ → ℂ) (k : ℤ) :
    analyticLaurentCoeff r (fun z => f ((a : ℂ) * z)) k =
      (a : ℂ) ^ k * analyticLaurentCoeff (a * r) f k := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold analyticLaurentCoeff
  rw [circleIntegral_scale_real]
  have hfun : (fun z : ℂ => ((a : ℂ) * z) ^ (-k - 1) * f ((a : ℂ) * z)) =
      fun z => (a : ℂ) ^ (-k - 1) * (z ^ (-k - 1) * f ((a : ℂ) * z)) := by
    funext z
    rw [mul_zpow]
    ring
  rw [hfun, circleIntegral.integral_const_mul]
  have hpow : (a : ℂ) ^ k * (a : ℂ) * (a : ℂ) ^ (-k - 1) = 1 := by
    have hp : (a : ℂ) ^ k * (a : ℂ) = (a : ℂ) ^ (k + 1) := by
      rw [zpow_add₀ ha0, zpow_one]
    rw [hp, ← zpow_add₀ ha0]
    simp only [show k + 1 + (-k - 1) = 0 by omega, zpow_zero]
  calc
    _ = ((a : ℂ) ^ k * (a : ℂ) * (a : ℂ) ^ (-k - 1)) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C(0, r), z ^ (-k - 1) * f ((a : ℂ) * z)) := by rw [hpow, one_mul]
    _ = _ := by ring

end Nagata.W09

end

section

namespace Nagata.W09

open Complex Metric Set

/-- Cauchy-Goursat on a genuine closed annulus, specialized to functions
holomorphic on the whole punctured plane. -/
theorem circleIntegral_radius_eq_of_holomorphic_punctured
    {r R : ℝ} (hr : 0 < r) (hle : r ≤ R) {f : ℂ → ℂ}
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z) :
    (∮ z in C(0, R), f z) = ∮ z in C(0, r), f z := by
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle
    Set.countable_empty
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hz.2 (by simpa using hr)
    exact (hf z hz0).continuousAt.continuousWithinAt
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hz.1.2 (by simpa using hr.le)
    exact hf z hz0

/-- Laurent coefficients of a genuinely holomorphic punctured-plane function
are independent of the positive circle radius. -/
theorem analyticLaurentCoeff_radius_independent
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f : ℂ → ℂ}
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z) (k : ℤ) :
    analyticLaurentCoeff r f k = analyticLaurentCoeff s f k := by
  unfold analyticLaurentCoeff
  congr 1
  rcases le_total r s with hrs | hsr
  · exact (circleIntegral_radius_eq_of_holomorphic_punctured hr hrs
      (fun z hz => differentiableAt_laurentIntegrand hf k hz)).symm
  · exact circleIntegral_radius_eq_of_holomorphic_punctured hs hsr
      (fun z hz => differentiableAt_laurentIntegrand hf k hz)

end Nagata.W09

end

section

/-!
# Concrete coefficient sequences on one Laurent residue class
-/
namespace Nagata.W09

open Nagata.W08

variable {F : Type*} [CommGroupWithZero F]

/-- Extend the explicit orbit formula by zero outside the residue class of K. -/
noncomputable def supportedOrbitCoefficient (τ γ : F) (n K : ℤ) (c₀ : F) (k : ℤ) : F :=
  if n ∣ k - K then orbitValue τ γ n K c₀ ((k - K) / n) else 0

@[simp] theorem supportedOrbitCoefficient_initial (τ γ : F) (n K : ℤ) (c₀ : F) :
    supportedOrbitCoefficient τ γ n K c₀ K = c₀ := by
  simp [supportedOrbitCoefficient]

theorem supportedOrbitCoefficient_support (τ γ : F) (n K : ℤ) (c₀ : F) (k : ℤ)
    (h : supportedOrbitCoefficient τ γ n K c₀ k ≠ 0) : n ∣ k - K := by
  by_contra hdiv
  simp [supportedOrbitCoefficient, hdiv] at h

theorem supportedOrbitCoefficient_residue (τ γ : F) (n K : ℤ) (c₀ : F) (k : ℤ)
    (h : supportedOrbitCoefficient τ γ n K c₀ k ≠ 0) : k % n = K % n :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (supportedOrbitCoefficient_support τ γ n K c₀ k h))

theorem supportedOrbitCoefficient_on_orbit (τ γ : F) {n : ℤ} (hn : n ≠ 0)
    (K : ℤ) (c₀ : F) (p : ℤ) :
    supportedOrbitCoefficient τ γ n K c₀ (K + n * p) = orbitValue τ γ n K c₀ p := by
  have hdiff : K + n * p - K = n * p := by omega
  simp [supportedOrbitCoefficient, hdiff, Int.mul_ediv_cancel_left p hn]

end Nagata.W09

end

section

namespace Nagata.W09

open Complex Metric

/-- The multiplier equation gives the exact coefficient balance by genuine
circle integration. Positive real tau is the manuscript's actual parameter. -/
theorem analyticLaurentCoeff_balance_pos_real {τ : ℝ} (hτ : 0 < τ)
    (n : ℤ) (γ : ℂ) (f : Nagata.W08.automorphicSections (τ : ℂ) n γ) (k : ℤ) :
    (τ : ℂ) ^ k * analyticLaurentCoeff 1 f.val k =
      γ * analyticLaurentCoeff 1 f.val (k + n) := by
  have hcomp : analyticLaurentCoeff 1 (fun z => f.val ((τ : ℂ) * z)) k =
      γ * analyticLaurentCoeff 1 f.val (k + n) := by
    calc
      _ = analyticLaurentCoeff 1 (γ • (fun z => z ^ (-n) * f.val z)) k := by
        apply analyticLaurentCoeff_congr (by norm_num)
        intro z hz
        have hz0 : z ≠ 0 := by
          intro h
          subst z
          simp at hz
        simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using f.property.2.2 z hz0
      _ = γ * analyticLaurentCoeff 1 (fun z => z ^ (-n) * f.val z) k :=
        analyticLaurentCoeff_smul 1 γ _ k
      _ = γ * analyticLaurentCoeff 1 f.val (k + n) := by
        rw [analyticLaurentCoeff_zpow_mul zero_lt_one]
  have hdilate := analyticLaurentCoeff_comp_pos_mul hτ 1 f.val k
  rw [mul_one, analyticLaurentCoeff_radius_independent hτ zero_lt_one f.property.2.1 k] at hdilate
  exact hdilate.symm.trans hcomp

/-- The genuine analytic extraction map satisfies the exact source recurrence;
no recurrence is assumed as a field of the analytic section space. -/
theorem laurentCoefficientMap_recurrence_pos_real {τ : ℝ} (hτ : 0 < τ)
    (n : ℤ) (γ : ℂ) (hγ : γ ≠ 0)
    (f : Nagata.W08.automorphicSections (τ : ℂ) n γ) (k : ℤ) :
    laurentCoefficientMap (τ : ℂ) n γ f (k + n) =
      γ⁻¹ * (τ : ℂ) ^ k * laurentCoefficientMap (τ : ℂ) n γ f k := by
  exact Nagata.W08.recurrence_of_coefficient_balance (τ : ℂ) γ hγ n
    (fun j => analyticLaurentCoeff 1 f.val j)
    (analyticLaurentCoeff_balance_pos_real hτ n γ f) k

end Nagata.W09

end

section

namespace Nagata.W09

open Complex Metric

/-- The actual circle integral extracts precisely one Laurent monomial. -/
theorem analyticLaurentCoeff_monomial {r : ℝ} (hr : 0 < r) (j k : ℤ) :
    analyticLaurentCoeff r (fun z => z ^ j) k = if j = k then 1 else 0 := by
  unfold analyticLaurentCoeff
  have hi : (∮ z in C(0, r), z ^ (-k - 1) * z ^ j) =
      ∮ z in C(0, r), z ^ (j - k - 1) := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hr.ne (by simpa [Metric.mem_sphere] using hz)
    dsimp only
    rw [← zpow_add₀ hz0]
    congr 1
    omega
  rw [hi]
  by_cases hjk : j = k
  · subst j
    simp only [sub_self, zero_sub, zpow_neg_one]
    have hcircle : (∮ z in C(0, r), z⁻¹) = 2 * (Real.pi : ℂ) * Complex.I := by
      simpa only [sub_zero] using circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne'
    have hconst : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [hcircle, inv_mul_cancel₀ hconst]
    simp
  · rw [ite_eq_right hjk]
    have hne : j - k - 1 ≠ -1 := by omega
    have hcircle : (∮ z in C(0, r), z ^ (j - k - 1)) = 0 := by
      simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hne (0 : ℂ) 0 r
    rw [hcircle, mul_zero]

/-- Scalar Laurent monomials have their literal scalar as the extracted
coefficient, and zero in every other integer degree. -/
theorem analyticLaurentCoeff_smul_monomial {r : ℝ} (hr : 0 < r)
    (a : ℂ) (j k : ℤ) :
    analyticLaurentCoeff r (fun z => a * z ^ j) k = if j = k then a else 0 := by
  change analyticLaurentCoeff r (a • (fun z : ℂ => z ^ j)) k = _
  rw [analyticLaurentCoeff_smul, analyticLaurentCoeff_monomial hr]
  split <;> simp

end Nagata.W09

end

section

namespace Nagata.W09

/-- A genuine Laurent recurrence sequence is determined by its coefficients in
one complete residue interval. This proves uniqueness of coefficients, not
existence or injectivity of analytic Laurent expansion. -/
theorem laurent_recurrence_eq_of_thetaIndices
    {F : Type*} [CommGroupWithZero F] (τ γ : F) (hτ : τ ≠ 0) (hγ : γ ≠ 0)
    (U : ℝ) {n : ℤ} (hn : 0 < n) (c d : ℤ → F)
    (hc : ∀ k, c (k + n) = γ⁻¹ * τ ^ k * c k)
    (hd : ∀ k, d (k + n) = γ⁻¹ * τ ^ k * d k)
    (hinitial : ∀ K ∈ thetaIndices U n, c K = d K) : c = d := by
  funext k
  obtain ⟨K, hK, hres⟩ := exists_thetaIndex_modEq U hn k
  have hdiv : n ∣ k - K := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hres.symm)
  let p := (k - K) / n
  have hp : n * p = k - K := Int.mul_ediv_cancel_of_dvd hdiv
  have hkp : k = K + n * p := by omega
  rw [hkp, Nagata.W08.laurent_recurrence_all_int τ γ hτ hγ n c hc,
    Nagata.W08.laurent_recurrence_all_int τ γ hτ hγ n d hd, hinitial K hK]

end Nagata.W09

end

section

namespace Nagata.W09

open Complex Metric

theorem continuousOn_scalar_monomial_circle {r : ℝ} (hr : 0 < r)
    (a : ℂ) (j : ℤ) : ContinuousOn (fun z : ℂ => a * z ^ j) (sphere 0 r) := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    exact hr.ne (by simpa [Metric.mem_sphere] using hz)
  exact ((differentiableAt_const a).mul
    (differentiableAt_zpow.mpr (Or.inl hz0))).continuousAt.continuousWithinAt

/-- Coefficient extraction from a genuinely normally convergent Laurent-monomial
series is the sum of the literal coefficients in the matching integer degree. -/
theorem hasSum_analyticLaurentCoeff_of_monomial_series
    {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (a : ι → ℂ) (N : ι → ℤ) (f : ℂ → ℂ) (B : ι → ℝ)
    (hB : Summable B)
    (hbound : ∀ i z, z ∈ sphere 0 r → ‖a i * z ^ N i‖ ≤ B i)
    (hsum : ∀ z, z ∈ sphere 0 r → HasSum (fun i => a i * z ^ N i) (f z)) (k : ℤ) :
    HasSum (fun i => if N i = k then a i else 0) (analyticLaurentCoeff r f k) := by
  simpa only [analyticLaurentCoeff_smul_monomial hr] using
    hasSum_analyticLaurentCoeff_of_bound hr (fun i z => a i * z ^ N i) f k B hB
      (fun i => continuousOn_scalar_monomial_circle hr (a i) (N i)) hbound hsum

/-- With distinct exponents, the analytic coefficient equals the corresponding
coefficient of the actual convergent monomial series. -/
theorem analyticLaurentCoeff_monomial_series_at
    {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (a : ι → ℂ) (N : ι → ℤ) (hN : Function.Injective N)
    (f : ℂ → ℂ) (B : ι → ℝ) (hB : Summable B)
    (hbound : ∀ i z, z ∈ sphere 0 r → ‖a i * z ^ N i‖ ≤ B i)
    (hsum : ∀ z, z ∈ sphere 0 r → HasSum (fun i => a i * z ^ N i) (f z)) (i₀ : ι) :
    analyticLaurentCoeff r f (N i₀) = a i₀ := by
  have h := hasSum_analyticLaurentCoeff_of_monomial_series hr a N f B hB hbound hsum (N i₀)
  have hs : HasSum (fun i => if N i = N i₀ then a i else 0) (a i₀) := by
    have hz : ∀ i, i ≠ i₀ → (if N i = N i₀ then a i else 0) = 0 := by
      intro i hi
      exact ite_eq_right (fun heq => hi (hN heq))
    simpa only [ite_true, if_true] using hasSum_single i₀ hz
  exact h.unique hs

/-- No analytic coefficient outside the actual exponent range can occur. -/
theorem analyticLaurentCoeff_monomial_series_eq_zero
    {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (a : ι → ℂ) (N : ι → ℤ) (f : ℂ → ℂ) (B : ι → ℝ) (hB : Summable B)
    (hbound : ∀ i z, z ∈ sphere 0 r → ‖a i * z ^ N i‖ ≤ B i)
    (hsum : ∀ z, z ∈ sphere 0 r → HasSum (fun i => a i * z ^ N i) (f z))
    (k : ℤ) (hk : k ∉ Set.range N) : analyticLaurentCoeff r f k = 0 := by
  have h := hasSum_analyticLaurentCoeff_of_monomial_series hr a N f B hB hbound hsum k
  have hz : (fun i => if N i = k then a i else 0) = fun _ => (0 : ℂ) := by
    funext i
    exact ite_eq_right (fun heq => hk ⟨i, heq⟩)
  rw [hz] at h
  exact h.unique hasSum_zero

end Nagata.W09

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionBases
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coefficient, residue-class, and degree-zero bases of section spaces
-/

section

/-! Generic finite-coefficient basis assembly for Section 2.
The coefficient map and its injectivity remain explicit inputs. Surjectivity
is proved from actual vectors having the coordinate delta values; no dimension
or unexplained basis assumption is introduced. -/
noncomputable section
open scoped BigOperators
open Module
namespace Nagata.Workers.W10

variable {R V I : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [Fintype I] [DecidableEq I]

/-- Delta-valued coefficient vectors give every finite coefficient array. -/
theorem coefficientMap_surjective (c : V →ₗ[R] (I → R)) (v : I → V)
    (hv : ∀ i, c (v i) = Pi.single i 1) : Function.Surjective c := by
  intro a
  refine ⟨∑ i, a i • v i, ?_⟩
  ext j
  simp [map_sum, hv, Pi.single_apply]

/-- Injectivity and checked delta coefficient values produce a linear equivalence. -/
def coefficientEquiv (c : V →ₗ[R] (I → R)) (hc : Function.Injective c)
    (v : I → V) (hv : ∀ i, c (v i) = Pi.single i 1) : V ≃ₗ[R] (I → R) :=
  LinearEquiv.ofBijective c ⟨hc, coefficientMap_surjective c v hv⟩

/-- The basis is constructed from the proved equivalence, not supplied as data. -/
def basisFromCoefficients (c : V →ₗ[R] (I → R)) (hc : Function.Injective c)
    (v : I → V) (hv : ∀ i, c (v i) = Pi.single i 1) : Basis I R V :=
  (Pi.basisFun R I).map (coefficientEquiv c hc v hv).symm

/-- Its actual vectors are exactly the specified coefficient-delta vectors. -/
@[simp] theorem basisFromCoefficients_apply
    (c : V →ₗ[R] (I → R)) (hc : Function.Injective c)
    (v : I → V) (hv : ∀ i, c (v i) = Pi.single i 1) (i : I) :
    basisFromCoefficients c hc v hv i = v i := by
  apply (coefficientEquiv c hc v hv).injective
  change coefficientEquiv c hc v hv
    ((coefficientEquiv c hc v hv).symm (Pi.basisFun R I i)) = c (v i)
  rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply, hv]

end Nagata.Workers.W10

end
end

section

/-! Genuine constant sections and the degree-zero coefficient block.
Its exhaustion proof is conditional only on actual Laurent injectivity,
automorphy recurrence, and the constant-section coefficient computation. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W08

/-- A genuine constant section on C*, represented by zero extension at zero. -/
def normalizedConstantSection (τ : ℂ) (hτ : τ ≠ 0) (a : ℂ) :
    automorphicSections τ 0 1 :=
  sectionOfFunction hτ (fun _ => a) (fun _ _ => differentiableAt_const a)
    (by intro z hz; simp)

@[simp] theorem normalizedConstantSection_apply (τ : ℂ) (hτ : τ ≠ 0) (a : ℂ)
    {z : ℂ} (hz : z ≠ 0) : (normalizedConstantSection τ hτ a).val z = a :=
  sectionOfFunction_apply hτ _ _ _ hz

end Nagata.Workers.W10

end
end

section

noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W08 Nagata.W09

/-- Restrict an actual coefficient map to the manuscript's finite residue interval. -/
def residueCoefficientMap {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (C : V →ₗ[ℂ] (ℤ → ℂ)) (U : ℝ) (n : ℤ) :
    V →ₗ[ℂ] (thetaIndices U n → ℂ) where
  toFun f K := C f K.val
  map_add' f g := by ext K; simp
  map_smul' a f := by ext K; simp

/-- Recurrence determination turns analytic uniqueness of all Laurent coefficients
into injectivity of the finitely many residue coefficients. -/
theorem residueCoefficientMap_injective {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (C : V →ₗ[ℂ] (ℤ → ℂ)) (hC : Function.Injective C)
    (τ γ : ℂ) (hτ : τ ≠ 0) (hγ : γ ≠ 0) (U : ℝ) {n : ℤ} (hn : 0 < n)
    (hrec : ∀ f k, C f (k + n) = γ⁻¹ * τ ^ k * C f k) :
    Function.Injective (residueCoefficientMap C U n) := by
  intro f g h
  apply hC
  apply laurent_recurrence_eq_of_thetaIndices τ γ hτ hγ U hn
    (C f) (C g) (hrec f) (hrec g)
  intro K hK
  exact congrFun h ⟨K, hK⟩

end Nagata.Workers.W10

end
end

section

/-! Nonzero diagonal normalization for actual centered theta coefficients. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W09

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- Divide each actual residue coefficient by its nonzero normalization scalar. -/
def normalizedResidueMap (C : V →ₗ[ℂ] (ℤ → ℂ)) (U : ℝ) (n : ℤ)
    (a : thetaIndices U n → ℂ) : V →ₗ[ℂ] (thetaIndices U n → ℂ) where
  toFun f K := (a K)⁻¹ * C f K.val
  map_add' f g := by ext K; simp [mul_add]
  map_smul' b f := by ext K; simp [mul_left_comm]

theorem normalizedResidueMap_injective (C : V →ₗ[ℂ] (ℤ → ℂ))
    (U : ℝ) (n : ℤ) (a : thetaIndices U n → ℂ)
    (ha : ∀ K, a K ≠ 0)
    (hc : Function.Injective (residueCoefficientMap C U n)) :
    Function.Injective (normalizedResidueMap C U n a) := by
  intro f g h
  apply hc
  ext K
  have he := congrFun h K
  change (a K)⁻¹ * C f K.val = (a K)⁻¹ * C g K.val at he
  exact mul_left_cancel₀ (inv_ne_zero (ha K)) he

/-- Orbit support and the diagonal coefficient imply the full finite delta
identity, since the chosen indices have distinct residues. -/
theorem normalizedResidueMap_delta (C : V →ₗ[ℂ] (ℤ → ℂ))
    (τ γ : ℂ) (U : ℝ) (n : ℤ) (a : thetaIndices U n → ℂ)
    (ha : ∀ K, a K ≠ 0) (theta : thetaIndices U n → V)
    (hcoeff : ∀ K k, C (theta K) k = supportedOrbitCoefficient τ γ n K.val (a K) k)
    (K : thetaIndices U n) :
    normalizedResidueMap C U n a (theta K) = Pi.single K 1 := by
  classical
  ext L
  change (a L)⁻¹ * C (theta K) L.val = _
  rw [hcoeff]
  by_cases hLK : L = K
  · subst L
    simp [supportedOrbitCoefficient_initial, ha]
  · have hz : supportedOrbitCoefficient τ γ n K.val (a K) L.val = 0 := by
      by_contra hne
      have he := thetaIndices_residue_injective L.property K.property
        (supportedOrbitCoefficient_residue τ γ n K.val (a K) L.val hne)
      exact hLK (Subtype.ext he)
    simp [hz, hLK]

/-- The actual centered vectors themselves form a basis. No rescaling of the
vectors is needed; normalization occurs only in coefficient extraction. -/
def basisFromSupportedOrbits (C : V →ₗ[ℂ] (ℤ → ℂ))
    (τ γ : ℂ) (U : ℝ) (n : ℤ) (a : thetaIndices U n → ℂ)
    (ha : ∀ K, a K ≠ 0)
    (hc : Function.Injective (residueCoefficientMap C U n))
    (theta : thetaIndices U n → V)
    (hcoeff : ∀ K k, C (theta K) k = supportedOrbitCoefficient τ γ n K.val (a K) k) :
    Basis (thetaIndices U n) ℂ V :=
  basisFromCoefficients (normalizedResidueMap C U n a)
    (normalizedResidueMap_injective C U n a ha hc) theta
    (normalizedResidueMap_delta C τ γ U n a ha theta hcoeff)

@[simp] theorem basisFromSupportedOrbits_apply (C : V →ₗ[ℂ] (ℤ → ℂ))
    (τ γ : ℂ) (U : ℝ) (n : ℤ) (a : thetaIndices U n → ℂ)
    (ha : ∀ K, a K ≠ 0)
    (hc : Function.Injective (residueCoefficientMap C U n))
    (theta : thetaIndices U n → V)
    (hcoeff : ∀ K k, C (theta K) k = supportedOrbitCoefficient τ γ n K.val (a K) k)
    (K : thetaIndices U n) : basisFromSupportedOrbits C τ γ U n a ha hc theta hcoeff K = theta K :=
  basisFromCoefficients_apply _ _ _ _ K

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial coefficient blocks with positive and zero degrees
-/

section

/-! Actual polynomials with bounded degree and prescribed coefficient submodules.
The product decomposition and basis assembly are proved from coefficient extensionality. -/
noncomputable section
open scoped BigOperators
open Module
namespace Nagata.Workers.W10
variable {R A : Type*} [Semiring R] [Semiring A] [Module R A]

/-- Genuine bounded polynomials, with each coefficient in its specified submodule. -/
def boundedCoefficientPolynomials (u : ℕ) (S : ℕ → Submodule R A) :
    Submodule R (Polynomial A) where
  carrier := {F | (∀ j, u < j → F.coeff j = 0) ∧ ∀ j, F.coeff j ∈ S j}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro F G hF hG
    constructor
    · intro j hj; simp [Polynomial.coeff_add, hF.1 j hj, hG.1 j hj]
    · intro j; simpa using (S j).add_mem (hF.2 j) (hG.2 j)
  smul_mem' := by
    intro a F hF
    constructor
    · intro j hj; simp [Polynomial.coeff_smul, hF.1 j hj]
    · intro j; simpa using (S j).smul_mem a (hF.2 j)

/-- Read the complete finite tuple of actual coefficients. -/
def boundedPolynomialCoordinates (u : ℕ) (S : ℕ → Submodule R A) :
    boundedCoefficientPolynomials u S →ₗ[R] ((j : Fin (u + 1)) → S j.val) where
  toFun F j := ⟨F.val.coeff j.val, F.property.2 j.val⟩
  map_add' F G := by ext j; simp
  map_smul' a F := by ext j; simp

theorem boundedPolynomialCoordinates_injective (u : ℕ) (S : ℕ → Submodule R A) :
    Function.Injective (boundedPolynomialCoordinates u S) := by
  intro F G h
  apply Subtype.ext
  apply Polynomial.ext
  intro j
  by_cases hj : j ≤ u
  · exact congrArg Subtype.val (congrFun h ⟨j, by omega⟩)
  · rw [F.property.1 j (by omega), G.property.1 j (by omega)]

/-- Synthesize the polynomial from its finite tuple of actual coefficients. -/
def finiteCoefficientPolynomial (u : ℕ) (S : ℕ → Submodule R A)
    (a : (j : Fin (u + 1)) → S j.val) : Polynomial A :=
  ∑ j, Polynomial.monomial j.val (a j).val

@[simp] theorem finiteCoefficientPolynomial_coeff (u : ℕ) (S : ℕ → Submodule R A)
    (a : (j : Fin (u + 1)) → S j.val) (j : Fin (u + 1)) :
    (finiteCoefficientPolynomial u S a).coeff j.val = (a j).val := by
  classical
  simp [finiteCoefficientPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Fin.val_inj]

theorem finiteCoefficientPolynomial_coeff_above (u : ℕ) (S : ℕ → Submodule R A)
    (a : (j : Fin (u + 1)) → S j.val) (k : ℕ) (hk : u < k) :
    (finiteCoefficientPolynomial u S a).coeff k = 0 := by
  classical
  rw [finiteCoefficientPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  apply Polynomial.coeff_monomial_of_ne
  omega

theorem boundedPolynomialCoordinates_surjective (u : ℕ) (S : ℕ → Submodule R A) :
    Function.Surjective (boundedPolynomialCoordinates u S) := by
  intro a
  have hmem : finiteCoefficientPolynomial u S a ∈ boundedCoefficientPolynomials u S := by
    constructor
    · exact finiteCoefficientPolynomial_coeff_above u S a
    · intro k
      by_cases hk : k ≤ u
      · have he := finiteCoefficientPolynomial_coeff u S a ⟨k, by omega⟩
        rw [he]
        exact (a ⟨k, by omega⟩).property
      · rw [finiteCoefficientPolynomial_coeff_above u S a k (by omega)]
        exact (S k).zero_mem
  refine ⟨⟨finiteCoefficientPolynomial u S a, hmem⟩, ?_⟩
  ext j
  exact finiteCoefficientPolynomial_coeff u S a j

/-- The direct product description is a proved linear equivalence. -/
def boundedPolynomialEquiv (u : ℕ) (S : ℕ → Submodule R A) :
    boundedCoefficientPolynomials u S ≃ₗ[R] ((j : Fin (u + 1)) → S j.val) :=
  LinearEquiv.ofBijective (boundedPolynomialCoordinates u S)
    ⟨boundedPolynomialCoordinates_injective u S, boundedPolynomialCoordinates_surjective u S⟩

/-- Bases of coefficient subspaces assemble into a basis of genuine polynomials. -/
def boundedPolynomialBasis (u : ℕ) (S : ℕ → Submodule R A)
    (I : Fin (u + 1) → Type*) (b : ∀ j, Basis (I j) R (S j.val)) :
    Basis (Σ j, I j) R (boundedCoefficientPolynomials u S) :=
  (Pi.basis b).map (boundedPolynomialEquiv u S).symm

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaExponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Theta exponents, normalization, and individual terms
-/

section

/-!
# Arithmetic estimates for the normalized theta exponent
-/

noncomputable section

namespace Nagata.W07

/-- Exponent of the theta parameter, with `a = K - U`. -/
def thetaExponent (n a p : ℝ) : ℝ := p * a + n * p * (p - 1) / 2

/-- Distance of the selected exponent from the two endpoints. -/
def thetaMargin (n a : ℝ) : ℝ := min a (n - a)

theorem thetaMargin_pos {n a : ℝ} (ha : 0 < a) (han : a < n) :
    0 < thetaMargin n a := by
  exact lt_min ha (sub_pos.mpr han)

/-- The quadratic bound is valid for real indices, before using integrality. -/
theorem thetaExponent_quadratic_lower (n a p : ℝ) :
    thetaMargin n a * |p| + n * |p| * (|p| - 1) / 2 ≤
      thetaExponent n a p := by
  by_cases hp : 0 ≤ p
  · rw [abs_of_nonneg hp]
    have h := mul_le_mul_of_nonneg_right (min_le_left a (n - a)) hp
    unfold thetaMargin thetaExponent
    nlinarith
  · have hp' : p ≤ 0 := le_of_lt (lt_of_not_ge hp)
    rw [abs_of_nonpos hp']
    have h := mul_le_mul_of_nonneg_right (min_le_right a (n - a))
      (neg_nonneg.mpr hp')
    unfold thetaMargin thetaExponent
    nlinarith

/-- Both positive and negative integer indices have the manuscript's linear bound. -/
theorem thetaExponent_integer_lower {n a : ℝ} (hn : 0 ≤ n) (p : ℤ) :
    thetaMargin n a * |(p : ℝ)| ≤ thetaExponent n a (p : ℝ) := by
  by_cases hp : p = 0
  · subst p
    simp [thetaExponent]
  · have habs : 1 ≤ |(p : ℝ)| := by
      rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero (R := ℝ) hp with h | h
      · rw [abs_of_nonpos (by linarith : (p : ℝ) ≤ 0)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ (p : ℝ))]
        exact h
    have hquad : 0 ≤ n * |(p : ℝ)| * (|(p : ℝ)| - 1) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hn (abs_nonneg _))
        (sub_nonneg.mpr habs)) (by norm_num)
    exact le_trans (by linarith) (thetaExponent_quadratic_lower n a (p : ℝ))

end Nagata.W07

end
end

section

noncomputable section

namespace Nagata.W07

/-- Real cast of the exact integer-valued Laurent exponent. -/
theorem laurentExponent_cast_real (n K p : ℤ) :
    (Nagata.W08.laurentExponent n K p : ℝ) =
      (p : ℝ) * (K : ℝ) + (n : ℝ) * (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  have ht : (2 : ℝ) * (Nagata.W08.triangular p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    exact_mod_cast Nagata.W08.two_mul_triangular p
  have ht' : (Nagata.W08.triangular p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    linarith
  simp only [Nagata.W08.laurentExponent, Int.cast_add, Int.cast_mul, ht']
  ring

/-- Cancellation of the normalization and moving-center exponents is exact. -/
theorem normalized_exponent_identity (n K p : ℤ) (σ x₀ : ℝ) :
    -x₀ * (K : ℝ) + (-σ * (p : ℝ) + (Nagata.W08.laurentExponent n K p : ℝ)) +
      x₀ * ((K + n * p : ℤ) : ℝ) =
      thetaExponent (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ)) (p : ℝ) := by
  rw [laurentExponent_cast_real]
  simp only [Int.cast_add, Int.cast_mul, thetaExponent]
  ring

end Nagata.W07

end
end

section

/-!
# Actual normalized theta summands and their uniform majorant
-/

noncomputable section

namespace Nagata.W07

/-- The actual normalized Laurent summand in logarithmic local coordinates. -/
def normalizedThetaTerm (n a K : ℝ) (ε : ℂ) (τ : ℝ) (p : ℤ) (x : ℂ) : ℂ :=
  ε ^ (-p) * ((τ ^ thetaExponent n a (p : ℝ) : ℝ) : ℂ) *
    Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x)

/-- The candidate order-`c` derivative summand, with its explicit frequency factor. -/
def normalizedThetaDerivativeTerm (n a K : ℝ) (ε : ℂ) (τ : ℝ)
    (c : ℕ) (p : ℤ) (x : ℂ) : ℂ :=
  (((K + n * (p : ℝ) : ℝ) : ℂ) ^ c) * normalizedThetaTerm n a K ε τ p x

@[simp] theorem normalizedThetaTerm_zero (n a K : ℝ) (ε : ℂ) (τ : ℝ) (x : ℂ) :
    normalizedThetaTerm n a K ε τ 0 x = Complex.exp ((K : ℂ) * x) := by
  simp [normalizedThetaTerm, thetaExponent]

@[simp] theorem normalizedThetaDerivativeTerm_zero_order
    (n a K : ℝ) (ε : ℂ) (τ : ℝ) (p : ℤ) (x : ℂ) :
    normalizedThetaDerivativeTerm n a K ε τ 0 p x =
      normalizedThetaTerm n a K ε τ p x := by
  simp [normalizedThetaDerivativeTerm]

@[simp] theorem normalizedThetaDerivativeTerm_zero_index
    (n a K : ℝ) (ε : ℂ) (τ : ℝ) (c : ℕ) (x : ℂ) :
    normalizedThetaDerivativeTerm n a K ε τ c 0 x =
      (K : ℂ) ^ c * Complex.exp ((K : ℂ) * x) := by
  simp [normalizedThetaDerivativeTerm]

theorem natAbs_real (p : ℤ) : (p.natAbs : ℝ) = |(p : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The real power factor of a normalized summand is bounded by a geometric power. -/
theorem theta_power_le_geometric {n a τ : ℝ} (hn : 0 ≤ n)
    (hτ : 0 < τ) (hτone : τ ≤ 1) (p : ℤ) :
    τ ^ thetaExponent n a (p : ℝ) ≤ (τ ^ thetaMargin n a) ^ p.natAbs := by
  have h := Real.rpow_le_rpow_of_exponent_ge hτ hτone
    (thetaExponent_integer_lower (a := a) hn p)
  calc
    _ ≤ τ ^ (thetaMargin n a * |(p : ℝ)|) := h
    _ = (τ ^ thetaMargin n a) ^ p.natAbs := by
      rw [← natAbs_real p, Real.rpow_mul_natCast hτ.le]

/-- The frequency of either the positive or negative index has the same bound. -/
theorem theta_frequency_le {n : ℝ} (hn : 0 ≤ n) (K : ℝ) (p : ℤ) :
    |K + n * (p : ℝ)| ≤ |K| + n * (p.natAbs : ℝ) := by
  calc
    _ ≤ |K| + |n * (p : ℝ)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_of_nonneg hn, natAbs_real]

end Nagata.W07

end
end

section

/-!
# Exact normalization of the Laurent coefficients
-/

noncomputable section

namespace Nagata.W07

/-- Integer powers of a positive real power, viewed in the complex field. -/
theorem complex_rpow_zpow {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) (p : ℤ) :
    (((τ ^ s : ℝ) : ℂ) ^ p) = ((τ ^ (s * (p : ℝ)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_zpow, ← Real.rpow_mul_intCast hτ]

/-- The coefficient chosen in the manuscript, before evaluating at the moving center. -/
def normalizedLaurentCoefficient (τ σ x₀ : ℝ) (ε : ℂ) (n K p : ℤ) : ℂ :=
  ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) * ε ^ (-p) *
    ((τ ^ (-σ * (p : ℝ) + (Nagata.W08.laurentExponent n K p : ℝ)) : ℝ) : ℂ)

@[simp] theorem normalizedLaurentCoefficient_zero
    (τ σ x₀ : ℝ) (ε : ℂ) (n K : ℤ) :
    normalizedLaurentCoefficient τ σ x₀ ε n K 0 =
      ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) := by
  simp [normalizedLaurentCoefficient]

theorem normalizedLaurentCoefficient_eq_orbitValue {τ : ℝ} (hτ : 0 < τ)
    (σ x₀ : ℝ) (ε : ℂ) (n K p : ℤ) :
    normalizedLaurentCoefficient τ σ x₀ ε n K p =
      Nagata.W08.orbitValue (τ : ℂ) (ε * ((τ ^ σ : ℝ) : ℂ)) n K
        ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) p := by
  unfold Nagata.W08.orbitValue
  rw [mul_zpow, complex_rpow_zpow hτ.le, ← Complex.ofReal_zpow, ← Real.rpow_intCast]
  simp only [normalizedLaurentCoefficient, Real.rpow_add hτ, Complex.ofReal_mul,
    Int.cast_neg, mul_neg, neg_mul]
  ring

/-- Evaluating the propagated coefficient at `z₀*exp x`, with `z₀=τ^x₀`,
gives exactly the normalized summand used in the analytic estimates. -/
theorem normalizedLaurentCoefficient_eval {τ : ℝ} (hτ : 0 < τ)
    (σ x₀ : ℝ) (ε x : ℂ) (n K p : ℤ) :
    normalizedLaurentCoefficient τ σ x₀ ε n K p *
        (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) ^ (K + n * p) =
      normalizedThetaTerm (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ))
        (K : ℝ) ε τ p x := by
  have hscalar : τ ^ (-x₀ * (K : ℝ)) *
      τ ^ (-σ * (p : ℝ) + (Nagata.W08.laurentExponent n K p : ℝ)) *
        τ ^ (x₀ * ((K + n * p : ℤ) : ℝ)) =
      τ ^ thetaExponent (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ)) (p : ℝ) := by
    rw [← Real.rpow_add hτ, ← Real.rpow_add hτ, normalized_exponent_identity]
  calc
    _ = ε ^ (-p) *
        ((τ ^ (-x₀ * (K : ℝ)) *
          τ ^ (-σ * (p : ℝ) + (Nagata.W08.laurentExponent n K p : ℝ)) *
            τ ^ (x₀ * ((K + n * p : ℤ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((K + n * p : ℤ) : ℂ) * x) := by
      simp only [normalizedLaurentCoefficient, mul_zpow, complex_rpow_zpow hτ.le,
        ← Complex.exp_int_mul, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [hscalar]
      simp only [normalizedThetaTerm, Int.cast_add, Int.cast_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_intCast]

/--
The equivalent termwise normalization in logarithmic coordinates.
-/
theorem normalizedThetaTerm_shift {τ : ℝ} (hτ : 0 < τ)
    (n a K x₀ : ℝ) (ε x : ℂ) (p : ℤ) :
    ((τ ^ (-x₀ * K) : ℝ) : ℂ) *
        normalizedThetaTerm n a K ε τ p (((x₀ * Real.log τ : ℝ) : ℂ) + x) =
      normalizedThetaTerm n (a + x₀ * n) K ε τ p x := by
  have hexp : Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) *
      (((x₀ * Real.log τ : ℝ) : ℂ) + x)) =
      ((τ ^ (x₀ * (K + n * (p : ℝ))) : ℝ) : ℂ) *
        Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x) := by
    rw [mul_add, Complex.exp_add, Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hpowers : τ ^ (-x₀ * K) * τ ^ thetaExponent n a (p : ℝ) *
      τ ^ (x₀ * (K + n * (p : ℝ))) =
      τ ^ thetaExponent n (a + x₀ * n) (p : ℝ) := by
    rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1
    unfold thetaExponent
    ring
  calc
    _ = ε ^ (-p) *
        ((τ ^ (-x₀ * K) * τ ^ thetaExponent n a (p : ℝ) *
          τ ^ (x₀ * (K + n * (p : ℝ))) : ℝ) : ℂ) *
          Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x) := by
      unfold normalizedThetaTerm
      rw [hexp]
      simp only [Complex.ofReal_mul]
      ring
    _ = _ := by rw [hpowers]; rfl

/-- Real rescaling used for the selected starting coefficient is strictly positive. -/
theorem normalization_scalar_pos {τ : ℝ} (hτ : 0 < τ) (x₀ : ℝ) (K : ℤ) :
    0 < τ ^ (-x₀ * (K : ℝ)) := Real.rpow_pos_of_pos hτ _

/-- In particular, the normalized starting coefficient is nonzero in the complex field. -/
theorem normalization_scalar_ne_zero {τ : ℝ} (hτ : 0 < τ) (x₀ : ℝ) (K : ℤ) :
    ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (normalization_scalar_pos hτ x₀ K).ne'

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace Nagata.W22

/-!
# Theta series, normal convergence, and derivatives
-/

section
open Nagata.W07

/-- An explicit summable majorant for all integer indices on a fixed disk. -/
def thetaDiskMajorant (n K R z : ℝ) (c : ℕ) (p : ℤ) : ℝ :=
  Real.exp (|K| * R) * (|K| + n * (p.natAbs : ℝ)) ^ c * z ^ p.natAbs

end

section

open Filter Topology

open Nagata.W07

/-- Exactly the bilateral exponential series of equation `eq:normalized-theta`. -/
def normalizedThetaSeries (n a K : ℝ) (ε : ℂ) (τ : ℝ) (x : ℂ) : ℂ :=
  ∑' p : ℤ, normalizedThetaTerm n a K ε τ p x

/-- Sum of the explicit derivative summands. Identification with the derivative
of `normalizedThetaSeries` is recorded separately. -/
def normalizedThetaDerivativeSeries (n a K : ℝ) (ε : ℂ) (τ : ℝ)
    (c : ℕ) (x : ℂ) : ℂ :=
  ∑' p : ℤ, normalizedThetaDerivativeTerm n a K ε τ c p x

@[simp] theorem normalizedThetaDerivativeSeries_zero (n a K : ℝ) (ε : ℂ)
    (τ : ℝ) (x : ℂ) :
    normalizedThetaDerivativeSeries n a K ε τ 0 x = normalizedThetaSeries n a K ε τ x := by
  simp [normalizedThetaDerivativeSeries, normalizedThetaSeries]

end

/-! Actual normal convergence on a fixed disk, for the parameter range eventually
used in the theta degeneration. This supports integration on a compact contour. -/
open Filter Topology

end Nagata.W22

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_GaussianBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Gaussian bounds and fixed-parameter theta convergence
-/

section

/-! Fixed-parameter Gaussian bounds. A global completed-square estimate removes
any small-parameter restriction; all real linear coefficients are allowed. -/
noncomputable section
namespace Nagata.W02

def gaussianConstant (c C : ℝ) : ℝ := (C + 1) ^ 2 / (4 * c)

/-- Completed square with a spare linear decay of slope one. -/
theorem gaussian_exponent_le (c C t : ℝ) (hc : 0 < c) :
    -c * t ^ 2 + C * t ≤ gaussianConstant c C - t := by
  have hid : c * gaussianConstant c C = (C + 1) ^ 2 / 4 := by
    unfold gaussianConstant
    field_simp
  apply le_of_mul_le_mul_left (a := c) _ hc
  nlinarith [sq_nonneg (c * t - (C + 1) / 2)]

/-- Global explicit exponential majorant, independent of the index. -/
theorem gaussian_exp_le (c C t : ℝ) (hc : 0 < c) :
    Real.exp (-c * t ^ 2 + C * t) ≤
      Real.exp (gaussianConstant c C) * Real.exp (-t) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa [sub_eq_add_neg] using gaussian_exponent_le c C t hc)

/-- Any polynomially weighted Gaussian with arbitrary linear perturbation is
summable on natural numbers; the index zero is included. -/
theorem summable_pow_mul_gaussian (c C : ℝ) (N : ℕ) (hc : 0 < c) :
    Summable (fun t : ℕ => (t : ℝ) ^ N * Real.exp (-c * (t : ℝ) ^ 2 + C * t)) := by
  have hsum := (Real.summable_pow_mul_exp_neg_nat_mul N (show (0 : ℝ) < 1 by norm_num)).mul_left
    (Real.exp (gaussianConstant c C))
  apply hsum.of_nonneg_of_le
  · intro t
    positivity
  · intro t
    have hb := mul_le_mul_of_nonneg_left (gaussian_exp_le c C (t : ℝ) hc)
      (pow_nonneg (Nat.cast_nonneg t) N)
    simpa only [one_mul, neg_mul, mul_neg_one, neg_one_mul, mul_comm, mul_left_comm, mul_assoc] using hb

end Nagata.W02

end
end

section

/-! Gaussian disk bounds for the literal normalized theta summands. All fixed
0<τ<1 are covered, and the multiplier may be any nonzero complex number. -/
noncomputable section
namespace Nagata.W02
open Nagata.W07

def thetaGaussianDecay (n τ : ℝ) : ℝ := -Real.log τ * n / 2

def thetaGaussianLinear (n a τ R : ℝ) (ε : ℂ) : ℝ :=
  Real.log τ * (thetaMargin n a - n / 2) + n * R + |Real.log ‖ε‖|

def thetaGaussianMajorant (n a K τ R : ℝ) (ε : ℂ) (N : ℕ) (p : ℤ) : ℝ :=
  Real.exp (|K| * R) * (|K| + n) ^ N *
    Real.exp (-thetaGaussianDecay n τ * (p.natAbs : ℝ) ^ 2 +
      (thetaGaussianLinear n a τ R ε + N) * (p.natAbs : ℝ))

theorem thetaGaussianDecay_pos {n τ : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hτ1 : τ < 1) :
    0 < thetaGaussianDecay n τ := by
  have hl : Real.log τ < 0 := Real.log_neg hτ hτ1
  exact div_pos (mul_pos (neg_pos.mpr hl) hn) (by norm_num)

/-- General nonzero multipliers cost only a linear exponential in |p|. -/
theorem norm_zpow_le_exp_natAbs (ε : ℂ) (hε : ε ≠ 0) (p : ℤ) :
    ‖ε ^ (-p)‖ ≤ Real.exp (|Real.log ‖ε‖| * (p.natAbs : ℝ)) := by
  rw [norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (norm_pos_iff.mpr hε)]
  apply Real.exp_le_exp.mpr
  rw [Int.cast_neg, natAbs_real]
  calc
    Real.log ‖ε‖ * -(p : ℝ) ≤ |Real.log ‖ε‖ * -(p : ℝ)| := le_abs_self _
    _ = |Real.log ‖ε‖| * |(p : ℝ)| := by rw [abs_mul, abs_neg]

/-- Affine frequency weights are absorbed into a linear exponential. -/
theorem affine_frequency_pow_le (A n t : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    (A + n * t) ^ N ≤ (A + n) ^ N * Real.exp ((N : ℝ) * t) := by
  have hbase : A + n * t ≤ (A + n) * Real.exp t := by
    calc
      A + n * t ≤ (A + n) * (t + 1) := by nlinarith
      _ ≤ (A + n) * Real.exp t :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (add_nonneg hA hn)
  have hp := pow_le_pow_left₀ (add_nonneg hA (mul_nonneg hn ht)) hbase N
  simpa only [mul_pow, ← Real.exp_nat_mul] using hp

/-- The exact derivative summands have a disk-uniform Gaussian majorant. -/
theorem norm_normalizedThetaDerivativeTerm_le_gaussian
    {n a K τ R : ℝ} {ε x : ℂ} (hn : 0 < n) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε : ε ≠ 0) (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (N : ℕ) (p : ℤ) :
    ‖normalizedThetaDerivativeTerm n a K ε τ N p x‖ ≤
      thetaGaussianMajorant n a K τ R ε N p := by
  let t : ℝ := p.natAbs
  let A : ℝ := |K| + n * t
  let Q : ℝ := thetaMargin n a * t + n * t * (t - 1) / 2
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hfreq : |K + n * (p : ℝ)| ≤ A := theta_frequency_le hn.le K p
  have hεbound := norm_zpow_le_exp_natAbs ε hε p
  have hlog : Real.log τ < 0 := Real.log_neg hτ hτ1
  have hquad : Q ≤ thetaExponent n a (p : ℝ) := by
    simpa only [Q, t, natAbs_real] using thetaExponent_quadratic_lower n a (p : ℝ)
  have hpower : τ ^ thetaExponent n a (p : ℝ) ≤ Real.exp (Real.log τ * Q) := by
    rw [Real.rpow_def_of_pos hτ]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hquad hlog.le)
  have hexp : ‖Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x)‖ ≤ Real.exp (A * R) := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hfreq hR)
  have hfreqpow := pow_le_pow_left₀ (abs_nonneg _) hfreq N
  have hnorm : ‖normalizedThetaDerivativeTerm n a K ε τ N p x‖ =
      |K + n * (p : ℝ)| ^ N * ‖ε ^ (-p)‖ * τ ^ thetaExponent n a (p : ℝ) *
        ‖Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x)‖ := by
    simp only [normalizedThetaDerivativeTerm, normalizedThetaTerm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hτ.le _), mul_assoc]
  have hmain : ‖normalizedThetaDerivativeTerm n a K ε τ N p x‖ ≤
      A ^ N * Real.exp (|Real.log ‖ε‖| * t) * Real.exp (Real.log τ * Q) *
        Real.exp (A * R) := by
    rw [hnorm]
    gcongr
  have hfreq2 := affine_frequency_pow_le |K| n t N (abs_nonneg K) hn.le ht
  calc
    _ ≤ A ^ N * Real.exp (|Real.log ‖ε‖| * t) * Real.exp (Real.log τ * Q) *
        Real.exp (A * R) := hmain
    _ ≤ ((|K| + n) ^ N * Real.exp ((N : ℝ) * t)) *
        Real.exp (|Real.log ‖ε‖| * t) * Real.exp (Real.log τ * Q) *
        Real.exp (A * R) := by gcongr
    _ = thetaGaussianMajorant n a K τ R ε N p := by
      unfold thetaGaussianMajorant thetaGaussianDecay thetaGaussianLinear
      rw [mul_comm (Real.exp (|K| * R)) ((|K| + n) ^ N)]
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [Q, A, t]
      ring

end Nagata.W02

end
end

section

/-! All-parameter normal convergence and holomorphy for the actual source theta
series. No Jacobi identification and no small-τ restriction is used. -/
noncomputable section
open Filter Topology
namespace Nagata.W02
open Nagata.W07 Nagata.W22

/-- Transfer an absolutely summable natural sequence to symmetric integer indices. -/
theorem summable_natAbs {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun p : ℤ => f p.natAbs) := by
  have hp : Summable (fun t : ℕ => f (t : ℤ).natAbs) := by simpa using hf
  have hm : Summable (fun t : ℕ => f (-(t + 1 : ℤ)).natAbs) := by
    have hh := (summable_nat_add_iff (f := f) 1).mpr hf
    simpa only [Int.natAbs_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add,
      Int.natAbs_natCast] using hh
  exact hp.of_nat_of_neg_add_one hm

/-- The same explicit majorant is summable on the entire integer lattice. -/
theorem summable_thetaGaussianMajorant {n τ : ℝ} (hn : 0 < n)
    (hτ : 0 < τ) (hτ1 : τ < 1) (a K R : ℝ) (ε : ℂ) (N : ℕ) :
    Summable (thetaGaussianMajorant n a K τ R ε N) := by
  have hc := thetaGaussianDecay_pos hn hτ hτ1
  have hs : Summable (fun t : ℕ => Real.exp (-thetaGaussianDecay n τ * (t : ℝ) ^ 2 +
      (thetaGaussianLinear n a τ R ε + N) * (t : ℝ))) := by
    simpa using summable_pow_mul_gaussian (thetaGaussianDecay n τ)
      (thetaGaussianLinear n a τ R ε + N) 0 hc
  exact (summable_natAbs hs).mul_left (Real.exp (|K| * R) * (|K| + n) ^ N)

/-- Normal convergence of actual derivative-series finite sums on every closed disk. -/
theorem tendstoUniformlyOn_normalizedThetaDerivativeSeries_allTau
    {n a K τ R : ℝ} {ε : ℂ} (hn : 0 < n) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε : ε ≠ 0) (hR : 0 ≤ R) (N : ℕ) :
    TendstoUniformlyOn
      (fun S : Finset ℤ => fun x => ∑ p ∈ S, normalizedThetaDerivativeTerm n a K ε τ N p x)
      (normalizedThetaDerivativeSeries n a K ε τ N) atTop {x : ℂ | ‖x‖ ≤ R} := by
  apply tendstoUniformlyOn_tsum (summable_thetaGaussianMajorant hn hτ hτ1 a K R ε N)
  intro p x hx
  exact norm_normalizedThetaDerivativeTerm_le_gaussian hn hτ hτ1 hε hR hx N p

/-- Every formal derivative series is entire, obtained from its actual finite
sums on a disk around each point. -/
theorem differentiable_normalizedThetaDerivativeSeries_allTau
    {n a K τ : ℝ} {ε : ℂ} (hn : 0 < n) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε : ε ≠ 0) (N : ℕ) :
    Differentiable ℂ (normalizedThetaDerivativeSeries n a K ε τ N) := by
  intro x
  let R : ℝ := ‖x‖ + 1
  have hR : 0 ≤ R := by dsimp [R] <;> positivity
  have hu := tendstoUniformlyOn_normalizedThetaDerivativeSeries_allTau
    (a := a) (K := K) hn hτ hτ1 hε hR N
  have hlocal := (hu.mono (show {z : ℂ | ‖z‖ < R} ⊆ {z : ℂ | ‖z‖ ≤ R}
    from fun z hz => (show ‖z‖ < R from hz).le)).tendstoLocallyUniformlyOn
  have hfinite : ∀ S : Finset ℤ, DifferentiableOn ℂ
      (fun z => ∑ p ∈ S, normalizedThetaDerivativeTerm n a K ε τ N p z)
      {z : ℂ | ‖z‖ < R} := by
    intro S
    apply DifferentiableOn.fun_sum
    intro p hp
    have hd : Differentiable ℂ (normalizedThetaDerivativeTerm n a K ε τ N p) := by
      unfold normalizedThetaDerivativeTerm normalizedThetaTerm
      exact (differentiable_const _).mul
        ((differentiable_const _).mul ((differentiable_const _).mul differentiable_id).cexp)
    exact hd.differentiableOn
  have hU : IsOpen {z : ℂ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  have hdiff := hlocal.differentiableOn (Eventually.of_forall hfinite) hU
  exact hdiff.differentiableAt (hU.mem_nhds (by dsimp [R] <;> simp))

/-- The literal source theta series is entire for every fixed allowed parameter
and arbitrary nonzero multiplier, without invoking Jacobi theta. -/
theorem differentiable_normalizedThetaSeries_allTau
    {n a K τ : ℝ} {ε : ℂ} (hn : 0 < n) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε : ε ≠ 0) : Differentiable ℂ (normalizedThetaSeries n a K ε τ) := by
  have he : normalizedThetaDerivativeSeries n a K ε τ 0 = normalizedThetaSeries n a K ε τ := by
    funext x
    exact normalizedThetaDerivativeSeries_zero n a K ε τ x
  rw [← he]
  exact differentiable_normalizedThetaDerivativeSeries_allTau (a := a) (K := K) hn hτ hτ1 hε 0

end Nagata.W02

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalizedExponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normalized exponent intervals for automorphic sections
-/

section

/-! Exact exponential algebra and deck periods of the source normalized theta summands. -/
noncomputable section
namespace Nagata.W08
open Nagata.W07

/-- Integer-frequency summands are independent of the logarithm branch. -/
theorem normalizedThetaTerm_integerPeriod (n K k : ℤ) (a : ℝ) (ε : ℂ) (τ : ℝ)
    (p : ℤ) (x : ℂ) :
    normalizedThetaTerm (n : ℝ) a (K : ℝ) ε τ p
        (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      normalizedThetaTerm (n : ℝ) a (K : ℝ) ε τ p x := by
  have hfreq : (((K : ℝ) + (n : ℝ) * (p : ℝ) : ℝ) : ℂ) =
      ((K + n * p : ℤ) : ℂ) := by push_cast; rfl
  unfold normalizedThetaTerm
  rw [hfreq, mul_add, Complex.exp_add]
  have hexp : Complex.exp (((K + n * p : ℤ) : ℂ) *
      ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    rw [← mul_assoc, ← Int.cast_mul]
    exact Complex.exp_int_mul_two_pi_mul_I ((K + n * p) * k)
  rw [hexp, mul_one]

/-- Branch independence of the actual `tsum`, without any hidden convergence hypothesis. -/
theorem normalizedThetaSeries_integerPeriod (n K k : ℤ) (a : ℝ) (ε : ℂ) (τ : ℝ)
    (x : ℂ) :
    (∑' p : ℤ, normalizedThetaTerm (n : ℝ) a (K : ℝ) ε τ p
      (x + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) =
    (∑' p : ℤ, normalizedThetaTerm (n : ℝ) a (K : ℝ) ε τ p x) :=
  tsum_congr fun p ↦ normalizedThetaTerm_integerPeriod n K k a ε τ p x

/-- The literal normalized summand as one complex exponential. -/
theorem normalizedThetaTerm_eq_singleExp (n a K : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (p : ℤ) (x : ℂ) :
    normalizedThetaTerm n a K ε τ p x =
      Complex.exp (((-p : ℤ) : ℂ) * Complex.log ε +
        ((Real.log τ * thetaExponent n a (p : ℝ) : ℝ) : ℂ) +
        (((K + n * (p : ℝ) : ℝ) : ℂ) * x)) := by
  have heps : ε ^ (-p) = Complex.exp (((-p : ℤ) : ℂ) * Complex.log ε) := by
    rw [Complex.exp_int_mul, Complex.exp_log hε]
  unfold normalizedThetaTerm
  rw [heps, Real.rpow_def_of_pos hτ, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]

/-- One scalar shift agrees exactly with one integer reindexing of actual summands. -/
theorem normalizedThetaTerm_realShift_index (n a K : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (p : ℤ) (x : ℂ) :
    normalizedThetaTerm n a K ε τ p (x + (Real.log τ : ℂ)) =
      ((ε * ((τ ^ (K - a) : ℝ) : ℂ)) * Complex.exp (-(n : ℂ) * x)) *
        normalizedThetaTerm n a K ε τ (p + 1) x := by
  have hscalar : ε * ((τ ^ (K - a) : ℝ) : ℂ) =
      Complex.exp (Complex.log ε + ((Real.log τ * (K - a) : ℝ) : ℂ)) := by
    rw [Complex.exp_add, Complex.exp_log hε, Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
  rw [normalizedThetaTerm_eq_singleExp n a K hε hτ,
    normalizedThetaTerm_eq_singleExp n a K hε hτ, hscalar,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold thetaExponent
  push_cast
  ring

/-- The exact additive multiplier law, proved by integer reindexing without Jacobi theta. -/
theorem normalizedThetaSeries_realShift (n a K : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (x : ℂ) :
    (∑' p : ℤ, normalizedThetaTerm n a K ε τ p (x + (Real.log τ : ℂ))) =
      (ε * ((τ ^ (K - a) : ℝ) : ℂ)) * Complex.exp (-(n : ℂ) * x) *
        (∑' p : ℤ, normalizedThetaTerm n a K ε τ p x) := by
  simp_rw [normalizedThetaTerm_realShift_index n a K hε hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun p : ℤ ↦ normalizedThetaTerm n a K ε τ p x)

end Nagata.W08

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MultiplierBundles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Multiplier quotient actions, projections, topology, and local charts; The multiplicative complex torus as a period quotient
-/

section

namespace Nagata.W21

/-- The total space before taking the multiplicative-period quotient. -/
abbrev MultiplicativeLineCover (R : Type*) [CommMonoid R] := Rˣ × R

/-- The manuscript's generator `(z,t) ↦ (τz, γz⁻ⁿt)` as an actual equivalence.
Units supply the inverse multiplier; invertibility is not assumed as a field. -/
def multiplierStep {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n : ℤ) :
    Equiv.Perm (MultiplicativeLineCover R) where
  toFun p := (τ * p.1, (γ * p.1 ^ (-n)) • p.2)
  invFun p := (τ⁻¹ * p.1, (γ * (τ⁻¹ * p.1) ^ (-n))⁻¹ • p.2)
  left_inv := by
    rintro ⟨z, t⟩
    change (τ⁻¹ * (τ * z), (γ * (τ⁻¹ * (τ * z)) ^ (-n))⁻¹ •
      ((γ * z ^ (-n)) • t)) = (z, t)
    rw [inv_mul_cancel_left, inv_smul_smul]
  right_inv := by
    rintro ⟨z, t⟩
    change (τ * (τ⁻¹ * z), (γ * (τ⁻¹ * z) ^ (-n)) •
      ((γ * (τ⁻¹ * z) ^ (-n))⁻¹ • t)) = (z, t)
    rw [mul_inv_cancel_left, smul_inv_smul]

@[simp] theorem multiplierStep_base {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (p : MultiplicativeLineCover R) :
    (multiplierStep τ γ n p).1 = τ * p.1 := rfl

@[simp] theorem multiplierStep_fibre {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (p : MultiplicativeLineCover R) :
    (multiplierStep τ γ n p).2 = (↑(γ * p.1 ^ (-n)) : R) * p.2 := rfl

/-- Every integer iterate exists because the generator has a proved inverse. -/
def multiplierIterate {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n k : ℤ) :
    Equiv.Perm (MultiplicativeLineCover R) := multiplierStep τ γ n ^ k

@[simp] theorem multiplierIterate_zero {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (p : MultiplicativeLineCover R) :
    multiplierIterate τ γ n 0 p = p := by simp [multiplierIterate]

theorem multiplierIterate_add {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n k l : ℤ) (p : MultiplicativeLineCover R) :
    multiplierIterate τ γ n (k + l) p =
      multiplierIterate τ γ n k (multiplierIterate τ γ n l p) := by
  simp only [multiplierIterate, zpow_add, Equiv.Perm.mul_apply]

/-- Orbit relation of the explicit integer iterates. -/
def multiplierOrbitSetoid {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n : ℤ) :
    Setoid (MultiplicativeLineCover R) where
  r p q := ∃ k : ℤ, multiplierIterate τ γ n k p = q
  iseqv := {
    refl := fun p ↦ ⟨0, multiplierIterate_zero τ γ n p⟩
    symm := by
      intro p q h
      obtain ⟨k, hk⟩ := h
      refine ⟨-k, ?_⟩
      calc
        multiplierIterate τ γ n (-k) q =
            multiplierIterate τ γ n (-k) (multiplierIterate τ γ n k p) := by rw [hk]
        _ = multiplierIterate τ γ n (-k + k) p :=
          (multiplierIterate_add τ γ n (-k) k p).symm
        _ = p := by rw [Int.add_left_neg, multiplierIterate_zero]
    trans := by
      intro p q r hp hq
      obtain ⟨k, hk⟩ := hp
      obtain ⟨l, hl⟩ := hq
      refine ⟨l + k, ?_⟩
      rw [multiplierIterate_add, hk, hl] }

def MultiplierQuotient {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n : ℤ) : Type _ :=
  Quotient (multiplierOrbitSetoid τ γ n)

instance instNonemptyMultiplierQuotient {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n : ℤ) :
    Nonempty (MultiplierQuotient τ γ n) :=
  ⟨Quotient.mk _ (1, 1)⟩

end Nagata.W21

end

section

namespace Nagata.W21

/-- Two covering-space points represent the same point exactly when they differ
by an integer power of the period. -/
def torusOrbitSetoid {G : Type*} [CommGroup G] (τ : G) : Setoid G where
  r z z' := ∃ k : ℤ, τ ^ k * z = z'
  iseqv := {
    refl := fun z ↦ ⟨0, by rw [zpow_zero, one_mul]⟩
    symm := by
      intro z z' h
      obtain ⟨k, hk⟩ := h
      refine ⟨-k, ?_⟩
      rw [← hk, ← mul_assoc, ← zpow_add, Int.add_left_neg, zpow_zero, one_mul]
    trans := by
      intro z z' z'' h h'
      obtain ⟨k, hk⟩ := h
      obtain ⟨l, hl⟩ := h'
      exact ⟨l + k, by rw [zpow_add, mul_assoc, hk, hl]⟩ }

/-- The multiplicative quotient; for the source torus use `G = ℂˣ`. -/
def TorusPoint {G : Type*} [CommGroup G] (τ : G) : Type _ :=
  Quotient (torusOrbitSetoid τ)

def torusPointMk {G : Type*} [CommGroup G] (τ z : G) : TorusPoint τ :=
  Quotient.mk _ z

instance instNonemptyTorusPoint {G : Type*} [CommGroup G] (τ : G) : Nonempty (TorusPoint τ) :=
  ⟨torusPointMk τ 1⟩

theorem torusPointMk_eq_iff {G : Type*} [CommGroup G] (τ z z' : G) :
    torusPointMk τ z = torusPointMk τ z' ↔ ∃ k : ℤ, τ ^ k * z = z' := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (s := torusOrbitSetoid τ) h

/-- Bridge to the literal scalar equation used in the common logarithmic chart.
The source's nonzero complex coordinates are represented by actual units. -/
theorem torusOrbitSetoid_iff_coe {R : Type*} [CommGroupWithZero R] (τ z z' : Rˣ) :
    torusOrbitSetoid τ z z' ↔ ∃ k : ℤ, (z' : R) = (τ : R) ^ k * (z : R) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using
      (congrArg (fun u : Rˣ ↦ (u : R)) hk).symm
  · rintro ⟨k, hk⟩
    refine ⟨k, Units.ext ?_⟩
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using hk.symm

end Nagata.W21

end

section

/-! The explicit multiplier orbit quotient projects to the actual base quotient. -/
namespace Nagata.W21

@[simp] theorem multiplierStep_inv_base {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (p : MultiplicativeLineCover R) :
    ((multiplierStep τ γ n)⁻¹ p).1 = τ⁻¹ * p.1 := rfl

/-- Every iterate covers multiplication by the same power of the period. -/
theorem multiplierIterate_base {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n k : ℤ) (p : MultiplicativeLineCover R) :
    (multiplierIterate τ γ n k p).1 = τ ^ k * p.1 := by
  have hpos : ∀ j : ℕ, ∀ p : MultiplicativeLineCover R,
      (((multiplierStep τ γ n) ^ j) p).1 = τ ^ j * p.1 := by
    intro j
    induction j with
    | zero => intro p; simp
    | succ j ih =>
      intro p
      simp only [pow_succ', Equiv.Perm.mul_apply, multiplierStep_base, ih, mul_assoc]
  have hneg : ∀ j : ℕ, ∀ p : MultiplicativeLineCover R,
      ((((multiplierStep τ γ n)⁻¹) ^ j) p).1 = (τ⁻¹) ^ j * p.1 := by
    intro j
    induction j with
    | zero => intro p; simp
    | succ j ih =>
      intro p
      simp only [pow_succ', Equiv.Perm.mul_apply, multiplierStep_inv_base, ih, mul_assoc]
  cases k with
  | ofNat j =>
    simpa only [multiplierIterate, Int.ofNat_eq_natCast, zpow_natCast] using hpos j p
  | negSucc j =>
    simpa only [multiplierIterate, zpow_negSucc, ← inv_pow] using hneg (j + 1) p

/-- Quotienting the scalar multiplier action preserves its projection to the
base period quotient; this is not an asserted bundle structure. -/
def multiplierQuotientProjection {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n : ℤ) :
    MultiplierQuotient τ γ n → TorusPoint τ :=
  Quotient.lift (fun p : MultiplicativeLineCover R ↦ torusPointMk τ p.1) (by
    intro p q h
    obtain ⟨k, hk⟩ := h
    apply (torusPointMk_eq_iff τ p.1 q.1).mpr
    refine ⟨k, ?_⟩
    rw [← multiplierIterate_base τ γ n k p, hk])

@[simp] theorem multiplierQuotientProjection_mk {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (p : MultiplicativeLineCover R) :
    multiplierQuotientProjection τ γ n (Quotient.mk _ p) = torusPointMk τ p.1 := rfl

end Nagata.W21

end

section

namespace Nagata.W21

instance torusPointTopologicalSpace {G : Type*} [CommGroup G] [TopologicalSpace G]
    (τ : G) : TopologicalSpace (TorusPoint τ) :=
  inferInstanceAs (TopologicalSpace (Quotient (torusOrbitSetoid τ)))

instance multiplierQuotientTopologicalSpace {R : Type*} [CommMonoid R]
    [TopologicalSpace R] [TopologicalSpace Rˣ] (τ γ : Rˣ) (n : ℤ) :
    TopologicalSpace (MultiplierQuotient τ γ n) :=
  inferInstanceAs (TopologicalSpace (Quotient (multiplierOrbitSetoid τ γ n)))

/-- The base uses the actual quotient topology of its period relation. -/
theorem isQuotientMap_torusPointMk {G : Type*} [CommGroup G] [TopologicalSpace G]
    (τ : G) : Topology.IsQuotientMap (torusPointMk τ) :=
  isQuotientMap_quotient_mk'

theorem continuous_torusPointMk {G : Type*} [CommGroup G] [TopologicalSpace G]
    (τ : G) : Continuous (torusPointMk τ) :=
  continuous_quotient_mk'

end Nagata.W21

end

section

namespace Nagata.W21

section TopologicalAction
variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [TopologicalSpace Rˣ]
  [IsTopologicalGroup Rˣ] [ContinuousSMul Rˣ R]

 theorem continuous_multiplierStep (τ γ : Rˣ) (n : ℤ) :
    Continuous (multiplierStep τ γ n) := by
  change Continuous (fun p : MultiplicativeLineCover R ↦
    (τ * p.1, (γ * p.1 ^ (-n)) • p.2))
  exact (continuous_const.mul continuous_fst).prodMk
    ((continuous_const.mul (continuous_fst.zpow (-n))).smul continuous_snd)

 theorem continuous_multiplierStep_inv (τ γ : Rˣ) (n : ℤ) :
    Continuous ((multiplierStep τ γ n)⁻¹ : Equiv.Perm (MultiplicativeLineCover R)) := by
  change Continuous (fun p : MultiplicativeLineCover R ↦
    (τ⁻¹ * p.1, (γ * (τ⁻¹ * p.1) ^ (-n))⁻¹ • p.2))
  exact (continuous_const.mul continuous_fst).prodMk
    ((continuous_const.mul ((continuous_const.mul continuous_fst).zpow (-n))).inv.smul
      continuous_snd)

/-- All deck transformations are continuous, including negative iterates. -/
theorem continuous_multiplierIterate (τ γ : Rˣ) (n k : ℤ) :
    Continuous (multiplierIterate τ γ n k) := by
  have hpos : ∀ j : ℕ, Continuous ((multiplierStep τ γ n) ^ j) := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, Equiv.Perm.coe_one] using
        (continuous_id : Continuous (fun p : MultiplicativeLineCover R ↦ p))
    | succ j ih =>
      simpa only [pow_succ', Equiv.Perm.coe_mul] using
        (continuous_multiplierStep τ γ n).comp ih
  have hneg : ∀ j : ℕ, Continuous (((multiplierStep τ γ n)⁻¹) ^ j) := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, Equiv.Perm.coe_one] using
        (continuous_id : Continuous (fun p : MultiplicativeLineCover R ↦ p))
    | succ j ih =>
      simpa only [pow_succ', Equiv.Perm.coe_mul] using
        (continuous_multiplierStep_inv τ γ n).comp ih
  cases k with
  | ofNat j =>
    simpa only [multiplierIterate, Int.ofNat_eq_natCast, zpow_natCast] using hpos j
  | negSucc j => simpa only [multiplierIterate, zpow_negSucc, ← inv_pow] using hneg (j + 1)

end TopologicalAction

/-- Canonical projection from the covering surface to its multiplier orbit quotient. -/
def multiplierQuotientMk {R : Type*} [CommMonoid R] (τ γ : Rˣ) (n : ℤ)
    (p : MultiplicativeLineCover R) : MultiplierQuotient τ γ n := Quotient.mk _ p

theorem multiplierQuotientMk_eq_iff {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (p q : MultiplicativeLineCover R) :
    multiplierQuotientMk τ γ n p = multiplierQuotientMk τ γ n q ↔
      ∃ k : ℤ, multiplierIterate τ γ n k p = q := by
  constructor
  · exact Quotient.exact
  · intro h; exact Quotient.sound (s := multiplierOrbitSetoid τ γ n) h

theorem multiplierQuotientMk_preimage_image {R : Type*} [CommMonoid R]
    (τ γ : Rˣ) (n : ℤ) (U : Set (MultiplicativeLineCover R)) :
    multiplierQuotientMk τ γ n ⁻¹' (multiplierQuotientMk τ γ n '' U) =
      ⋃ k : ℤ, (multiplierIterate τ γ n k) ⁻¹' U := by
  ext p
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨k, hk⟩ := (multiplierQuotientMk_eq_iff τ γ n p q).mp he.symm
    exact Set.mem_iUnion.mpr ⟨k, by simpa only [Set.mem_preimage, hk] using hq⟩
  · intro hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    exact ⟨multiplierIterate τ γ n k p, hk,
      ((multiplierQuotientMk_eq_iff τ γ n p _).mpr ⟨k, rfl⟩).symm⟩

section LocalChart
variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [TopologicalSpace Rˣ]

theorem isQuotientMap_multiplierQuotientMk (τ γ : Rˣ) (n : ℤ) :
    Topology.IsQuotientMap (multiplierQuotientMk τ γ n) := isQuotientMap_quotient_mk'

theorem continuous_multiplierQuotientMk (τ γ : Rˣ) (n : ℤ) :
    Continuous (multiplierQuotientMk τ γ n) := continuous_quotient_mk'

variable [IsTopologicalGroup Rˣ] [ContinuousSMul Rˣ R]

theorem isOpenMap_multiplierQuotientMk (τ γ : Rˣ) (n : ℤ) :
    IsOpenMap (multiplierQuotientMk τ γ n) := by
  intro U hU
  apply (isQuotientMap_multiplierQuotientMk τ γ n).isOpen_preimage.mp
  rw [multiplierQuotientMk_preimage_image]
  exact isOpen_iUnion fun k : ℤ ↦ hU.preimage (continuous_multiplierIterate τ γ n k)

/-- An injective open subset of the covering surface yields an actual local
homeomorphism of the total multiplier quotient. -/
noncomputable def multiplierLocalChart (τ γ : Rˣ) (n : ℤ)
    (U : Set (MultiplicativeLineCover R)) (hU : IsOpen U)
    (hinj : Set.InjOn (multiplierQuotientMk τ γ n) U) :
    OpenPartialHomeomorph (MultiplicativeLineCover R) (MultiplierQuotient τ γ n) :=
  OpenPartialHomeomorph.ofContinuousOpen
    (Set.InjOn.toPartialEquiv (multiplierQuotientMk τ γ n) U hinj)
    (by change ContinuousOn (multiplierQuotientMk τ γ n) U
        exact (continuous_multiplierQuotientMk τ γ n).continuousOn)
    (by change IsOpenMap (multiplierQuotientMk τ γ n)
        exact isOpenMap_multiplierQuotientMk τ γ n)
    (by change IsOpen U; exact hU)

end LocalChart

end Nagata.W21

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Gluing
attribute [-simp] _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Holomorphic local division and gluing on multiplier quotient bundles
-/

section

/-!
Local analytic division used in §02, Proposition `necessary-W`. This concerns
actual complex analytic functions and their ordinary analytic vanishing order.
It does not assume existence of a global quotient section.
-/
namespace Nagata.LocalDivision
open Filter Topology

/-- Dividing by a power of a function with a simple zero produces an analytic
germ precisely when the numerator has sufficient vanishing. This constructs
the germ, rather than assuming a global quotient exists. -/
theorem exists_analytic_quotient_at_simple_zero {f P : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hP : AnalyticAt ℂ P z₀)
    (hP0 : P z₀ = 0) (hP' : deriv P z₀ ≠ 0) (k : ℕ)
    (horder : (k : ℕ∞) ≤ analyticOrderAt f z₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = P z ^ k * g z := by
  have hPo : analyticOrderAt P z₀ = (1 : ℕ) :=
    hP.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hP0 hP'
  obtain ⟨u, hu, hu0, hPu⟩ := hP.analyticOrderAt_eq_natCast.mp hPo
  obtain ⟨v, hv, hfv⟩ := (natCast_le_analyticOrderAt hf).mp horder
  refine ⟨fun z => v z / u z ^ k, hv.div (hu.pow k) (pow_ne_zero k hu0), ?_⟩
  have hune : ∀ᶠ z in 𝓝 z₀, u z ≠ 0 := hu.continuousAt.eventually_ne hu0
  filter_upwards [hPu, hfv, hune] with z hPu hfv hu
  simp only [pow_one, smul_eq_mul] at hPu hfv
  rw [hPu, hfv, mul_pow]
  field_simp

/-- Away from the zero divisor, the usual pointwise quotient is analytic. -/
theorem analytic_quotient_at_nonzero {f P : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hP : AnalyticAt ℂ P z₀)
    (hP0 : P z₀ ≠ 0) (k : ℕ) :
    AnalyticAt ℂ (fun z => f z / P z ^ k) z₀ :=
  hf.div (hP.pow k) (pow_ne_zero k hP0)

/-- One uniform local-division statement handles both marked points and their
complement. The derivative condition is needed only at a zero of P. -/
theorem exists_analytic_quotient {f P : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hP : AnalyticAt ℂ P z₀) (k : ℕ)
    (hzero : P z₀ = 0 → deriv P z₀ ≠ 0 ∧
      (k : ℕ∞) ≤ analyticOrderAt f z₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = P z ^ k * g z := by
  by_cases hP0 : P z₀ = 0
  · exact exists_analytic_quotient_at_simple_zero hf hP hP0 (hzero hP0).1 k
      (hzero hP0).2
  · refine ⟨fun z => f z / P z ^ k, analytic_quotient_at_nonzero hf hP hP0 k, ?_⟩
    have hPne : ∀ᶠ z in 𝓝 z₀, P z ≠ 0 := hP.continuousAt.eventually_ne hP0
    filter_upwards [hPne] with z hz
    field_simp

end Nagata.LocalDivision

end

section

/-! Global gluing of actual analytic quotient germs, used for the low-index
coefficient blocks of `necessary-W`. No global quotient is assumed. -/
namespace Nagata.LocalDivision
open Filter Topology

/-- Local quotient germs are unique wherever the denominator is not the zero germ. -/
theorem analytic_quotient_germ_unique {f P g h : ℂ → ℂ} {z₀ : ℂ} (k : ℕ)
    (hP : AnalyticAt ℂ P z₀) (hPfin : analyticOrderAt P z₀ ≠ ⊤)
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hfg : ∀ᶠ z in 𝓝 z₀, f z = P z ^ k * g z)
    (hfh : ∀ᶠ z in 𝓝 z₀, f z = P z ^ k * h z) :
    g =ᶠ[𝓝 z₀] h := by
  have hPn : ∀ᶠ z in 𝓝[≠] z₀, P z ≠ 0 :=
    hP.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hz => hPfin (analyticOrderAt_eq_top.mpr hz))
  have heq : g =ᶠ[𝓝[≠] z₀] h := by
    filter_upwards [hPn, hfg.filter_mono nhdsWithin_le_nhds,
      hfh.filter_mono nhdsWithin_le_nhds] with z hz hfg hfh
    exact mul_left_cancel₀ (pow_ne_zero k hz) (hfg.symm.trans hfh)
  exact (hg.frequently_eq_iff_eventually_eq hh).mp heq.frequently

/-- A continuous identity known off a nonzero analytic divisor extends across
its zero set. This is used to recover multiplier transition identities after gluing. -/
theorem continuous_eq_at_of_eq_off_divisor {P g h : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hP : AnalyticAt ℂ P z₀)
    (hPfin : analyticOrderAt P z₀ ≠ ⊤) (hg : ContinuousAt g z₀)
    (hh : ContinuousAt h z₀)
    (heq : ∀ z ∈ U, P z ≠ 0 → g z = h z) : g z₀ = h z₀ := by
  have hPn : ∀ᶠ z in 𝓝[≠] z₀, P z ≠ 0 :=
    hP.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hz => hPfin (analyticOrderAt_eq_top.mpr hz))
  have hlocal : g =ᶠ[𝓝[≠] z₀] h := by
    filter_upwards [hPn, (show ∀ᶠ z in 𝓝 z₀, z ∈ U from hU.mem_nhds hz₀).filter_mono nhdsWithin_le_nhds]
      with z hz hzu
    exact heq z hzu hz
  exact tendsto_nhds_unique_of_eventuallyEq
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (hh.tendsto.mono_left nhdsWithin_le_nhds) hlocal

/-- Multiplication by P^k is injective on continuous functions on U when P
has no zero germ. This is the noncancellation needed for the positive-index blocks. -/
theorem multiply_power_injective_on {P f g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (k : ℕ) (hP : AnalyticOnNhd ℂ P U)
    (hPfin : ∀ z ∈ U, analyticOrderAt P z ≠ ⊤)
    (hf : ∀ z ∈ U, ContinuousAt f z) (hg : ∀ z ∈ U, ContinuousAt g z)
    (hmul : ∀ z ∈ U, P z ^ k * f z = P z ^ k * g z) :
    Set.EqOn f g U := by
  intro z hz
  apply continuous_eq_at_of_eq_off_divisor hU hz (hP z hz) (hPfin z hz)
    (hf z hz) (hg z hz)
  intro w hw hPw
  exact mul_left_cancel₀ (pow_ne_zero k hPw) (hmul w hw)

/-- Compatible local quotient germs glue to a genuine global analytic function
on any open domain. Uniqueness was proved above by ordinary analytic cancellation. -/
theorem glue_analytic_quotients {f P : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (k : ℕ) (hP : AnalyticOnNhd ℂ P U)
    (hPfin : ∀ z ∈ U, analyticOrderAt P z ≠ ⊤)
    (hlocal : ∀ z ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, f w = P w ^ k * g w) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      (∀ z ∈ U, f z = P z ^ k * G z) ∧ (∀ z ∉ U, G z = 0) := by
  classical
  choose g hg hfg using hlocal
  let G : ℂ → ℂ := fun z => if hz : z ∈ U then g z hz z else 0
  refine ⟨G, ?_, ?_, ?_⟩
  · intro z hz
    have heq : G =ᶠ[𝓝 z] g z hz := by
      filter_upwards [hU.mem_nhds hz, (hg z hz).eventually_analyticAt,
        (hfg z hz).eventually_nhds] with w hw hgw hfw
      have huniq := analytic_quotient_germ_unique k (hP w hw) (hPfin w hw)
        hgw (hg w hw) hfw (hfg w hw)
      simp only [G, dite_eq_left hw]
      exact huniq.self_of_nhds.symm
    exact (hg z hz).congr heq.symm
  · intro z hz
    simpa only [G, dite_eq_left hz] using (hfg z hz).self_of_nhds
  · intro z hz
    simp only [G, dite_eq_right hz]

/-- Global extension across the simple-zero divisor of P. The only vanishing
hypothesis is the actual numerator order at the zeros, not a pre-existing quotient. -/
theorem exists_global_analytic_quotient {f P : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hP : AnalyticOnNhd ℂ P U)
    (k : ℕ) (hzero : ∀ z ∈ U, P z = 0 → deriv P z ≠ 0 ∧
      (k : ℕ∞) ≤ analyticOrderAt f z) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      (∀ z ∈ U, f z = P z ^ k * G z) ∧ (∀ z ∉ U, G z = 0) := by
  apply glue_analytic_quotients hU k hP
  · intro z hz
    by_cases hPz : P z = 0
    · rw [(hP z hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hPz (hzero z hz hPz).1]
      simp
    · rw [(hP z hz).analyticOrderAt_eq_zero.mpr hPz]
      simp
  · intro z hz
    exact exists_analytic_quotient (hf z hz) (hP z hz) k (hzero z hz)

end Nagata.LocalDivision

end

section

namespace Nagata.FiberCoordinateChange
open Nagata.Workers.W28

/-- Actual fibre substitution w=P(z)*v over an open base where P is nonzero. -/
noncomputable def fibreChart (P : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ P U) (hne : ∀ z ∈ U, P z ≠ 0) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun x := (x.1, P x.1 * x.2)
  invFun x := (x.1, x.2 / P x.1)
  source := {x | x.1 ∈ U}
  target := {x | x.1 ∈ U}
  map_source' := by intro x hx; exact hx
  map_target' := by intro x hx; exact hx
  left_inv' := by
    intro x hx
    ext
    · rfl
    · field_simp [hne x.1 hx]
  right_inv' := by
    intro x hx
    ext
    · rfl
    · field_simp [hne x.1 hx]
  open_source := hU.preimage continuous_fst
  open_target := hU.preimage continuous_fst
  continuousOn_toFun := by
    intro x hx
    exact (continuousAt_fst.prodMk
      (((hP x.1 hx).continuousAt.comp continuousAt_fst).mul continuousAt_snd)).continuousWithinAt
  continuousOn_invFun := by
    intro x hx
    exact (continuousAt_fst.prodMk
      (continuousAt_snd.div ((hP x.1 hx).continuousAt.comp continuousAt_fst)
        (hne x.1 hx))).continuousWithinAt

end Nagata.FiberCoordinateChange

end

section

/-! Transition identities for the analytically glued coefficient quotient.
The maps are actual functions; the hypotheses are the original numerator and
denominator transitions, not the desired quotient transition. -/
namespace Nagata.LocalDivision

/-- Cancellation derives the quotient transition wherever the denominator is nonzero. -/
theorem quotient_transition_off_zero {T : ℂ → ℂ} {f P G A B : ℂ → ℂ}
    (k : ℕ) (z : ℂ) (hP : P z ≠ 0) (hB : B z ≠ 0)
    (hfz : f z = P z ^ k * G z) (hfT : f (T z) = P (T z) ^ k * G (T z))
    (htf : f (T z) = A z * f z) (htP : P (T z) = B z * P z) :
    G (T z) = (A z / B z ^ k) * G z := by
  have heq : P (T z) ^ k * G (T z) = A z * (P z ^ k * G z) := by
    rw [← hfT, htf, hfz]
  rw [htP, mul_pow] at heq
  have hcancel : B z ^ k * G (T z) = A z * G z := by
    apply mul_left_cancel₀ (pow_ne_zero k hP)
    calc
      P z ^ k * (B z ^ k * G (T z)) = (B z ^ k * P z ^ k) * G (T z) := by ring
      _ = A z * (P z ^ k * G z) := heq
      _ = P z ^ k * (A z * G z) := by ring
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero k hB)).mpr
  rw [mul_comm]
  exact hcancel

/-- The actual quotient transition extends over all zeros by continuity and
isolated zeros. This closes the local-to-global transition step. -/
theorem quotient_transition_global {T : ℂ → ℂ} {f P G A B : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (k : ℕ)
    (hP : AnalyticOnNhd ℂ P U) (hPfin : ∀ z ∈ U, analyticOrderAt P z ≠ ⊤)
    (hTU : Set.MapsTo T U U) (hB : ∀ z ∈ U, B z ≠ 0)
    (hfactor : ∀ z ∈ U, f z = P z ^ k * G z)
    (htf : ∀ z ∈ U, f (T z) = A z * f z)
    (htP : ∀ z ∈ U, P (T z) = B z * P z)
    (hleft : ∀ z ∈ U, ContinuousAt (fun w => G (T w)) z)
    (hright : ∀ z ∈ U, ContinuousAt (fun w => (A w / B w ^ k) * G w) z) :
    ∀ z ∈ U, G (T z) = (A z / B z ^ k) * G z := by
  intro z hz
  apply continuous_eq_at_of_eq_off_divisor hU hz (hP z hz) (hPfin z hz)
    (hleft z hz) (hright z hz)
  intro w hw hPw
  exact quotient_transition_off_zero k w hPw (hB w hw) (hfactor w hw)
    (hfactor (T w) (hTU hw)) (htf w hw) (htP w hw)

end Nagata.LocalDivision

end

section

namespace Nagata.CoefficientSpaces

/-- The literal multiplication map restricted to actual automorphic sections. -/
noncomputable def multiplySection (τ γ : ℂ) (n : ℤ) (P : ℂ → ℂ) (k : ℕ) :
    Nagata.W08.automorphicSections τ n γ →ₗ[ℂ] (ℂ → ℂ) :=
  (multiplyPower P k).comp (Nagata.W08.automorphicSections τ n γ).subtype

/-- No nonzero source section is lost in the positive-index coefficient image.
The omitted point contributes no fake section because both representatives are
normalized to zero there. -/
theorem multiplySection_injective (τ γ : ℂ) (n : ℤ) (P : ℂ → ℂ) (k : ℕ)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤) :
    Function.Injective (multiplySection τ γ n P k) := by
  intro f g heq
  have hoff : Set.EqOn f.val g.val {z | z ≠ 0} := by
    apply Nagata.LocalDivision.multiply_power_injective_on
      isOpen_ne k hP hPfin
      (fun z hz => (f.property.2.1 z hz).continuousAt)
      (fun z hz => (g.property.2.1 z hz).continuousAt)
    intro z hz
    exact congrFun heq z
  apply Nagata.W08.automorphicSections_ext
  exact hoff

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces

/-- The exact degree and multiplier of a quotient coefficient. -/
theorem quotient_multiplier_identity {γ δ z : ℂ} (hδ : δ ≠ 0) (hz : z ≠ 0)
    (n s : ℤ) (k : ℕ) :
    (γ * z ^ (-n)) / (δ * z ^ (-s)) ^ k =
      (γ / δ ^ k) * z ^ (-(n - (k : ℤ) * s)) := by
  have he : -(n - (k : ℤ) * s) = -n - (-s) * (k : ℤ) := by ring
  rw [he, zpow_sub₀ hz, zpow_mul, zpow_natCast, mul_pow]
  field_simp

theorem exists_automorphic_quotient {τ γ δ : ℂ} {n s : ℤ}
    (hτ : τ ≠ 0) (hδ : δ ≠ 0)
    (f : Nagata.W08.automorphicSections τ n γ)
    (P : Nagata.W08.automorphicSections τ s δ)
    (hf : AnalyticOnNhd ℂ f.val {z | z ≠ 0})
    (hP : AnalyticOnNhd ℂ P.val {z | z ≠ 0}) (k : ℕ)
    (hzero : ∀ z ≠ 0, P.val z = 0 → deriv P.val z ≠ 0 ∧
      (k : ℕ∞) ≤ analyticOrderAt f.val z) :
    ∃ G : Nagata.W08.automorphicSections τ (n - (k : ℤ) * s) (γ / δ ^ k),
      ∀ z ≠ 0, f.val z = P.val z ^ k * G.val z := by
  obtain ⟨G, hG, hfactor, hGoutside⟩ :=
    Nagata.LocalDivision.exists_global_analytic_quotient isOpen_ne hf hP k hzero
  have hPfin : ∀ z ≠ 0, analyticOrderAt P.val z ≠ ⊤ := by
    intro z hz
    by_cases hPz : P.val z = 0
    · rw [(hP z hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hPz (hzero z hz hPz).1]
      simp
    · rw [(hP z hz).analyticOrderAt_eq_zero.mpr hPz]
      simp
  have heq : ∀ z ≠ 0, G (τ * z) =
      ((γ * z ^ (-n)) / (δ * z ^ (-s)) ^ k) * G z := by
    apply Nagata.LocalDivision.quotient_transition_global isOpen_ne k hP hPfin
      (fun z hz => mul_ne_zero hτ hz)
      (fun z hz => mul_ne_zero hδ (zpow_ne_zero _ hz)) hfactor
      (fun z hz => f.property.2.2 z hz) (fun z hz => P.property.2.2 z hz)
    · intro z hz
      exact (hG (τ * z) (mul_ne_zero hτ hz)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)
    · intro z hz
      have hA : ContinuousAt (fun w : ℂ => γ * w ^ (-n)) z :=
        continuousAt_const.mul (continuousAt_zpow₀ z (-n) (Or.inl hz))
      have hB : ContinuousAt (fun w : ℂ => δ * w ^ (-s)) z :=
        continuousAt_const.mul (continuousAt_zpow₀ z (-s) (Or.inl hz))
      exact (hA.div (hB.pow k) (pow_ne_zero k
        (mul_ne_zero hδ (zpow_ne_zero _ hz)))).mul (hG z hz).continuousAt

  refine ⟨⟨G, ?_⟩, hfactor⟩
  refine ⟨hGoutside 0 (by simp), ?_, ?_⟩
  · intro z hz
    exact (hG z hz).differentiableAt
  · intro z hz
    rw [heq z hz, quotient_multiplier_identity hδ hz]

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Multipliers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Scalar normalization of automorphic multipliers; Low- and high-degree coefficient-space correspondence
-/

section

/-! Explicit normalization of an arbitrary nonzero complex multiplier and
choice of a logarithmic frame with a nonintegral theta interval endpoint. -/
noncomputable section
namespace Nagata.W02

/-- Real exponent carrying the absolute value of the multiplier. -/
def multiplierSigma (τ : ℝ) (γ : ℂ) : ℝ := Real.log ‖γ‖ / Real.log τ

/-- Unit-norm phase, defined directly from the original multiplier. -/
def multiplierPhase (γ : ℂ) : ℂ := γ / (‖γ‖ : ℂ)

/-- The real scaling is exactly the multiplier norm. -/
theorem rpow_multiplierSigma {τ : ℝ} {γ : ℂ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hγ : γ ≠ 0) :
    τ ^ multiplierSigma τ γ = ‖γ‖ := by
  have hl : Real.log τ ≠ 0 := ne_of_lt (Real.log_neg hτ hτ1)
  rw [Real.rpow_def_of_pos hτ, multiplierSigma]
  have hm : Real.log τ * (Real.log ‖γ‖ / Real.log τ) = Real.log ‖γ‖ :=
    mul_div_cancel₀ _ hl
  rw [hm, Real.exp_log (norm_pos_iff.mpr hγ)]

/-- The phase is genuinely unit norm, for every nonzero multiplier. -/
theorem norm_multiplierPhase {γ : ℂ} (hγ : γ ≠ 0) : ‖multiplierPhase γ‖ = 1 := by
  unfold multiplierPhase
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hγ)]

/-- The original complex multiplier is recovered exactly, with all real/complex
coercions explicit. -/
theorem multiplier_factorization {τ : ℝ} {γ : ℂ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hγ : γ ≠ 0) :
    γ = multiplierPhase γ * ((τ ^ multiplierSigma τ γ : ℝ) : ℂ) := by
  rw [rpow_multiplierSigma hτ hτ1 hγ]
  unfold multiplierPhase
  have hnorm : (‖γ‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hγ)
  exact (div_mul_cancel₀ γ hnorm).symm

/-- Frame center forcing the source interval's left endpoint to be one half. -/
def thetaFrameCenter (n σ : ℝ) : ℝ := (σ - 1 / 2) / n

theorem thetaFrameCenter_endpoint {n : ℝ} (hn : 0 < n) (σ : ℝ) :
    σ - thetaFrameCenter n σ * n = 1 / 2 := by
  unfold thetaFrameCenter
  rw [div_mul_cancel₀ _ (ne_of_gt hn)]
  ring

theorem half_not_integer : (1 / 2 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  have hz0 : (0 : ℤ) < z := by
    exact_mod_cast (show (0 : ℝ) < (z : ℝ) by rw [hz]; norm_num)
  have hz1 : z < (1 : ℤ) := by
    exact_mod_cast (show (z : ℝ) < 1 by rw [hz]; norm_num)
  omega

theorem thetaFrameCenter_nonintegral {n : ℝ} (hn : 0 < n) (σ : ℝ) :
    σ - thetaFrameCenter n σ * n ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rw [thetaFrameCenter_endpoint hn]
  exact half_not_integer

/-- Fully explicit phase/exponent/frame choices for arbitrary γ in ℂ*. No
unit-norm or nonintegrality premise is left to the caller. -/
theorem exists_normalized_multiplier_frame {n τ : ℝ} {γ : ℂ}
    (hn : 0 < n) (hτ : 0 < τ) (hτ1 : τ < 1) (hγ : γ ≠ 0) :
    ∃ (σ x0 : ℝ) (ε : ℂ), ‖ε‖ = 1 ∧
      γ = ε * ((τ ^ σ : ℝ) : ℂ) ∧
      σ - x0 * n = 1 / 2 ∧
      σ - x0 * n ∉ Set.range (Int.cast : ℤ → ℝ) := by
  exact ⟨multiplierSigma τ γ, thetaFrameCenter n (multiplierSigma τ γ), multiplierPhase γ,
    norm_multiplierPhase hγ, multiplier_factorization hτ hτ1 hγ,
    thetaFrameCenter_endpoint hn _, thetaFrameCenter_nonintegral hn _⟩

end Nagata.W02

end
end

section

/-!
# Scalar arithmetic of marked bundle presentations
-/
namespace Nagata.BundleArithmetic

/-- Subtracting x₀ times degree yields the first theta interval's U_j. -/
theorem first_interval_parameter (d m j s a Δ x₀ : ℝ)
    (hs : s = 9 * x₀ - Δ) :
    ((d - 3 * m) * ((s + a) / 3) + (m - j) * a) -
        x₀ * (3 * (d - 3 * m)) =
      (3 * (d - 3 * m)) / 9 * (a - Δ) + (m - j) * a := by
  rw [hs]
  ring

/-- The corresponding parameter for the second block's untwisted source. -/
theorem second_interval_parameter (d j s a Δ x₀ : ℝ)
    (hs : s = 9 * x₀ - Δ) :
    (d - 3 * j) * ((s + a) / 3) - x₀ * (3 * (d - 3 * j)) =
      (3 * (d - 3 * j)) / 9 * (a - Δ) := by
  rw [hs]
  ring

end Nagata.BundleArithmetic

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineObstructions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Restriction and obstruction along projective lines
-/

section

/-! A prime of a one-variable polynomial ring disjoint from its nonzero
coefficients has height at most one, by localization to the fraction field. -/
noncomputable section
namespace Nagata.W04.Dimension
open Polynomial
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem polynomial_height_le_one (I : Ideal R[X]) [I.IsPrime]
    (hC : I.comap Polynomial.C = ⊥) : I.height ≤ 1 := by
  let K := FractionRing R
  let M : Submonoid R[X] := (nonZeroDivisors R).map Polynomial.C
  have hd : Disjoint (M : Set R[X]) (I : Set R[X]) := by
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨r, hr, rfl⟩ hp
    have hr0 : r = 0 := by
      have : r ∈ I.comap Polynomial.C := hp
      simpa [hC] using this
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) hr0
  let J : Ideal K[X] := I.map (algebraMap R[X] K[X])
  have : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M K[X] I inferInstance hd
  have he : J.height = I.height := IsLocalization.height_map_of_disjoint M I hd
  rw [← he]
  apply (Ideal.height_le_iff (n := 1)).mpr
  intro Q hQ hQJ
  have : Q.IsPrime := hQ
  have hQ0 : Q = ⊥ := by
    by_contra hQ0
    have : Q.IsMaximal := IsPrime.to_maximal_ideal hQ0
    exact hQJ.ne (Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' hQJ.le)
  simp [hQ0]

end Nagata.W04.Dimension

end
end

section

noncomputable section
namespace Nagata.W04.Dimension
open MvPolynomial

variable (K : Type*) [Field K] (n : ℕ)

def lastVariableEquiv : MvPolynomial (Fin (n + 1)) K ≃ₐ[K]
    Polynomial (MvPolynomial (Fin n) K) :=
  (MvPolynomial.renameEquiv K finSuccEquivLast).trans
    (MvPolynomial.optionEquivLeft K (Fin n))

end Nagata.W04.Dimension

end
end

section

/-! Actual restrictions of plane forms to the tangent-parabola line arrangement. -/
noncomputable section
namespace Nagata.W04.ReducibleSquare

variable {K : Type*} [Field K]

/-- Homogeneous coordinates on Y=i²-iU in the affine parameter U. -/
def lineSubstitution (i : K) : Fin 3 → Polynomial K :=
  ![Polynomial.X, Polynomial.C (i ^ 2) - Polynomial.C i * Polynomial.X, 1]

/-- The actual polynomial restriction homomorphism from plane forms to component i. -/
def lineRestriction (i : K) : MvPolynomial (Fin 3) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (lineSubstitution i)

end Nagata.W04.ReducibleSquare

end
end

section

/-! Explicit rational marks for the reducible square-case construction. -/
noncomputable section
namespace Nagata.W04.ReducibleSquare
open Polynomial

/-- The common marks with affine x-coordinates 2,...,k, in the parameter U=-x. -/
def markTail {K : Type*} [CommSemiring K] (k : ℕ) : K[X] :=
  ∏ j ∈ Finset.range (k - 1), (X + C ((j + 2 : ℕ) : K))

/-- First marked x-coordinate: k+1 on component zero and 1 on all others. -/
def firstMark (k i : ℕ) : ℕ := if i = 0 then k + 1 else 1

/-- Actual polynomial vanishing at the k chosen marks on component i. -/
def markPolynomial {K : Type*} [CommSemiring K] (k i : ℕ) : K[X] :=
  (X + C ((firstMark k i : ℕ) : K)) * markTail k

end Nagata.W04.ReducibleSquare

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineConfigurations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transverse projective line arrangements; Extension of finite tuples by additional distinct points
-/

section

/-!
# Concrete reduced line arrangement for the alternative square-case argument
-/
noncomputable section
namespace Nagata.W06.LineArrangement
open scoped BigOperators

/-- Positive x-coordinate of mark s, where U=-x. The first mark of line zero
is moved from 1 to k+1; every other first mark remains 1. -/
def markedCoordinate (k i : ℕ) (s : Fin k) : ℕ :=
  if s.val = 0 then Nagata.W04.ReducibleSquare.firstMark k i else s.val + 1

variable {K : Type*} [Field K]

/-- Affine graph of line i in the U-coordinate. -/
def graphValue (i : ℕ) (U : K) : K := (i : K) ^ 2 - (i : K) * U

/-- The actual affine line equation evaluated at a point. -/
def lineValue (i : ℕ) (U Y : K) : K := Y - graphValue i U

/-- The k marked points of component i, in actual affine coordinates (U,Y). -/
def markedPoint (K : Type*) [Field K] (k : ℕ) (i s : Fin k) : K × K :=
  let U : K := -(markedCoordinate k i.val s : K)
  (U, graphValue i.val U)

end Nagata.W06.LineArrangement

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_BinaryForms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Binary homogeneous factorization and prime line equations
-/

section

/-! Shared genuine homogeneous-coefficient model for finite matrix and dimension
arguments. No geometric or cardinality conclusion is part of the definitions. -/
noncomputable section
namespace Nagata.W02

/-- Ternary exponent vectors with sum k. -/
def DegreeExponent (k : ℕ) := {d : Fin 3 →₀ ℕ // d.degree = k}

instance degreeExponentFintype (k : ℕ) : Fintype (DegreeExponent k) :=
  ((Finsupp.finite_of_degree_le (σ := Fin 3) k).subset
    (fun _ h => le_of_eq h)).fintype

/-- Proved identification with the actual supported coefficient submodule. -/
def homogeneousCoefficientEquiv (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) R k ≃ₗ[R] (DegreeExponent k →₀ R) :=
  (LinearEquiv.ofEq _ _
    (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin 3) R k)).trans
      (AddMonoidAlgebra.supportedEquivFinsupp {d : Fin 3 →₀ ℕ | d.degree = k})

@[simp] theorem homogeneousCoefficientEquiv_apply (R : Type*) [CommRing R]
    (k : ℕ) (F : MvPolynomial.homogeneousSubmodule (Fin 3) R k) (e : DegreeExponent k) :
    homogeneousCoefficientEquiv R k F e = F.val.coeff e.val := rfl

@[simp] theorem homogeneousCoefficientEquiv_symm_single (R : Type*) [CommRing R]
    (k : ℕ) (e : DegreeExponent k) (c : R) :
    (((homogeneousCoefficientEquiv R k).symm (Finsupp.single e c)) :
      MvPolynomial (Fin 3) R) = MvPolynomial.monomial e.val c := by
  apply AddMonoidAlgebra.coeff_injective
  change (((Finsupp.supportedEquivFinsupp (R := R)
    {d : Fin 3 →₀ ℕ | d.degree = k}).symm (Finsupp.single e c)) :
      (Fin 3 →₀ ℕ) →₀ R) = Finsupp.single e.val c
  exact Finsupp.supportedEquivFinsupp_symm_single _ e c

end Nagata.W02

end
end

section

/-! The exact dimension of degree-k ternary homogeneous forms, for the square
case's evaluation-map dimension argument. All objects are the actual mathlib
MvPolynomial homogeneous submodules. -/
noncomputable section
namespace Nagata.W02

/-- Explicit finite enumeration by the genuine finsupp antidiagonal. -/
def degreeExponentEquiv (k : ℕ) :
    DegreeExponent k ≃ ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 3)) k) where
  toFun d := ⟨d.val, by
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨by simpa only [← Finsupp.degree_eq_sum] using d.property,
      Finset.subset_univ _⟩⟩
  invFun d := ⟨d.val, by
    have hd := (Finset.mem_finsuppAntidiag.mp d.property).1
    simpa only [← Finsupp.degree_eq_sum] using hd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance homogeneousFiniteDimensional (K : Type*) [Field K] (k : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin 3) K k) :=
  (homogeneousCoefficientEquiv K k).symm.finiteDimensional

end Nagata.W02

end
end

section

/-! Actual splitting of binary homogeneous complex polynomials. The coordinate
factor at infinity is retained with exponent d−natDegree(dehomogenization). -/
noncomputable section
namespace Nagata.W02
open MvPolynomial

abbrev BinaryForm := MvPolynomial (Fin 2) ℂ

def binaryLinear (r : ℂ) : BinaryForm := X 0 - C r * X 1

def binaryRootProduct (s : Multiset ℂ) : BinaryForm := (s.map binaryLinear).prod

def binaryAffineHom : BinaryForm →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)

@[simp] theorem binaryAffineHom_linear (r : ℂ) :
    binaryAffineHom (binaryLinear r) = Polynomial.X - Polynomial.C r := by
  rw [binaryLinear, map_sub, map_mul]
  simp [binaryAffineHom]

@[simp] theorem binaryAffineHom_rootProduct (s : Multiset ℂ) :
    binaryAffineHom (binaryRootProduct s) = (s.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [binaryRootProduct]
  | @cons r s ih =>
    simp only [binaryRootProduct, Multiset.map_cons, Multiset.prod_cons] at *
    rw [map_mul, binaryAffineHom_linear, ih]

end Nagata.W02

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MatrixLimits
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Basis coordinates, maximal minors, and limits of finite matrices
-/

section

/-! Genuine basis-coordinate identities for finite jet matrices. -/
noncomputable section
open Module
namespace Nagata.Workers.W11
variable {ι κ V K : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V]

/-- The matrix of a linear jet map is its values on a genuine domain basis. -/
def basisJetMatrix (e : Basis ι K V) (J : V →ₗ[K] (κ → K)) : Matrix κ ι K :=
  fun row col => J (e col) row

end Nagata.Workers.W11

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Affine chart maps, genuine jets, and universal incidence equations
-/

section

namespace Nagata.W27

noncomputable section

open MvPolynomial

/-- Point and Taylor-order indices, allowing a different required order at
each point, including order zero. -/
abbrev PlaneJet (r : ℕ) (m : Fin r → ℕ) :=
  (i : Fin r) × {ab : Fin (m i) × Fin (m i) // ab.1.val + ab.2.val < m i}

end

end Nagata.W27

end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

section LinearEquations

variable {R : Type*} [CommRing R]
variable {σ κ ρ : Type*} [Fintype κ]

/-- A coefficient-linear equation whose entries are polynomial in the
point coordinates. -/
def coefficientEquation (A : Matrix ρ κ (MvPolynomial σ R))
    (p : σ → R) (c : κ → R) (row : ρ) : R :=
  ∑ col, eval p (A row col) * c col

theorem coefficientEquation_add (A : Matrix ρ κ (MvPolynomial σ R))
    (p : σ → R) (c c' : κ → R) (row : ρ) :
    coefficientEquation A p (c + c') row =
      coefficientEquation A p c row + coefficientEquation A p c' row := by
  simp [coefficientEquation, mul_add, Finset.sum_add_distrib]

theorem coefficientEquation_smul (A : Matrix ρ κ (MvPolynomial σ R))
    (p : σ → R) (a : R) (c : κ → R) (row : ρ) :
    coefficientEquation A p (a • c) row = a * coefficientEquation A p c row := by
  simp only [coefficientEquation, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  exact mul_left_comm _ _ _

/-- The coefficient linear map defining the jet conditions at fixed points. -/
def coefficientLinearMap (A : Matrix ρ κ (MvPolynomial σ R)) (p : σ → R) :
    (κ → R) →ₗ[R] (ρ → R) where
  toFun c row := coefficientEquation A p c row
  map_add' c c' := funext (coefficientEquation_add A p c c')
  map_smul' a c := funext (coefficientEquation_smul A p a c)

/-- Common zero set of a family of actual polynomials. No topological or
geometric consequence is built into this definition. -/
def polynomialZeroSet {τ : Type*} (f : τ → MvPolynomial σ R) : Set (σ → R) :=
  {p | ∀ t, eval p (f t) = 0}

end LinearEquations

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

attribute [local instance] Classical.decEq

/-- All global ternary monomials of degree exactly `d`; these columns are
independent of the affine charts chosen at the marked points. -/
abbrev HomogeneousMonomial (d : ℕ) := Nagata.W02.DegreeExponent d

variable {R : Type*} [CommRing R]

/-- A genuine coefficient linear equivalence for the full space of
degree-`d` homogeneous ternary forms. -/
def homogeneousCoordinates (d : ℕ) :
    homogeneousSubmodule (Fin 3) R d ≃ₗ[R] (HomogeneousMonomial d → R) :=
  (Nagata.W02.homogeneousCoefficientEquiv R d).trans
    (Finsupp.linearEquivFunOnFinite R R (HomogeneousMonomial d))

@[simp] theorem homogeneousCoordinates_apply (d : ℕ)
    (F : homogeneousSubmodule (Fin 3) R d) (a : HomogeneousMonomial d) :
    homogeneousCoordinates d F a = F.val.coeff a.val := rfl

@[simp] theorem homogeneousCoordinates_symm_coeff (d : ℕ)
    (c : HomogeneousMonomial d → R) (a : HomogeneousMonomial d) :
    ((homogeneousCoordinates d).symm c).val.coeff a.val = c a := by
  exact congrFun ((homogeneousCoordinates d).apply_symm_apply c) a

@[simp] theorem homogeneousCoordinates_symm_single (d : ℕ)
    (a : HomogeneousMonomial d) (z : R) :
    ((homogeneousCoordinates d).symm (Pi.single a z)).val = monomial a.val z := by
  simp [homogeneousCoordinates, Finsupp.linearEquivFunOnFinite_symm_single]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {ι R : Type*} [CommRing R]

/-- Translation with indeterminate point coordinates. The coefficients are
actual polynomials in the point variables. -/
def universalTranslate (i : ι) :
    MvPolynomial (Fin 2) R →+*
      MvPolynomial (Fin 2) (MvPolynomial (ι × Fin 2) R) :=
  eval₂Hom (C.comp C) (fun j => X j + C (X (i, j)))

/-- An actual Taylor coefficient polynomial, without a binomial-formula
assumption. -/
def universalJetCoefficient (i : ι) (s : Fin 2 →₀ ℕ)
    (f : MvPolynomial (Fin 2) R) : MvPolynomial (ι × Fin 2) R :=
  (universalTranslate i f).coeff s

theorem universalJetCoefficient_add (i : ι) (s : Fin 2 →₀ ℕ)
    (f g : MvPolynomial (Fin 2) R) :
    universalJetCoefficient i s (f + g) =
      universalJetCoefficient i s f + universalJetCoefficient i s g := by
  simp [universalJetCoefficient]

theorem universalJetCoefficient_C_mul (i : ι) (s : Fin 2 →₀ ℕ)
    (a : R) (f : MvPolynomial (Fin 2) R) :
    universalJetCoefficient i s (C a * f) =
      C a * universalJetCoefficient i s f := by
  simp [universalJetCoefficient, universalTranslate, coeff_C_mul]

end Nagata.W27

end
end

section

/-!
# Polynomial equations for affine plane jets
-/

namespace Nagata.W27

noncomputable section

open scoped BigOperators
open MvPolynomial

section Determinants

variable {R : Type*} [CommRing R]
variable {σ κ ρ : Type*} [Fintype κ] [DecidableEq κ]

/-- Full-column-size minor polynomial, with rows selected by `s`.
Repeated row selections cause no problem and require no artificial
ordering of the finite column set. -/
def minorPolynomial (A : Matrix ρ κ (MvPolynomial σ R)) (s : κ → ρ) :
    MvPolynomial σ R :=
  Matrix.det (fun i j => A (s i) j)

end Determinants

end

end Nagata.W27

end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

/-- Affine Zariski topology: the topology generated by principal open sets
on which a multivariate polynomial does not vanish. -/
@[reducible] def affineZariski (σ R : Type*) [CommRing R] : TopologicalSpace (σ → R) :=
  TopologicalSpace.generateFrom
    (Set.range fun f : MvPolynomial σ R => {p : σ → R | eval p f ≠ 0})

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Actual dehomogenization in chart `c`, with the two surviving coordinates
ordered by `Fin.succAbove`. -/
def directChartHom (c : Fin 3) : MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C (Fin.insertNth (α := fun _ : Fin 3 => MvPolynomial (Fin 2) R) c 1 X)

def directChartLinearMap (c : Fin 3) :
    MvPolynomial (Fin 3) R →ₗ[R] MvPolynomial (Fin 2) R where
  toFun := directChartHom c
  map_add' := (directChartHom c).map_add
  map_smul' a f := by simp [smul_eq_C_mul, directChartHom]

def universalJetLinearMap {ι : Type*} (i : ι) (s : Fin 2 →₀ ℕ) :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (ι × Fin 2) R where
  toFun := universalJetCoefficient i s
  map_add' := universalJetCoefficient_add i s
  map_smul' a f := by
    simp only [smul_eq_C_mul, universalJetCoefficient_C_mul, RingHom.id_apply]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {r : ℕ} {R : Type*} [CommRing R]

/-- The actual two-variable exponent selected by a finite plane jet row. -/
def planeJetExponent {m : Fin r → ℕ} (row : PlaneJet r m) : Fin 2 →₀ ℕ :=
  Nagata.Workers.W30.exponentPair row.2.val.1.val row.2.val.2.val

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

attribute [local instance] Classical.decEq

variable {R : Type*} [CommRing R]

variable {r : ℕ}

/-- Polynomial jet of one actual global homogeneous form at one point chart. -/
def chartJetPolynomialMap (c : Fin r → Fin 3) (d : ℕ) (m : Fin r → ℕ)
    (row : PlaneJet r m) :
    homogeneousSubmodule (Fin 3) R d →ₗ[R] MvPolynomial (Fin r × Fin 2) R :=
  (universalJetLinearMap row.1 (planeJetExponent row)).comp
    ((directChartLinearMap (c row.1)).comp (homogeneousSubmodule (Fin 3) R d).subtype)

/-- The matrix uses a single basis of the global homogeneous form space,
regardless of which affine chart is selected at each individual point. -/
def chartPlaneJetMatrix (c : Fin r → Fin 3) (d : ℕ) (m : Fin r → ℕ) :
    Matrix (PlaneJet r m) (HomogeneousMonomial d) (MvPolynomial (Fin r × Fin 2) R) :=
  fun row col => chartJetPolynomialMap c d m row
    ((homogeneousCoordinates d).symm (Pi.single col 1))

end Nagata.W27

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Factorization
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous factorization and height-one prime generators
-/

section

namespace Nagata.Workers.W30

open UniqueFactorizationMonoid

noncomputable section

attribute [local instance] OAI.Nagata.Workers.W30.instDecidableEqAssociatesTernaryPolynomial
/-- No equation multiplicity is discarded: equality of canonical multiplicity
vectors is equivalent to association of nonzero polynomial equations. -/
theorem equationMultiplicity_eq_iff {F G : TernaryPolynomial} (hF : F ≠ 0) (hG : G ≠ 0) :
    equationMultiplicity F = equationMultiplicity G ↔ Associated F G := by
  constructor
  · intro h
    have ha := associated_of_factorization_eq (Associates.mk F) (Associates.mk G)
      (Associates.mk_ne_zero.mpr hF) (Associates.mk_ne_zero.mpr hG) h
    exact Associates.mk_eq_mk_iff_associated.mp (associated_iff_eq.mp ha)
  · intro h
    unfold equationMultiplicity
    rw [Associates.mk_eq_mk_iff_associated.mpr h]

theorem associatePrincipalIdeal_injective : Function.Injective associatePrincipalIdeal := by
  intro a b h
  apply (Ideal.associatesEquivIsPrincipal TernaryPolynomial).injective
  exact Subtype.ext h

@[simp] theorem associatePrincipalIdeal_mk (F : TernaryPolynomial) :
    associatePrincipalIdeal (Associates.mk F) = Ideal.span {F} := rfl

theorem equationIdealCycle_eq_iff {F G : TernaryPolynomial} (hF : F ≠ 0) (hG : G ≠ 0) :
    equationIdealCycle F = equationIdealCycle G ↔ Associated F G := by
  change Finsupp.mapDomain associatePrincipalIdeal (equationMultiplicity F) =
    Finsupp.mapDomain associatePrincipalIdeal (equationMultiplicity G) ↔ _
  rw [(Finsupp.mapDomain_injective associatePrincipalIdeal_injective).eq_iff,
    equationMultiplicity_eq_iff hF hG]

/-- Every supported associate class is prime. -/
theorem equationMultiplicity_support_prime (F : TernaryPolynomial)
    {a : Associates TernaryPolynomial} (ha : a ∈ (equationMultiplicity F).support) :
    Prime a := by
  apply prime_of_normalized_factor a
  simpa only [equationMultiplicity, support_factorization, Multiset.mem_toFinset] using ha

/-- The effective ideal cycle is supported on nonzero prime principal ideals. -/
theorem equationIdealCycle_support (F : TernaryPolynomial)
    {I : Ideal TernaryPolynomial} (hI : I ∈ (equationIdealCycle F).support) :
    I.IsPrime ∧ I ≠ ⊥ ∧ I.IsPrincipal := by
  classical
  rw [equationIdealCycle,
    Finsupp.mapDomain_support_of_injective associatePrincipalIdeal_injective] at hI
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hI
  have hprime := equationMultiplicity_support_prime F ha
  obtain ⟨P, rfl⟩ := Associates.mk_surjective a
  have hP : Prime P := Associates.prime_mk.mp hprime
  rw [associatePrincipalIdeal_mk]
  exact ⟨(Ideal.span_singleton_prime hP.ne_zero).mpr hP,
    fun h => hP.ne_zero (Ideal.span_singleton_eq_bot.mp h), inferInstance⟩

/-- Each cycle coefficient is the full factor multiplicity, without merging
nonassociated factors. -/
theorem equationIdealCycle_coefficient (F : TernaryPolynomial)
    (a : Associates TernaryPolynomial) :
    equationIdealCycle F (associatePrincipalIdeal a) = equationMultiplicity F a := by
  exact Finsupp.mapDomain_apply associatePrincipalIdeal_injective _ _

end
end Nagata.Workers.W30

end

section

/-! Homogeneous factorization by degree induction on actual multivariate polynomials. -/

namespace Nagata.Workers.W30

open MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [Field K]

/-- The top homogeneous component never vanishes for a nonzero polynomial. -/
lemma topHomogeneousComponent_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨a,ha,hdeg⟩ := Finset.exists_mem_eq_sup p.support
    (support_nonempty.mpr hp) (fun a => a.sum fun _ e => e)
  intro hz
  have hz' := congrArg (fun polynomial : MvPolynomial σ K => polynomial.coeff a) hz
  have heq : a.degree = p.totalDegree := hdeg.symm
  have hc : p.coeff a = 0 := by
    simpa [coeff_homogeneousComponent, heq] using hz'
  exact (mem_support_iff.mp ha) hc

/-- Only the two top-degree components contribute to the top component of a product. -/
lemma topHomogeneousComponent_mul (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p*q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  have hdecomp : p*q =
      (∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p) *
      (∑ j ∈ Finset.range (q.totalDegree+1), homogeneousComponent j q) := by
    rw [sum_homogeneousComponent, sum_homogeneousComponent]
  rw [hdecomp]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single p.totalDegree]
  · rw [Finset.sum_eq_single q.totalDegree]
    · rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous p.totalDegree p).mul
          (homogeneousComponent_isHomogeneous q.totalDegree q))]
      simp
    · intro j hj hne
      rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous p.totalDegree p).mul
          (homogeneousComponent_isHomogeneous j q))]
      simp only [ite_eq_right_iff]
      intro h
      exfalso
      apply hne
      omega
    · simp
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous i p).mul
        (homogeneousComponent_isHomogeneous j q))]
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hne' : p.totalDegree + q.totalDegree ≠ i+j := by omega
    simp [hne']
  · simp

lemma degree_pos_of_nonzero_nonunit {p : MvPolynomial σ K} (hp : p ≠ 0)
    (hu : ¬ IsUnit p) : 0 < p.totalDegree := by
  by_contra hn
  have hz : p.totalDegree = 0 := by omega
  have heq := totalDegree_eq_zero_iff_eq_C.mp hz
  have hc : p.coeff 0 ≠ 0 := by
    intro hc
    apply hp
    rw [heq,hc,C_0]
  apply hu
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc).map C

/-- Every nonzero homogeneous polynomial is, up to a unit, a finite product of
irreducible homogeneous polynomials. Repeated factors are retained in the multiset. -/
theorem exists_homogeneous_irreducible_factors (p : MvPolynomial σ K) {d : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous d) :
    ∃ L : Multiset (MvPolynomial σ K),
      (∀ P ∈ L, Irreducible P ∧ P.IsHomogeneous P.totalDegree) ∧ Associated L.prod p := by
  classical
  suffices H : ∀ n (p : MvPolynomial σ K), p.totalDegree = n → p ≠ 0 →
      p.IsHomogeneous n → ∃ L : Multiset (MvPolynomial σ K),
      (∀ P ∈ L, Irreducible P ∧ P.IsHomogeneous P.totalDegree) ∧ Associated L.prod p from
    H d p (hhom.totalDegree hp) hp hhom
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hdeg hp hhom
    by_cases hu : IsUnit p
    · refine ⟨0, by simp, ?_⟩
      simpa using (associated_one_iff_isUnit.mpr hu).symm
    rcases irreducible_or_factor hu with hirr | ⟨a,b,hau,hbu,hab⟩
    · refine ⟨{p}, ?_, ?_⟩
      · intro P hP
        have heq : P = p := Multiset.mem_singleton.mp hP
        subst P
        exact ⟨hirr, by simpa only [hdeg] using hhom⟩
      · simp
    · have ha : a ≠ 0 := by intro h; simp [h] at hab; exact hp hab
      have hb : b ≠ 0 := by intro h; simp [h] at hab; exact hp hab
      have hsum : a.totalDegree+b.totalDegree = n := by
        rw [← totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
      have hapos := degree_pos_of_nonzero_nonunit ha hau
      have hbpos := degree_pos_of_nonzero_nonunit hb hbu
      let A := homogeneousComponent a.totalDegree a
      let B := homogeneousComponent b.totalDegree b
      have hA : A ≠ 0 := topHomogeneousComponent_ne_zero ha
      have hB : B ≠ 0 := topHomogeneousComponent_ne_zero hb
      have hAh : A.IsHomogeneous a.totalDegree := homogeneousComponent_isHomogeneous _ _
      have hBh : B.IsHomogeneous b.totalDegree := homogeneousComponent_isHomogeneous _ _
      have hprod : A*B = p := by
        change homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b = p
        rw [← topHomogeneousComponent_mul, ← hab, hsum,
          homogeneousComponent_of_mem hhom]
        simp
      obtain ⟨L,hL,hLp⟩ := ih a.totalDegree (by omega) A (hAh.totalDegree hA) hA hAh
      obtain ⟨M,hM,hMp⟩ := ih b.totalDegree (by omega) B (hBh.totalDegree hB) hB hBh
      refine ⟨L+M, ?_, ?_⟩
      · intro P hP
        exact (Multiset.mem_add.mp hP).elim (hL P) (hM P)
      · rw [Multiset.prod_add, ← hprod]
        exact hLp.mul_mul hMp

end Nagata.Workers.W30

end

section

/-! Units preserve genuine homogeneity; all irreducible factors of homogeneous forms are homogeneous. -/
namespace Nagata.Workers.W30
open MvPolynomial UniqueFactorizationMonoid
variable {σ K : Type*} [Field K]

lemma unit_polynomial_totalDegree (u : (MvPolynomial σ K)ˣ) :
    (u : MvPolynomial σ K).totalDegree = 0 := by
  have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
  simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, totalDegree_one] at h
  omega

lemma homogeneous_of_associated {p q : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (h : Associated p q) : q.IsHomogeneous d := by
  obtain ⟨u,rfl⟩ := h
  have hu : (u : MvPolynomial σ K).IsHomogeneous 0 :=
    (totalDegree_zero_iff_isHomogeneous σ).mp (unit_polynomial_totalDegree u)
  simpa only [add_zero] using hp.mul hu

/-- All irreducible factors returned by the actual UFD factorization are homogeneous. -/
theorem factors_homogeneous {p : MvPolynomial σ K} {d : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous d) :
    ∀ f ∈ factors p, f.IsHomogeneous f.totalDegree := by
  classical
  obtain ⟨L,hL,hprod⟩ := exists_homogeneous_irreducible_factors p hp hhom
  have hrel : Multiset.Rel Associated (factors p) L :=
    factors_unique irreducible_of_factor (fun f hf => (hL f hf).1)
      ((factors_prod hp).trans hprod.symm)
  intro f hf
  obtain ⟨g,hg,hfg⟩ := Multiset.exists_mem_of_rel_of_mem hrel hf
  have hgHom := homogeneous_of_associated (hL g hg).2 hfg.symm
  have hf0 : f ≠ 0 := (prime_of_factor f hf).ne_zero
  simpa only [hgHom.totalDegree hf0] using hgHom

end Nagata.Workers.W30

end

section

/-! Arbitrary divisors, including reducible and nonreduced divisors, preserve homogeneity. -/
namespace Nagata.Workers.W30
open MvPolynomial UniqueFactorizationMonoid
variable {σ K : Type*} [Field K]

lemma homogeneous_multiset_prod (L : Multiset (MvPolynomial σ K))
    (hL : ∀ f ∈ L, f.IsHomogeneous f.totalDegree) :
    L.prod.IsHomogeneous (L.map MvPolynomial.totalDegree).sum := by
  induction L using Multiset.induction_on with
  | empty => simpa using (isHomogeneous_one σ K)
  | @cons f L ih =>
    simpa only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons] using
      (hL f (Multiset.mem_cons_self _ _)).mul
        (ih (fun g hg => hL g (Multiset.mem_cons_of_mem hg)))

/-- Every actual polynomial divisor of a nonzero homogeneous polynomial is homogeneous. -/
theorem homogeneous_of_dvd {p f : MvPolynomial σ K} {d : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous d) (hf : f ∣ p) :
    f.IsHomogeneous f.totalDegree := by
  classical
  have hf0 : f ≠ 0 := by rintro rfl; exact hp (by simpa using hf)
  have hfac : ∀ a ∈ factors f, a.IsHomogeneous a.totalDegree := by
    intro a ha
    have hairr : Irreducible a := irreducible_of_factor a ha
    have hadvd : a ∣ p :=
      (Multiset.dvd_prod ha).trans ((factors_prod hf0).dvd.trans hf)
    obtain ⟨b,hb,hab⟩ := exists_mem_factors_of_dvd hp hairr hadvd
    have hah := homogeneous_of_associated (factors_homogeneous hp hhom b hb) hab.symm
    simpa only [hah.totalDegree hairr.ne_zero] using hah
  have hprod := homogeneous_multiset_prod (factors f) hfac
  have hfh := homogeneous_of_associated hprod (factors_prod hf0)
  simpa only [hfh.totalDegree hf0] using hfh

end Nagata.Workers.W30

end

section

/-! Homogeneity of a principal ideal is equivalent to genuine polynomial homogeneity. -/
namespace Nagata.Workers.W30
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [Field K]

/-- A homogeneous principal ideal has a homogeneous generator. -/
theorem homogeneous_of_span_homogeneous {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hI : (Ideal.span ({f} : Set (MvPolynomial σ K))).IsHomogeneous
      (homogeneousSubmodule σ K)) : f.IsHomogeneous f.totalDegree := by
  have hfmem : f ∈ Ideal.span ({f} : Set (MvPolynomial σ K)) := Ideal.subset_span (by simp)
  have hcompEq (D : DirectSum.Decomposition (homogeneousSubmodule σ K)) :
      (D.decompose' f f.totalDegree : MvPolynomial σ K) = homogeneousComponent f.totalDegree f := by
    rw [Subsingleton.elim D MvPolynomial.decomposition,
      MvPolynomial.decomposition.decompose'_apply]
  have hcomp := (hI.mem_iff.mp hfmem) f.totalDegree
  rw [← DirectSum.Decomposition.decompose'_eq, hcompEq] at hcomp
  exact homogeneous_of_dvd (topHomogeneousComponent_ne_zero hf)
    (homogeneousComponent_isHomogeneous _ _) (Ideal.mem_span_singleton.mp hcomp)

/-- Conversely, a homogeneous equation generates a homogeneous ideal. -/
theorem span_homogeneous_of_homogeneous {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    (Ideal.span ({f} : Set (MvPolynomial σ K))).IsHomogeneous (homogeneousSubmodule σ K) := by
  apply Ideal.homogeneous_span
  intro x hx
  have heq : x = f := Set.mem_singleton_iff.mp hx
  subst x
  exact ⟨d,hf⟩

end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_IdealCycles
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Reconstruction of effective homogeneous prime ideal cycles
-/

section

/-! Reconstruct an equation from any finite effective cycle of prime associate classes. -/
namespace Nagata.Workers.W30
open UniqueFactorizationMonoid
noncomputable section

local instance cycleAssociateDecidableEq_red1a66_1 : DecidableEq (Associates TernaryPolynomial) := Classical.decEq _
/-- Choose an actual polynomial representing the product of prime classes with weights. -/
def cycleEquation (D : Associates TernaryPolynomial →₀ ℕ) : TernaryPolynomial :=
  Classical.choose (Associates.mk_surjective (D.prod fun a n => a ^ n))

@[simp] theorem cycleEquation_mk (D : Associates TernaryPolynomial →₀ ℕ) :
    Associates.mk (cycleEquation D) = D.prod (fun a n => a ^ n) :=
  Classical.choose_spec (Associates.mk_surjective (D.prod fun a n => a ^ n))

theorem cycleEquation_nonzero (D : Associates TernaryPolynomial →₀ ℕ)
    (hD : ∀ a ∈ D.support, Prime a) : cycleEquation D ≠ 0 := by
  classical
  apply Associates.mk_ne_zero.mp
  rw [cycleEquation_mk, ← Finsupp.prod_toMultiset]
  exact Multiset.prod_ne_zero_of_prime D.toMultiset (fun a ha => hD a ((D.mem_toMultiset a).mp ha))

/-- Full multiplicities of an arbitrary finite effective prime cycle are recovered exactly. -/
theorem cycleEquation_multiplicity (D : Associates TernaryPolynomial →₀ ℕ)
    (hD : ∀ a ∈ D.support, Prime a) : equationMultiplicity (cycleEquation D) = D := by
  classical
  unfold equationMultiplicity factorization
  rw [cycleEquation_mk, ← Finsupp.prod_toMultiset,
    normalizedFactors_prod_of_prime (fun a ha => hD a ((D.mem_toMultiset a).mp ha)),
    Finsupp.toMultiset_toFinsupp]

theorem cycleEquation_idealCycle (D : Associates TernaryPolynomial →₀ ℕ)
    (hD : ∀ a ∈ D.support, Prime a) :
    equationIdealCycle (cycleEquation D) = D.mapDomain associatePrincipalIdeal := by
  classical
  rw [equationIdealCycle, cycleEquation_multiplicity D hD]

end
end Nagata.Workers.W30

end

section

/-! Zero-cycle exclusion and multiplicities of nonreduced equations. -/
namespace Nagata.Workers.W30

@[simp] theorem equationIdealCycle_one : equationIdealCycle (1 : TernaryPolynomial) = 0 := by
  simp only [equationIdealCycle, equationMultiplicity, Associates.mk_one,
    factorization_one, Finsupp.mapDomain_zero]

theorem equationIdealCycle_zero_iff {F : TernaryPolynomial} (hF : F ≠ 0) :
    equationIdealCycle F = 0 ↔ IsUnit F := by
  rw [← equationIdealCycle_one, equationIdealCycle_eq_iff hF one_ne_zero,
    associated_one_iff_isUnit]

/-- A nonzero effective cycle has positive polynomial degree. -/
theorem degree_pos_of_equationIdealCycle_ne_zero {F : TernaryPolynomial}
    (hF : F ≠ 0) (hcycle : equationIdealCycle F ≠ 0) : 0 < F.totalDegree := by
  exact degree_pos_of_nonzero_nonunit hF (fun hu => hcycle ((equationIdealCycle_zero_iff hF).mpr hu))

end Nagata.Workers.W30

end

section

/-! Exact divisibility meaning of prime ideal cycle support. -/
namespace Nagata.Workers.W30
open UniqueFactorizationMonoid
noncomputable section
local instance supportAssociateDecidableEq : DecidableEq (Associates TernaryPolynomial) := Classical.decEq _

/-- A principal ideal occurs precisely when its generator is a prime divisor of the equation. -/
theorem span_mem_equationIdealCycle_iff (F f : TernaryPolynomial) (hF : F ≠ 0) :
    Ideal.span ({f} : Set TernaryPolynomial) ∈ (equationIdealCycle F).support ↔
      Prime f ∧ f ∣ F := by
  classical
  rw [Finsupp.mem_support_iff, ← associatePrincipalIdeal_mk,
    equationIdealCycle_coefficient, ← Finsupp.mem_support_iff]
  change Associates.mk f ∈ (factorization (Associates.mk F)).support ↔ _
  rw [support_factorization, Multiset.mem_toFinset,
    mem_normalizedFactors_iff (Associates.mk_ne_zero.mpr hF),
    Associates.prime_mk, Associates.mk_dvd_mk]

end
end Nagata.Workers.W30

end

section

/-! Reconstructing actual finite cycles of nonzero prime principal ideals. -/
namespace Nagata.Workers.W30
noncomputable section

/-- Associate class of a principal ideal; unsupported nonprincipal ideals map to zero. -/
def principalIdealAssociate (I : Ideal TernaryPolynomial) : Associates TernaryPolynomial := by
  classical
  exact if h : I.IsPrincipal then (Ideal.associatesEquivIsPrincipal TernaryPolynomial).symm ⟨I,h⟩
    else 0

theorem associatePrincipalIdeal_principalIdealAssociate (I : Ideal TernaryPolynomial)
    (hI : I.IsPrincipal) : associatePrincipalIdeal (principalIdealAssociate I) = I := by
  classical
  simp only [principalIdealAssociate, dite_eq_left hI, associatePrincipalIdeal]
  exact congrArg Subtype.val ((Ideal.associatesEquivIsPrincipal TernaryPolynomial).apply_symm_apply ⟨I,hI⟩)

theorem principalIdealAssociate_prime (I : Ideal TernaryPolynomial)
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (hprin : I.IsPrincipal) :
    Prime (principalIdealAssociate I) := by
  obtain ⟨f,hf⟩ := Associates.mk_surjective (principalIdealAssociate I)
  have hid : Ideal.span ({f} : Set TernaryPolynomial) = I := by
    rw [← associatePrincipalIdeal_mk, hf,
      associatePrincipalIdeal_principalIdealAssociate I hprin]
  have hf0 : f ≠ 0 := by
    intro h
    apply hI0
    rw [← hid,h,Ideal.span_singleton_eq_bot.mpr rfl]
  rw [← hf]
  exact Associates.prime_mk.mpr ((Ideal.span_singleton_prime hf0).mp (hid.symm ▸ hI))

/-- Every finite effective cycle on actual nonzero prime principal ideals is the
factor cycle of a nonzero polynomial. -/
theorem exists_equation_of_prime_principal_cycle (D : Ideal TernaryPolynomial →₀ ℕ)
    (hD : ∀ I ∈ D.support, I.IsPrime ∧ I ≠ ⊥ ∧ I.IsPrincipal) :
    ∃ F : TernaryPolynomial, F ≠ 0 ∧ equationIdealCycle F = D := by
  classical
  let A := D.mapDomain principalIdealAssociate
  have hA : ∀ a ∈ A.support, Prime a := by
    intro a ha
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    exact principalIdealAssociate_prime I (hD I hI).1 (hD I hI).2.1 (hD I hI).2.2
  refine ⟨cycleEquation A, cycleEquation_nonzero A hA, ?_⟩
  rw [cycleEquation_idealCycle A hA]
  change (D.mapDomain principalIdealAssociate).mapDomain associatePrincipalIdeal = D
  rw [← Finsupp.mapDomain_comp]
  calc
    D.mapDomain (associatePrincipalIdeal ∘ principalIdealAssociate) = D.mapDomain id :=
      Finsupp.mapDomain_congr (fun I hI =>
        associatePrincipalIdeal_principalIdealAssociate I (hD I hI).2.2)
    _ = D := Finsupp.mapDomain_id

end
end Nagata.Workers.W30

end

section

/-! Homogeneous equations correspond to finite effective cycles of homogeneous prime principal ideals. -/
namespace Nagata.Workers.W30
open MvPolynomial UniqueFactorizationMonoid
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- Every prime ideal in the cycle of a homogeneous equation is genuinely homogeneous. -/
theorem equationIdealCycle_homogeneous {F : TernaryPolynomial} {d : ℕ}
    (hF : F ≠ 0) (hhom : F.IsHomogeneous d) {I : Ideal TernaryPolynomial}
    (hI : I ∈ (equationIdealCycle F).support) :
    I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) := by
  classical
  rw [equationIdealCycle,
    Finsupp.mapDomain_support_of_injective associatePrincipalIdeal_injective] at hI
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨f,rfl⟩ := Associates.mk_surjective a
  have hs : Ideal.span ({f} : Set TernaryPolynomial) ∈ (equationIdealCycle F).support := by
    rw [equationIdealCycle,
      Finsupp.mapDomain_support_of_injective associatePrincipalIdeal_injective]
    exact Finset.mem_image.mpr ⟨Associates.mk f,ha,rfl⟩
  have hdiv := ((span_mem_equationIdealCycle_iff F f hF).mp hs).2
  rw [associatePrincipalIdeal_mk]
  exact span_homogeneous_of_homogeneous (homogeneous_of_dvd hF hhom hdiv)

/-- If every ideal in the factor cycle is homogeneous, the equation is homogeneous. -/
theorem homogeneous_of_equationIdealCycle {F : TernaryPolynomial} (hF : F ≠ 0)
    (hhom : ∀ I ∈ (equationIdealCycle F).support,
      I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ)) :
    F.IsHomogeneous F.totalDegree := by
  have hfac : ∀ f ∈ factors F, f.IsHomogeneous f.totalDegree := by
    intro f hf
    have hprime : Prime f := prime_of_factor f hf
    have hdiv : f ∣ F := (Multiset.dvd_prod hf).trans (factors_prod hF).dvd
    have hs := (span_mem_equationIdealCycle_iff F f hF).mpr ⟨hprime,hdiv⟩
    exact homogeneous_of_span_homogeneous hprime.ne_zero (hhom _ hs)
  have hprod := homogeneous_multiset_prod (factors F) hfac
  have hFhom := homogeneous_of_associated hprod (factors_prod hF)
  simpa only [hFhom.totalDegree hF] using hFhom

/-- Every finite effective cycle of actual homogeneous nonzero prime principal ideals
comes from a nonzero homogeneous polynomial, with every multiplicity preserved. -/
theorem exists_homogeneous_equation_of_prime_principal_cycle
    (D : Ideal TernaryPolynomial →₀ ℕ)
    (hD : ∀ I ∈ D.support, I.IsPrime ∧ I ≠ ⊥ ∧ I.IsPrincipal ∧
      I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ)) :
    ∃ F : TernaryPolynomial, F ≠ 0 ∧ F.IsHomogeneous F.totalDegree ∧
      equationIdealCycle F = D := by
  obtain ⟨F,hF,hcycle⟩ := exists_equation_of_prime_principal_cycle D
    (fun I hI => ⟨(hD I hI).1,(hD I hI).2.1,(hD I hI).2.2.1⟩)
  refine ⟨F,hF,homogeneous_of_equationIdealCycle hF ?_,hcycle⟩
  intro I hI
  rw [hcycle] at hI
  exact (hD I hI).2.2.2

end
end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartMultiplicityBridge
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
attribute [-simp] _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Equivalence of projective and affine ideal-power multiplicity
-/

section

/-!
# Concrete chart evaluation and local-ring bridges
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

abbrev ChartLocalRing (b : Fin 3) (p : PlanePoint) :=
  AffineMultiplicity.PointLocalRing (chartCoordinates b p)

/-- The homogeneous coordinate functions in the genuine local ring of chart
`b`; the distinguished coordinate is one. -/
def localHomogeneousCoordinates (b : Fin 3) (p : PlanePoint) :
    Fin 3 → ChartLocalRing b p :=
  fun j => if h : j = b then 1 else
    algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)
      (MvPolynomial.X ⟨j, h⟩)

/-- A homogeneous coordinate which is nonzero at the point is a unit in the
local ring. This is the actual denominator used on projective chart overlaps. -/
theorem localHomogeneousCoordinates_isUnit (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) :
    IsUnit (localHomogeneousCoordinates b p c) := by
  by_cases hcb : c = b
  · simp [localHomogeneousCoordinates, hcb]
  · simp only [localHomogeneousCoordinates, dite_eq_right hcb]
    apply (AffineMultiplicity.residueEval_isUnit (chartCoordinates b p) _).mpr
    simpa [chartCoordinates] using div_ne_zero hc hb

/-- The invertible denominator for the substitution from chart `c` into the
local ring of chart `b`. Its invertibility has just been proved. -/
def localChartDenominatorUnit (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) : (ChartLocalRing b p)ˣ :=
  (localHomogeneousCoordinates_isUnit b c p hb hc).unit

/-- The concrete rational substitution on an overlap of affine projective
charts, with values in the actual local ring at the target point. -/
def chartTransitionToLocalRing (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) :
    MvPolynomial (ChartVariables c) ℂ →+* ChartLocalRing b p :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)).comp
      MvPolynomial.C)
    (fun j => (↑((localChartDenominatorUnit b c p hb hc)⁻¹) : ChartLocalRing b p) *
      localHomogeneousCoordinates b p j.val)

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ProjectiveMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ordinary projective multiplicity of homogeneous equations; Homogeneous equations up to scalar association
-/

section

/-!
# Projective classes of nonzero homogeneous plane equations

The parameter space is the actual projectivization of the vector space of
degree-`d` homogeneous ternary complex polynomials. Equations are identified
only by nonzero constant multiples, not by equality of their zero sets. Thus
nonreduced equations retain their principal ideals and their local orders.
-/

noncomputable section

namespace Nagata.W16

open Nagata.ProjectiveGeometry

abbrev HomogeneousFormSpace (d : ℕ) :=
  ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d)

/-- Nonzero homogeneous equations modulo nonzero complex scalar. -/
abbrev PlaneEquationClass (d : ℕ) := Projectivization ℂ (HomogeneousFormSpace d)

/-- A positive-degree equation class. The Cartier-divisor correspondence is
not included as a structure field or an assumption. -/
structure PositivePlaneEquation where
  degree : ℕ
  degree_pos : 0 < degree
  equationClass : PlaneEquationClass degree

def formVector {d : ℕ} (F : NonzeroHomogeneousForm d) : HomogeneousFormSpace d :=
  ⟨F.polynomial, F.homogeneous⟩

theorem formVector_ne_zero {d : ℕ} (F : NonzeroHomogeneousForm d) : formVector F ≠ 0 := by
  intro h
  exact F.nonzero (congrArg Subtype.val h)

def classOfForm {d : ℕ} (F : NonzeroHomogeneousForm d) : PlaneEquationClass d :=
  Projectivization.mk ℂ (formVector F) (formVector_ne_zero F)

def classRepresentative {d : ℕ} (C : PlaneEquationClass d) : NonzeroHomogeneousForm d where
  polynomial := C.rep.val
  homogeneous := C.rep.property
  nonzero := by
    intro h
    apply C.rep_nonzero
    exact Subtype.ext h

theorem representative_totalDegree {d : ℕ} (C : PlaneEquationClass d) :
    (classRepresentative C).polynomial.totalDegree = d :=
  (classRepresentative C).totalDegree_eq

end Nagata.W16

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_EffectiveCurves
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Effective cycles, their equations, and equation-independent degrees
-/

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16 MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

theorem curveDegree_pos (C : EffectivePlaneCurve) : 0 < curveDegree C :=
  (curveEquation_spec C).2.2.1

@[simp] theorem curveEquation_idealCycle (C : EffectivePlaneCurve) :
    equationIdealCycle (curveEquation C) = C.val := (curveEquation_spec C).2.2.2

def curveEquationClass (C : EffectivePlaneCurve) : PositivePlaneEquation :=
  ⟨curveDegree C, curveDegree_pos C, classOfForm (curveForm C)⟩

/-- An actual positive-degree projective equation class gives its zero-divisor cycle. -/
def curveOfEquation (E : PositivePlaneEquation) : EffectivePlaneCurve :=
  ⟨equationIdealCycle (classRepresentative E.equationClass).polynomial, by
    constructor
    · intro hzero
      obtain ⟨u, hu⟩ := (equationIdealCycle_zero_iff (classRepresentative E.equationClass).nonzero).mp hzero
      have hd0 : (classRepresentative E.equationClass).polynomial.totalDegree = 0 := by
        rw [← hu]
        exact unit_polynomial_totalDegree u
      exact (Nat.ne_of_gt E.degree_pos) ((representative_totalDegree E.equationClass).symm.trans hd0)
    · intro I hI
      have hp := equationIdealCycle_support _ hI
      exact ⟨hp.1, hp.2.1, hp.2.2,
        equationIdealCycle_homogeneous (classRepresentative E.equationClass).nonzero
          (classRepresentative E.equationClass).homogeneous hI⟩⟩

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16 Nagata.ProjectiveGeometry

/-- Local multiplicity uses the actual affine chart maximal-ideal powers,
equivalently the actual regular local-ring order used by the manuscript. -/
def curveMultiplicityAtLeast (C : EffectivePlaneCurve) (p : PlanePoint) (m : ℕ) : Prop :=
  multiplicityAtLeast (curveEquation C) p m

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16

def curveOfForm {d : ℕ} (F : NonzeroHomogeneousForm d) (hd : 0 < d) : EffectivePlaneCurve :=
  curveOfEquation ⟨d, hd, classOfForm F⟩

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalCharts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic normal charts and their invertible Jacobians; Multiplicity in analytic normal charts; Equations for the inverse analytic normal chart
-/

section

/-!
# A genuine local analytic normal-coordinate chart
-/

noncomputable section
namespace Nagata.Workers.W28

abbrev ComplexPlane := ℂ × ℂ

/-- Evaluate an actual two-variable polynomial on the complex affine plane. -/
def planePolynomialEval (G : MvPolynomial (Fin 2) ℂ) (z : ComplexPlane) : ℂ :=
  MvPolynomial.eval (fun i => if i = 0 then z.1 else z.2) G

/-- Tangential coordinate and actual polynomial defining equation. -/
def polynomialNormalCoordinates (G : MvPolynomial (Fin 2) ℂ)
    (z : ComplexPlane) : ComplexPlane := (z.1, planePolynomialEval G z)

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- The continuous linear map given by the two actual polynomial partials. -/
def polynomialGradient (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    ComplexPlane →L[ℂ] ℂ :=
  planePolynomialEval (MvPolynomial.pderiv 0 G) p • ContinuousLinearMap.fst ℂ ℂ ℂ +
  planePolynomialEval (MvPolynomial.pderiv 1 G) p • ContinuousLinearMap.snd ℂ ℂ ℂ

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientIdeals
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local coefficient ideals and ideal-power order
-/

section

/-!
# Local top-coefficient and fiber multiplicity

The local algebra in `prop:squares` is performed on actual nested polynomials
`K[U][W]`. Order at `(a,c)` means membership in the power of the genuine
point ideal generated by `U-a` and `W-c`. All subtraction of orders is natural
truncated subtraction.
-/

noncomputable section
open Polynomial
open scoped BigOperators

namespace Nagata.W18

/-- The actual maximal point ideal in the nested bivariate polynomial ring. -/
def nestedPointIdeal {K : Type*} [CommRing K] (a c : K) :
    Ideal (Polynomial (Polynomial K)) :=
  Ideal.span {C (X - C a), X - C (C c)}

/-- Restriction to the marked base fiber is coefficientwise evaluation `U=a`. -/
def fiberRestriction {K : Type*} [CommRing K] (a : K) :
    Polynomial (Polynomial K) →+* Polynomial K :=
  mapRingHom (evalRingHom a)

end Nagata.W18

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SquareLinear
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Linear algebra, dimensions, and arithmetic of square configurations
-/

section

/-! The actual highest normal coefficient modulo a possibly reducible equation.
No domain structure on the quotient is assumed. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial

/-- Polynomial of residue classes along the principal equation G. -/
def normalResiduePolynomial {A : Type*} [CommRing A] (G : A) (F : A[X]) :
    Polynomial (A ⧸ Ideal.span ({G} : Set A)) :=
  F.map (Ideal.Quotient.mk (Ideal.span ({G} : Set A)))

end Nagata.Workers.W24

end
end

section

/-!
Actual restricted homogeneous polynomial functions for the square argument.
These retain precisely the homogeneous lifts produced in §1's normal-polynomial
construction. We do not identify this space with every global section of a
line bundle; that stronger identification is unnecessary for these lifts.
Projective sheaf descent is a separate geometric interface.
-/
noncomputable section
namespace Nagata.Workers.W24
open MvPolynomial

/-- The ordinary vector space of homogeneous plane forms of degree n. -/
abbrev PlaneForms (n : Nat) := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ n

/-- Simultaneous evaluation of actual homogeneous forms at chosen coordinates. -/
def homogeneousEvaluation {ι : Type*} (n : Nat) (a : ι → Fin 3 → ℂ) :
    PlaneForms n →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => ((MvPolynomial.aeval (a i)).toLinearMap).comp
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ n).subtype

@[simp] theorem homogeneousEvaluation_apply {ι : Type*} (n : Nat)
    (a : ι → Fin 3 → ℂ) (F : PlaneForms n) (i : ι) :
    homogeneousEvaluation n a F i = MvPolynomial.eval (a i) F.val := rfl

end Nagata.Workers.W24

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalCoefficients
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Principal restrictions and local normal coefficient families
-/

section

noncomputable section
namespace Nagata.W18

variable {K : Type*} [CommRing K]

/-- Coordinate 0 is the base variable U; coordinate 1 is the fiber variable W. -/
def bivariateToNested : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]

/-- The inverse substitution sends inner X to coordinate 0 and outer X to 1. -/
def nestedToBivariate : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

theorem nestedToBivariate_comp_bivariateToNested :
    (nestedToBivariate (K := K)).comp bivariateToNested = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [bivariateToNested, nestedToBivariate]
  · intro i
    fin_cases i <;> simp [bivariateToNested, nestedToBivariate]

theorem bivariateToNested_comp_nestedToBivariate :
    (bivariateToNested (K := K)).comp nestedToBivariate = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro p
    have h : bivariateToNested.comp
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) =
        (Polynomial.C : Polynomial K →+* Polynomial (Polynomial K)) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp [bivariateToNested]
      · simp [bivariateToNested]
    simpa [nestedToBivariate] using RingHom.congr_fun h p
  · simp [nestedToBivariate, bivariateToNested]

/-- The two concrete polynomial coordinate rings are isomorphic. -/
def bivariateNestedEquiv : MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  RingEquiv.ofRingHom bivariateToNested nestedToBivariate
    bivariateToNested_comp_nestedToBivariate nestedToBivariate_comp_bivariateToNested

end Nagata.W18

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Line restriction of homogeneous equations and arrangement products
-/

section

noncomputable section
namespace Nagata.Workers.W24
open Polynomial
open scoped BigOperators

/-- The actual affine graph polynomial of line i, using U=-x. -/
def affineLineGraph (K : Type*) [CommRing K] (i : ℕ) : K[X] :=
  C ((i : K) ^ 2) - C (i : K) * X

/-- Equation of the entire reduced line union in the actual affine plane ring. -/
def lineUnionEquation (K : Type*) [CommRing K] (k : ℕ) : Polynomial (Polynomial K) :=
  ∏ i : Fin k, (X - C (affineLineGraph K i.val))

end Nagata.Workers.W24

end
end

section

/-!
Homogeneous restriction bridge for the reduced square arrangement, in genuine
ternary coordinates (U,Y,Z). This works before setting Z=1, so no saturation
or unproved projective-section assertion is hidden in noncancellation.
-/
noncomputable section
namespace Nagata.Workers.W24
open scoped BigOperators

/-- Binary homogeneous graph Y=i² Z-i U; binary coordinates are U,Z. -/
def homogeneousLineGraph (K : Type*) [CommRing K] (i : ℕ) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C ((i : K) ^ 2) * MvPolynomial.X 1 -
    MvPolynomial.C (i : K) * MvPolynomial.X 0

/-- The actual homogeneous linear equation Y-i²Z+iU. -/
def homogeneousLineEquation (K : Type*) [CommRing K] (i : ℕ) : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 1 - (MvPolynomial.C ((i : K) ^ 2) * MvPolynomial.X 2 -
    MvPolynomial.C (i : K) * MvPolynomial.X 0)

/-- Regard the actual ternary ring as polynomials in Y with binary U,Z coefficients. -/
def ternaryAsPolynomialInY (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 3) 1)).trans
    (MvPolynomial.finSuccEquiv K 2)

/-- Binary restrictions are ordinary ring evaluations in the Y variable. -/
def homogeneousLineRestriction {K : Type*} [CommRing K]
    (R : MvPolynomial (Fin 3) K) (i : ℕ) : MvPolynomial (Fin 2) K :=
  (ternaryAsPolynomialInY K R).eval (homogeneousLineGraph K i)

/-- Explicit homogeneous coordinate substitution (U,Y,Z)=(U,i²Z-iU,Z). -/
def homogeneousLineSubstitution (K : Type*) [CommRing K] (i : ℕ) :
    Fin 3 → MvPolynomial (Fin 2) K :=
  ![MvPolynomial.X 0, homogeneousLineGraph K i, MvPolynomial.X 1]

/-- Homogeneous equation of the reduced union of k lines. -/
def homogeneousLineUnion (K : Type*) [CommRing K] (k : ℕ) : MvPolynomial (Fin 3) K :=
  ∏ i : Fin k, homogeneousLineEquation K i.val

end Nagata.Workers.W24

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineSmoothness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Smooth points and gradients of line arrangements
-/

section

/-!
# Partial-derivative certificates at the explicit line-arrangement marks

The ambient ring is the genuine iterated polynomial ring K[U][Y].
The Y-partial derivative is the ordinary derivative in the outer variable.
We prove its evaluation is a product of nonzero other-component factors.
This gives an explicit hypersurface nonsingularity certificate, without an
assumed smoothness predicate or an asserted geometric bridge.
-/
noncomputable section
namespace Nagata.W06.LineArrangement
open Polynomial
open scoped BigOperators

/-- Evaluation of an actual bivariate polynomial at affine coordinates (U,Y). -/
def planeEval {K : Type*} [CommRing K] (P : Polynomial (Polynomial K)) (U Y : K) : K :=
  P.eval₂ (Polynomial.evalRingHom U) Y

variable {K : Type*} [Field K]

@[simp] theorem eval_affineLineGraph (i : ℕ) (U : K) :
    (Nagata.Workers.W24.affineLineGraph K i).eval U = graphValue i U := by
  simp [Nagata.Workers.W24.affineLineGraph, graphValue]

end Nagata.W06.LineArrangement

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedPoints
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Choice of nine distinct marked parameters avoiding integral displacements
-/

section

/-!
# Explicit nine marked parameters
-/

namespace Nagata.W06

/-- Positive arithmetic-progression displacements of total `Δ`. -/
noncomputable def nineDisplacement (Δ : ℝ) (i : Fin 9) : ℝ := Δ * ((i.val : ℝ) + 1) / 45

/-- Exponents for the nine marked points in the manuscript. -/
noncomputable def markedExponent (Δ : ℝ) (i : Fin 9) : ℝ := 1 / 2 - nineDisplacement Δ i

end Nagata.W06

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TorusCharts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Common charts and compactness of the multiplicative torus; Local charts and chart coverage of the multiplicative torus; Holomorphic fibre charts of multiplier line bundles; Connectedness of the multiplicative torus
-/

section

/-! Fixed chart bounds in §3: genuine complex exponential and logarithmic
period lattice. Quotient and marked-point bridges are proved from these bounds. -/
namespace Nagata.Workers.W05
open Filter
open scoped Topology

/-- A positive real period larger than the disk diameter forces the deck index to vanish. -/
theorem integer_mul_small {R L : ℝ} (hR : 0 < R) (hL : 2 * R < |L|)
    (k : ℤ) (hk : |(k : ℝ) * L| < 2 * R) : k = 0 := by
  rw [abs_mul] at hk
  have habs : |(k : ℝ)| < 1 := by
    by_contra hh
    have hge : 1 ≤ |(k : ℝ)| := le_of_not_gt hh
    nlinarith [abs_nonneg (k : ℝ)]
  have hkI : |k| < 1 := by exact_mod_cast habs
  have hkIbound := abs_lt.mp hkI
  omega

/-- Real and imaginary parts of a difference between two points in the disk. -/
theorem disk_difference_bounds {R : ℝ} {x y : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    |(y - x).re| < 2 * R ∧ |(y - x).im| < 2 * R := by
  have hnorm : ‖y - x‖ < 2 * R := lt_of_le_of_lt (norm_sub_le y x) (by linarith)
  exact ⟨(Complex.abs_re_le_norm _).trans_lt hnorm,
    (Complex.abs_im_le_norm _).trans_lt hnorm⟩

/-- No nonzero logarithmic period can join two points in the fixed disk. -/
theorem common_disk_lattice_unique {R L : ℝ} (hR : 0 < R)
    (hRpi : R < Real.pi / 2) (hL : 2 * R < |L|) {x y : ℂ}
    (hx : ‖x‖ < R) (hy : ‖y‖ < R) (a b : ℤ)
    (hxy : y - x = (a : ℂ) * (L : ℂ) + (b : ℂ) * (2 * Real.pi * Complex.I)) :
    a = 0 ∧ b = 0 ∧ y = x := by
  obtain ⟨hre, him⟩ := disk_difference_bounds hx hy
  have heqre : (y - x).re = (a : ℝ) * L := by
    simpa using congrArg Complex.re hxy
  have heqim : (y - x).im = (b : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hxy
  have ha : a = 0 := integer_mul_small hR hL a (heqre ▸ hre)
  have hpiper : 2 * R < |2 * Real.pi| := by
    rw [abs_of_pos (mul_pos (by norm_num) Real.pi_pos : 0 < 2 * Real.pi)]
    linarith [Real.pi_pos]
  have hb : b = 0 := integer_mul_small hR hpiper b (heqim ▸ him)
  refine ⟨ha, hb, ?_⟩
  apply sub_eq_zero.mp
  simpa [ha, hb] using hxy

/-- A positive real period as an actual nonzero complex number. -/
noncomputable def positivePeriod (τ : ℝ) (hτ : 0 < τ) : ℂˣ :=
  Units.mk0 (τ : ℂ) (by exact_mod_cast ne_of_gt hτ)

/-- The covering-space point tau^s, expressed through the genuine real logarithm. -/
noncomputable def rayPoint (τ s : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((s * Real.log τ : ℝ) : ℂ)) (Complex.exp_ne_zero _)

/-- The actual covering-space chart x ↦ tau^x0 exp x. -/
noncomputable def chartPoint (τ x0 : ℝ) (x : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp ((x0 * Real.log τ : ℝ) : ℂ) * Complex.exp x)
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))

/-- The common chart into the genuine set quotient of nonzero complex points. -/
noncomputable def torusChart (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) (x : ℂ) :
    Nagata.W21.TorusPoint (positivePeriod τ hτ) :=
  Nagata.W21.torusPointMk (positivePeriod τ hτ) (chartPoint τ x0 x)

/-- Exponential orbit equality gives precisely the manuscript's logarithmic lattice. -/
theorem exp_orbit_lattice {τ : ℝ} (hτ : 0 < τ) (x y : ℂ) (a : ℤ)
    (h : Complex.exp y = (τ : ℂ) ^ a * Complex.exp x) :
    ∃ b : ℤ, y - x = (a : ℂ) * (Real.log τ : ℂ) +
      (b : ℂ) * (2 * Real.pi * Complex.I) := by
  have hexp : Complex.exp y = Complex.exp ((a : ℂ) * (Real.log τ : ℂ) + x) := by
    rw [Complex.exp_add, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hτ]
    exact h
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨b, ?_⟩
  rw [hb]
  ring

/-- The same fixed disk maps injectively to the multiplicative torus quotient. -/
theorem torusChart_injective_on_disk {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R)
    (hRpi : R < Real.pi / 2) (hlog : 2 * R < |Real.log τ|) (x0 : ℝ) :
    Set.InjOn (torusChart τ hτ x0) {x : ℂ | ‖x‖ < R} := by
  intro x hx y hy hxy
  have horbit : Nagata.W21.torusOrbitSetoid (positivePeriod τ hτ)
      (chartPoint τ x0 x) (chartPoint τ x0 y) := Quotient.exact hxy
  obtain ⟨a, ha⟩ := (Nagata.W21.torusOrbitSetoid_iff_coe _ _ _).mp horbit
  have he : Complex.exp y = (τ : ℂ) ^ a * Complex.exp x := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero ((x0 * Real.log τ : ℝ) : ℂ))
    simpa only [chartPoint, positivePeriod, Units.val_mk0, mul_assoc, mul_left_comm] using ha
  obtain ⟨b, hb⟩ := exp_orbit_lattice hτ x y a he
  exact (common_disk_lattice_unique hR hRpi hlog hx hy a b hb).2.2.symm

noncomputable def markedGapValues (x0 : ℝ) (xi : Fin 9 → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun i => min (x0 - xi i) (1 - (x0 - xi i)))

theorem markedGapValues_nonempty (x0 : ℝ) (xi : Fin 9 → ℝ) :
    (markedGapValues x0 xi).Nonempty := by
  classical
  exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

/-- The actual finite minimum δ_P used in the manuscript. -/
noncomputable def markedGap (x0 : ℝ) (xi : Fin 9 → ℝ) : ℝ :=
  (markedGapValues x0 xi).min' (markedGapValues_nonempty x0 xi)

end Nagata.Workers.W05

end

section

namespace Nagata.Workers.W05

/-- The logarithmic ray is literally the positive real power used in the source. -/
theorem rayPoint_eq_real_rpow {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    (rayPoint τ s : ℂ) = ((τ ^ s : ℝ) : ℂ) := by
  simp only [rayPoint, Units.val_mk0, Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
  congr 2
  ring

end Nagata.Workers.W05

end

section

/-! Actual local homeomorphisms for injective open pieces of the period quotient. -/
namespace Nagata.W21

/-- Saturation under the period action, expressed with actual inverse images. -/
theorem torusPointMk_preimage_image {G : Type*} [CommGroup G] (τ : G) (U : Set G) :
    torusPointMk τ ⁻¹' (torusPointMk τ '' U) =
      ⋃ k : ℤ, (fun z : G ↦ τ ^ k * z) ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨k, hk⟩ := (torusPointMk_eq_iff τ z u).mp he.symm
    exact Set.mem_iUnion.mpr ⟨k, by simpa only [Set.mem_preimage, hk] using hu⟩
  · intro hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact ⟨τ ^ k * z, hk, ((torusPointMk_eq_iff τ z (τ ^ k * z)).mpr ⟨k, rfl⟩).symm⟩

/-- The period quotient map is open, proved from continuous translations. -/
theorem isOpenMap_torusPointMk {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] (τ : G) : IsOpenMap (torusPointMk τ) := by
  intro U hU
  apply (isQuotientMap_torusPointMk τ).isOpen_preimage.mp
  rw [torusPointMk_preimage_image]
  exact isOpen_iUnion fun k : ℤ ↦ hU.preimage (continuous_const.mul continuous_id)

/-- Every genuinely injective open piece supplies an actual local homeomorphism
onto its image in the torus quotient. The chart injectivity must be proved by the caller. -/
noncomputable def torusLocalChart {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] (τ : G) (U : Set G) (hU : IsOpen U)
    (hinj : Set.InjOn (torusPointMk τ) U) : OpenPartialHomeomorph G (TorusPoint τ) :=
  OpenPartialHomeomorph.ofContinuousOpen
    (Set.InjOn.toPartialEquiv (torusPointMk τ) U hinj)
    (by change ContinuousOn (torusPointMk τ) U; exact (continuous_torusPointMk τ).continuousOn)
    (by change IsOpenMap (torusPointMk τ); exact isOpenMap_torusPointMk τ)
    (by change IsOpen U; exact hU)

@[simp] theorem torusLocalChart_source {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] (τ : G) (U : Set G) (hU : IsOpen U)
    (hinj : Set.InjOn (torusPointMk τ) U) : (torusLocalChart τ U hU hinj).source = U := rfl

@[simp] theorem torusLocalChart_target {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] (τ : G) (U : Set G) (hU : IsOpen U)
    (hinj : Set.InjOn (torusPointMk τ) U) :
    (torusLocalChart τ U hU hinj).target = torusPointMk τ '' U := rfl

end Nagata.W21

end

section

/-! Genuine topological local charts for the explicit fixed exponential disk,
using canonical units and quotient topologies. -/
namespace Nagata.Workers.W05

/-- The fixed coordinate disk is open in the complex plane. -/
theorem isOpen_chartDisk (R : ℝ) : IsOpen {x : ℂ | ‖x‖ < R} :=
  isOpen_lt continuous_norm continuous_const

/-- Every disk under consideration lies inside the canonical exponential branch. -/
theorem chartDisk_subset_exp_source {R : ℝ} (hRpi : R < Real.pi / 2) :
    {x : ℂ | ‖x‖ < R} ⊆ Complex.expOpenPartialHomeomorph.source := by
  intro x hx
  have habs := (Complex.abs_im_le_norm x).trans_lt hx
  change -Real.pi < x.im ∧ x.im < Real.pi
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  constructor <;> linarith [Real.pi_pos]

/-- The explicit covering-space chart is continuous for the canonical units topology. -/
theorem continuous_chartPoint (τ x0 : ℝ) : Continuous (chartPoint τ x0) := by
  have hc : Continuous (fun x => (chartPoint τ x0 x : ℂ)) := by
    exact continuous_const.mul Complex.continuous_exp
  apply Units.continuous_iff.mpr
  refine ⟨hc, ?_⟩
  change Continuous (fun x => (chartPoint τ x0 x : ℂ))⁻¹
  exact hc.inv₀ (fun x => Units.ne_zero _)

/-- The image of every open subset of the disk is open among actual nonzero complex points. -/
theorem isOpen_chartPoint_image {R : ℝ} (hRpi : R < Real.pi / 2)
    (τ x0 : ℝ) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ {x : ℂ | ‖x‖ < R}) :
    IsOpen (chartPoint τ x0 '' U) := by
  have hexp : IsOpen (Complex.exp '' U) :=
    Complex.expOpenPartialHomeomorph.isOpen_image_of_subset_source hU
      (hUD.trans (chartDisk_subset_exp_source hRpi))
  have hm : IsOpen ((fun z : ℂ => Complex.exp ((x0 * Real.log τ : ℝ) : ℂ) * z) ''
      (Complex.exp '' U)) :=
    (Homeomorph.mulLeft₀ _ (Complex.exp_ne_zero _)).isOpenMap _ hexp
  have hc : IsOpen ((fun x => (chartPoint τ x0 x : ℂ)) '' U) := by
    simpa only [Set.image_image, chartPoint, Units.val_mk0] using hm
  have heq : chartPoint τ x0 '' U =
      (fun z : ℂˣ => (z : ℂ)) ⁻¹' ((fun x => (chartPoint τ x0 x : ℂ)) '' U) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, Units.ext he⟩
  rw [heq]
  exact hc.preimage Units.continuous_val

/-- The explicit torus chart is continuous for the canonical quotient topology. -/
theorem continuous_torusChart (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) :
    Continuous (torusChart τ hτ x0) :=
  (Nagata.W21.continuous_torusPointMk _).comp (continuous_chartPoint τ x0)

/-- The actual local torus image is open; this is stronger than set injectivity. -/
theorem isOpen_torusChart_image {R : ℝ} (hRpi : R < Real.pi / 2)
    (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) {U : Set ℂ}
    (hU : IsOpen U) (hUD : U ⊆ {x : ℂ | ‖x‖ < R}) :
    IsOpen (torusChart τ hτ x0 '' U) := by
  have hh := Nagata.W21.isOpenMap_torusPointMk (positivePeriod τ hτ)
    (chartPoint τ x0 '' U) (isOpen_chartPoint_image hRpi τ x0 hU hUD)
  change IsOpen ((fun x => Nagata.W21.torusPointMk (positivePeriod τ hτ)
    (chartPoint τ x0 x)) '' U)
  simpa only [Set.image_image] using hh

/-- The disk-restricted quotient chart is an open map. -/
theorem isOpenMap_torusChart_restrict {R : ℝ} (hRpi : R < Real.pi / 2)
    (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) :
    IsOpenMap (({x : ℂ | ‖x‖ < R} : Set ℂ).domRestrict (torusChart τ hτ x0)) := by
  intro V hV
  have hU := (isOpen_chartDisk R).isOpenMap_subtype_val V hV
  have hs : Subtype.val '' V ⊆ {x : ℂ | ‖x‖ < R} := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  have hopen := isOpen_torusChart_image hRpi τ hτ x0 hU hs
  change IsOpen ((fun x : {x : ℂ | ‖x‖ < R} => torusChart τ hτ x0 x) '' V)
  simpa only [Set.image_image] using hopen

/-- The fixed exponential disk is a genuine local homeomorphism into the torus.
Its inverse is continuous on the actual open quotient image. -/
noncomputable def commonTorusOpenPartialHomeomorph {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (hRpi : R < Real.pi / 2)
    (hlog : 2 * R < |Real.log τ|) (x0 : ℝ) :
    OpenPartialHomeomorph ℂ (Nagata.W21.TorusPoint (positivePeriod τ hτ)) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Set.InjOn.toPartialEquiv (torusChart τ hτ x0) {x : ℂ | ‖x‖ < R}
      (torusChart_injective_on_disk hτ hR hRpi hlog x0))
    (continuous_torusChart τ hτ x0).continuousOn
    (isOpenMap_torusChart_restrict hRpi τ hτ x0)
    (isOpen_chartDisk R)

@[simp] theorem commonTorusOpenPartialHomeomorph_source {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (hRpi : R < Real.pi / 2)
    (hlog : 2 * R < |Real.log τ|) (x0 : ℝ) :
    (commonTorusOpenPartialHomeomorph hτ hR hRpi hlog x0).source =
      {x : ℂ | ‖x‖ < R} := rfl

@[simp] theorem commonTorusOpenPartialHomeomorph_target {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (hRpi : R < Real.pi / 2)
    (hlog : 2 * R < |Real.log τ|) (x0 : ℝ) :
    (commonTorusOpenPartialHomeomorph hτ hR hRpi hlog x0).target =
      torusChart τ hτ x0 '' {x : ℂ | ‖x‖ < R} := rfl

end Nagata.Workers.W05

end

section

/-! Genuine full-fibre local charts for the multiplier quotient. -/
namespace Nagata.W21

variable {R : Type*} [CommMonoid R]

/-- A base slice for a free period action is a slice for the whole fibre,
including the zero vector. -/
theorem multiplierQuotientMk_injOn_fibre (τ γ : Rˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (U : Set Rˣ)
    (hinj : Set.InjOn (torusPointMk τ) U) :
    Set.InjOn (multiplierQuotientMk τ γ n) (U ×ˢ (Set.univ : Set R)) := by
  intro p hp q hq he
  obtain ⟨k, hk⟩ := (multiplierQuotientMk_eq_iff τ γ n p q).mp he
  have hb : p.1 = q.1 := hinj hp.1 hq.1
    ((torusPointMk_eq_iff τ p.1 q.1).mpr
      ⟨k, by rw [← multiplierIterate_base τ γ n k p, hk]⟩)
  have hk1 : τ ^ k = 1 := by
    apply mul_right_cancel (b := p.1)
    rw [one_mul, ← multiplierIterate_base τ γ n k p, hk, hb]
  have hk0 := hfree k hk1
  simpa only [hk0, multiplierIterate_zero] using hk

section Topological
variable [TopologicalSpace R] [TopologicalSpace Rˣ]
  [IsTopologicalGroup Rˣ] [ContinuousSMul Rˣ R]

/-- An actual quotient local homeomorphism whose image covers every fibre above
the base slice, rather than a bounded portion of each fibre. -/
noncomputable def multiplierFibreChart (τ γ : Rˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (U : Set Rˣ) (hU : IsOpen U)
    (hinj : Set.InjOn (torusPointMk τ) U) :
    OpenPartialHomeomorph (MultiplicativeLineCover R) (MultiplierQuotient τ γ n) :=
  multiplierLocalChart τ γ n (U ×ˢ Set.univ) (hU.prod isOpen_univ)
    (multiplierQuotientMk_injOn_fibre τ γ n hfree U hinj)

@[simp] theorem multiplierFibreChart_source (τ γ : Rˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (U : Set Rˣ) (hU : IsOpen U)
    (hinj : Set.InjOn (torusPointMk τ) U) :
    (multiplierFibreChart τ γ n hfree U hU hinj).source = U ×ˢ Set.univ := rfl

end Topological

end Nagata.W21

end

section

/-! Compactness of the actual multiplicative torus for every real 0<tau<1.
The proof gives explicit orbit representatives in the genuine compact annulus. -/
namespace Nagata.Workers.W05

/-- An integer power of a contraction moves every positive real into [tau,1]. -/
theorem exists_int_scale_interval {τ a : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (ha : 0 < a) :
    ∃ k : ℤ, τ ≤ τ ^ k * a ∧ τ ^ k * a ≤ 1 := by
  have hL : Real.log τ < 0 := Real.log_neg hτ hτ1
  let N : ℤ := ⌊Real.log a / Real.log τ⌋
  have hlo : (N : ℝ) ≤ Real.log a / Real.log τ := Int.floor_le _
  have hhi : Real.log a / Real.log τ < (N : ℝ) + 1 := Int.lt_floor_add_one _
  have hcancel : (Real.log a / Real.log τ) * Real.log τ = Real.log a :=
    div_mul_cancel₀ _ (ne_of_lt hL)
  have hupper := mul_le_mul_of_nonpos_right hlo (le_of_lt hL)
  have hlower := mul_lt_mul_of_neg_right hhi hL
  rw [hcancel] at hupper hlower
  have hscaled : 0 < τ ^ (-N) * a := mul_pos (zpow_pos hτ _) ha
  have hlog : Real.log (τ ^ (-N) * a) = -(N : ℝ) * Real.log τ + Real.log a := by
    rw [Real.log_mul (ne_of_gt (zpow_pos hτ _)) (ne_of_gt ha), Real.log_zpow]
    simp
  refine ⟨-N, ?_, ?_⟩
  · apply (Real.log_le_log_iff hτ hscaled).mp
    rw [hlog]
    linarith
  · apply (Real.log_le_log_iff hscaled zero_lt_one).mp
    rw [hlog, Real.log_one]
    linarith

/-- Every actual complex period orbit has a representative in the closed annulus. -/
theorem exists_zpow_in_annulus {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ k : ℤ, τ ≤ ‖(τ : ℂ) ^ k * z‖ ∧ ‖(τ : ℂ) ^ k * z‖ ≤ 1 := by
  obtain ⟨k, hklo, hkhi⟩ := exists_int_scale_interval hτ hτ1 (norm_pos_iff.mpr hz)
  refine ⟨k, ?_⟩
  simpa only [norm_mul, Complex.norm_zpow, Complex.norm_of_nonneg (le_of_lt hτ)]
    using And.intro hklo hkhi

/-- The genuine closed annulus in the complex plane. -/
def closedAnnulus (τ : ℝ) : Set ℂ := {z | τ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem isCompact_closedAnnulus (τ : ℝ) : IsCompact (closedAnnulus τ) := by
  have hc : IsClosed (closedAnnulus τ) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hc
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2

end Nagata.Workers.W05

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TorusConfigurations
attribute [-simp] _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Distinct embedded torus configurations and affine avoidance; Nonintegral differences of normalized marked parameters
-/

section

/-!
# The simultaneous nine-plus-q marked torus configuration
-/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05
open Nagata.W21
open Filter
open scoped Topology

/-- The fixed lifts followed by the q moving lifts in the common exponential chart. -/
def coverTuple (τ x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) :
    Fin (9 + q) → ℂˣ :=
  fun t => Sum.elim (fun i => rayPoint τ (xi i)) (fun j => chartPoint τ x0 (ξ j))
    ((finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm t)

/-- The corresponding actual torus tuple. -/
def torusTuple (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) : Fin (9 + q) → TorusPoint (positivePeriod τ hτ) :=
  fun t => torusPointMk (positivePeriod τ hτ) (coverTuple τ x0 xi ξ t)

@[simp] theorem coverTuple_left (τ x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin 9) :
    coverTuple τ x0 xi ξ (finSumFinEquiv (Sum.inl i)) = rayPoint τ (xi i) := by
  simp [coverTuple]

@[simp] theorem coverTuple_right (τ x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin q) :
    coverTuple τ x0 xi ξ (finSumFinEquiv (Sum.inr i)) = chartPoint τ x0 (ξ i) := by
  simp [coverTuple]

@[simp] theorem torusTuple_left (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin 9) :
    torusTuple τ hτ x0 xi ξ (finSumFinEquiv (Sum.inl i)) =
      torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i)) := by
  unfold torusTuple
  rw [coverTuple_left]

@[simp] theorem torusTuple_right (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin q) :
    torusTuple τ hτ x0 xi ξ (finSumFinEquiv (Sum.inr i)) = torusChart τ hτ x0 (ξ i) := by
  unfold torusTuple torusChart
  rw [coverTuple_right]

end Nagata.W06.TorusConfiguration

end
end

section

/-!
# Actual ordered projective configurations from the marked torus tuple
-/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.W21 Nagata.ProjectiveGeometry
open Filter Metric
open scoped Topology

/-- Composition with a supplied genuine injective projective map. -/
def embeddedConfiguration {τ : ℝ} (hτ : 0 < τ) (x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ))
    (embed : TorusPoint (positivePeriod τ hτ) → PlanePoint)
    (hembed : Function.Injective embed) : OrderedDistinctPoints (9 + q) :=
  ⟨embed ∘ torusTuple τ hτ x0 xi ξ, hembed.comp hinj⟩

@[simp] theorem embeddedConfiguration_apply {τ : ℝ} (hτ : 0 < τ)
    (x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ))
    (embed : TorusPoint (positivePeriod τ hτ) → PlanePoint)
    (hembed : Function.Injective embed) (t : Fin (9 + q)) :
    (embeddedConfiguration hτ x0 xi ξ hinj embed hembed).val t =
      embed (torusTuple τ hτ x0 xi ξ t) := rfl

/-- Reindexing preserves the actual points and changes only the tuple's index type. -/
def reindexConfiguration {r s : ℕ} (hrs : r = s) (p : OrderedDistinctPoints s) :
    OrderedDistinctPoints r :=
  ⟨fun i => p.val (Fin.cast hrs i), p.property.comp (Fin.cast_injective hrs)⟩

@[simp] theorem reindexConfiguration_apply {r s : ℕ} (hrs : r = s)
    (p : OrderedDistinctPoints s) (i : Fin r) :
    (reindexConfiguration hrs p).val i = p.val (Fin.cast hrs i) := rfl

end Nagata.W06.TorusConfiguration

end
end

section

/-!
# Arbitrarily many additional smooth points on component zero

This closes the finite-configuration extension needed to apply the triangle
construction for every r≥10, not just r=10. The extra points have U=−(k+2+t).
-/
noncomputable section
namespace Nagata.W06.LineArrangement

/-- A countably infinite explicit sequence of extra points on component zero. -/
def extraPoint (K : Type*) [Field K] (k t : ℕ) : K × K :=
  (-((k + 2 + t : ℕ) : K), 0)

variable {K : Type*} [Field K] [CharZero K]

/-- A direct index type for the ordered original and additional points. -/
def mixedPoint (K : Type*) [Field K] (k n : ℕ) : (Fin k × Fin k) ⊕ Fin n → K × K :=
  Sum.elim (fun p => markedPoint K k p.1 p.2) (fun t => extraPoint K k t.val)

end Nagata.W06.LineArrangement

end
end

section

/-!
# The actual ordered projective configurations underlying the line marks
-/
noncomputable section
namespace Nagata.W06.LineArrangement
open Nagata.ProjectiveGeometry

/-- Explicit enumeration of the k² original marks followed by n extra marks. -/
def configurationIndexEquiv (k n : ℕ) :
    ((Fin k × Fin k) ⊕ Fin n) ≃ Fin (k * k + n) :=
  ((finProdFinEquiv : Fin k × Fin k ≃ Fin (k * k)).sumCongr (Equiv.refl (Fin n))).trans
    (finSumFinEquiv : Fin (k * k) ⊕ Fin n ≃ Fin (k * k + n))

def orderedAffinePoint (k n : ℕ) (t : Fin (k * k + n)) : ℂ × ℂ :=
  mixedPoint ℂ k n ((configurationIndexEquiv k n).symm t)

end Nagata.W06.LineArrangement

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Parameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Real and integral parameter choices and scaling
-/

section

namespace Nagata.Workers.W05

@[simp] theorem chartPoint_identity (τ : ℝ) : chartPoint τ 0 0 = 1 := by
  apply Units.ext
  simp [chartPoint]

end Nagata.Workers.W05

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_QuotientSections
attribute [-simp] _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Sections on the torus quotient and holomorphic chart equivalences; Holomorphic division producing quotient sections; Finite lists of quotient sections and their fibre values
-/

section

/-! The open-domain equivalence between holomorphic and analytic section functions. -/
namespace Nagata.W08

/-- Every concrete multiplier section is complex analytic at every genuine point. -/
theorem automorphicSection_analyticAt {τ γ : ℂ} {n : ℤ}
    (f : automorphicSections τ n γ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ f.val z := by
  have hd : DifferentiableOn ℂ f.val {w : ℂ | w ≠ 0} :=
    fun w hw ↦ (f.property.2.1 w hw).differentiableWithinAt
  exact hd.analyticAt (isOpen_ne.mem_nhds hz)

/-- Analyticity on a neighborhood of each point of the punctured plane. -/
theorem automorphicSection_analyticOnNhd {τ γ : ℂ} {n : ℤ}
    (f : automorphicSections τ n γ) :
    AnalyticOnNhd ℂ f.val {z : ℂ | z ≠ 0} :=
  fun _ hz ↦ automorphicSection_analyticAt f hz

end Nagata.W08

end

section

noncomputable section
namespace Nagata.W08

open Nagata.W21

variable {R : Type*} [CommGroupWithZero R]

/-- Scalar functions with the literal one-step multiplier law on the genuine cover. -/
def EquivariantFunctions (τ γ : Rˣ) (n : ℤ) :=
  {f : Rˣ → R // ∀ z, f (τ * z) = (↑(γ * z ^ (-n)) : R) * f z}

/-- Actual right-inverse sections of the projection of the actual orbit quotient. -/
def QuotientSections (τ γ : Rˣ) (n : ℤ) :=
  {s : TorusPoint τ → MultiplierQuotient τ γ n //
    ∀ q, multiplierQuotientProjection τ γ n (s q) = q}

/-- Equivariance under one generator propagates to every integer deck transformation. -/
theorem multiplierIterate_graph (τ γ : Rˣ) (n : ℤ)
    (f : EquivariantFunctions τ γ n) (k : ℤ) (z : Rˣ) :
    multiplierIterate τ γ n k (z, f.val z) = (τ ^ k * z, f.val (τ ^ k * z)) := by
  have hseq : (fun k : ℤ ↦ multiplierIterate τ γ n k (z, f.val z)) =
      (fun k : ℤ ↦ (τ ^ k * z, f.val (τ ^ k * z))) := by
    apply biInfinite_unique (fun _ p ↦ multiplierStep τ γ n p)
    · intro _ p q hpq
      exact (multiplierStep τ γ n).injective hpq
    · intro k
      rw [show k + 1 = 1 + k by omega, multiplierIterate_add]
      simp only [multiplierIterate, zpow_one]
    · intro k
      have hbase : τ ^ (k + 1) * z = τ * (τ ^ k * z) := by
        rw [zpow_add_one]
        ac_rfl
      change (τ ^ (k + 1) * z, f.val (τ ^ (k + 1) * z)) =
        (τ * (τ ^ k * z), (↑(γ * (τ ^ k * z) ^ (-n)) : R) * f.val (τ ^ k * z))
      rw [hbase, f.property]
    · simp
  exact congrFun hseq k

/-- An equivariant scalar function descends to an actual quotient section. -/
def quotientSectionOfEquivariant (τ γ : Rˣ) (n : ℤ)
    (f : EquivariantFunctions τ γ n) : QuotientSections τ γ n :=
  ⟨Quotient.lift (fun z : Rˣ ↦ (Quotient.mk _ (z, f.val z) : MultiplierQuotient τ γ n))
    (by
      intro z w hzw
      obtain ⟨k, hk⟩ := hzw
      apply Quotient.sound
      refine ⟨k, ?_⟩
      rw [multiplierIterate_graph, hk]), by
    intro q
    refine Quotient.inductionOn q ?_
    intro z
    rfl⟩

@[simp] theorem quotientSectionOfEquivariant_apply (τ γ : Rˣ) (n : ℤ)
    (f : EquivariantFunctions τ γ n) (z : Rˣ) :
    (quotientSectionOfEquivariant τ γ n f).val (torusPointMk τ z) =
      (Quotient.mk _ (z, f.val z) : MultiplierQuotient τ γ n) := rfl

/-- Every quotient fibre point has a scalar representative over each chosen lift of its base. -/
theorem quotient_fibre_representative (τ γ : Rˣ) (n : ℤ)
    (q : MultiplierQuotient τ γ n) (z : Rˣ)
    (hq : multiplierQuotientProjection τ γ n q = torusPointMk τ z) :
    ∃ t : R, (Quotient.mk _ (z, t) : MultiplierQuotient τ γ n) = q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    obtain ⟨k, hk⟩ := (torusPointMk_eq_iff τ p.1 z).mp hq
    refine ⟨(multiplierIterate τ γ n k p).2, ?_⟩
    have hp : (z, (multiplierIterate τ γ n k p).2) = multiplierIterate τ γ n k p := by
      apply Prod.ext
      · exact (multiplierIterate_base τ γ n k p).trans hk |>.symm
      · rfl
    rw [hp]
    exact (Quotient.sound (s := multiplierOrbitSetoid τ γ n) ⟨k, rfl⟩).symm

/-- Freeness ensures that the scalar coordinate over a fixed lift is unique. -/
theorem quotient_fibre_coordinate_injective (τ γ : Rˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (z : Rˣ) :
    Function.Injective (fun t : R ↦ (Quotient.mk _ (z, t) : MultiplierQuotient τ γ n)) := by
  intro t u htu
  obtain ⟨k, hk⟩ := Quotient.exact htu
  have hbase := congrArg Prod.fst hk
  rw [multiplierIterate_base] at hbase
  have hpow : τ ^ k = 1 := mul_right_cancel (hbase.trans (one_mul z).symm)
  have hkzero := hfree k hpow
  subst k
  simpa only [multiplierIterate_zero, Prod.mk.injEq, true_and] using hk

end Nagata.W08

end
end

section

/-! Actual quotient fibres and fixed-lift scalar coordinates for finite displacement lists.
No abstract bundle or normal-identification axiom is introduced. -/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.W21

/-- An actual fibre of the multiplier-orbit quotient projection. -/
abbrev QuotientFibre (τ γ : ℂˣ) (n : ℤ) (p : TorusPoint τ) :=
  {w : MultiplierQuotient τ γ n // multiplierQuotientProjection τ γ n w = p}

/-- The vector with scalar c over the chosen nonzero lift z. -/
def fibreRepresentative (τ γ : ℂˣ) (n : ℤ) (z : ℂˣ) (c : ℂ) :
    QuotientFibre τ γ n (torusPointMk τ z) :=
  ⟨Quotient.mk _ (z, c), rfl⟩

theorem fibreRepresentative_injective (τ γ : ℂˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (z : ℂˣ) :
    Function.Injective (fibreRepresentative τ γ n z) := by
  intro a b h
  exact Nagata.W08.quotient_fibre_coordinate_injective τ γ n hfree z (congrArg Subtype.val h)

theorem fibreRepresentative_surjective (τ γ : ℂˣ) (n : ℤ) (z : ℂˣ) :
    Function.Surjective (fibreRepresentative τ γ n z) := by
  intro w
  obtain ⟨c, hc⟩ := Nagata.W08.quotient_fibre_representative τ γ n w.val z w.property
  exact ⟨c, Subtype.ext hc⟩

/-- A proved coordinate bijection for the actual quotient fibre over a fixed lift. -/
def fibreCoordinateEquiv (τ γ : ℂˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (z : ℂˣ) :
    ℂ ≃ QuotientFibre τ γ n (torusPointMk τ z) :=
  Equiv.ofBijective (fibreRepresentative τ γ n z)
    ⟨fibreRepresentative_injective τ γ n hfree z, fibreRepresentative_surjective τ γ n z⟩

@[simp] theorem fibreCoordinateEquiv_apply (τ γ : ℂˣ) (n : ℤ)
    (hfree : ∀ k : ℤ, τ ^ k = 1 → k = 0) (z : ℂˣ) (c : ℂ) :
    fibreCoordinateEquiv τ γ n hfree z c = fibreRepresentative τ γ n z c := rfl

end Nagata.W06.TorusConfiguration

end
end

section

/-!
Descent of genuine holomorphic multiplier functions to actual sections of the
actual quotient projection. Compatibility with a holomorphic local-trivialization
atlas is separate from the checked set-level descent and inverse below.
-/
noncomputable section
namespace Nagata.W08

open Nagata.W21

/-- Restriction of the actual holomorphic section to its genuine unit-valued cover. -/
def automorphicToEquivariant (τ γ : ℂˣ) (n : ℤ)
    (f : automorphicSections (τ : ℂ) n (γ : ℂ)) : EquivariantFunctions τ γ n :=
  ⟨fun z ↦ f.val (z : ℂ), fun z ↦ by
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using
      f.property.2.2 (z : ℂ) (Units.ne_zero z)⟩

/-- An actual holomorphic multiplier function yields an actual right-inverse section. -/
def quotientSectionOfAutomorphic (τ γ : ℂˣ) (n : ℤ)
    (f : automorphicSections (τ : ℂ) n (γ : ℂ)) : QuotientSections τ γ n :=
  quotientSectionOfEquivariant τ γ n (automorphicToEquivariant τ γ n f)

/-- The quotient representative uses exactly the function's covering-frame scalar. -/
@[simp] theorem quotientSectionOfAutomorphic_apply (τ γ : ℂˣ) (n : ℤ)
    (f : automorphicSections (τ : ℂ) n (γ : ℂ)) (z : ℂˣ) :
    (quotientSectionOfAutomorphic τ γ n f).val (torusPointMk τ z) =
      (Quotient.mk _ (z, f.val (z : ℂ)) : MultiplierQuotient τ γ n) := rfl

end Nagata.W08

end
end

section

namespace Nagata.CoefficientSpaces

/-- Quotient construction directly from genuine holomorphic multiplier sections:
analyticity is derived, with no additional analyticity hypotheses. -/
theorem exists_holomorphic_quotient {τ γ δ : ℂ} {n s : ℤ}
    (hτ : τ ≠ 0) (hδ : δ ≠ 0)
    (f : Nagata.W08.automorphicSections τ n γ)
    (P : Nagata.W08.automorphicSections τ s δ) (k : ℕ)
    (hzero : ∀ z ≠ 0, P.val z = 0 → deriv P.val z ≠ 0 ∧
      (k : ℕ∞) ≤ analyticOrderAt f.val z) :
    ∃ G : Nagata.W08.automorphicSections τ (n - (k : ℤ) * s) (γ / δ ^ k),
      ∀ z ≠ 0, f.val z = P.val z ^ k * G.val z :=
  exists_automorphic_quotient hτ hδ f P
    (Nagata.W08.automorphicSection_analyticOnNhd f)
    (Nagata.W08.automorphicSection_analyticOnNhd P) k hzero

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaProducts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic theta products, zeros, and marked products
-/

section

namespace Nagata.W21

open Filter Topology
open scoped BigOperators

noncomputable def thetaPositive (τ z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - τ ^ n * z)

/-- The negative-index product is written with index `n+1`, starting at zero. -/
noncomputable def thetaProduct (τ z : ℂ) : ℂ :=
  thetaPositive τ z * thetaPositive τ (τ * z⁻¹)

/-- Convergence of the positive half, valid at its zeros as well. -/
theorem thetaPositive_multipliable {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    Multipliable (fun n : ℕ ↦ 1 - τ ^ n * z) := by
  simpa only [mul_neg, sub_eq_add_neg] using
    Complex.multipliable_one_add_of_summable
      ((summable_geometric_of_norm_lt_one hτ).mul_right (-z))

/-- Removing the first factor from a convergent product, without dividing by it. -/
theorem thetaPositive_shift {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    thetaPositive τ z = (1 - z) * thetaPositive τ (τ * z) := by
  have hm : Multipliable (fun n : ℕ ↦ 1 - τ ^ (n + 1) * z) := by
    simpa only [pow_succ, mul_assoc] using thetaPositive_multipliable hτ (τ * z)
  simpa only [thetaPositive, pow_zero, one_mul, pow_succ, mul_assoc] using
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - τ ^ n * z) hm

/-- Theta automorphy on `ℂ*`, proved from convergent products. -/
theorem thetaProduct_automorphy {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (hz : z ≠ 0) :
    thetaProduct τ (τ * z) = -z⁻¹ * thetaProduct τ z := by
  have hc : τ * (τ * z)⁻¹ = z⁻¹ := by
    rw [mul_inv_rev]
    calc
      τ * (z⁻¹ * τ⁻¹) = (τ * τ⁻¹) * z⁻¹ := by ac_rfl
      _ = z⁻¹ := by rw [mul_inv_cancel₀ hτ0, one_mul]
  have hb : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by
    symm
    rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, inv_mul_cancel₀ hz, add_comm]
    exact (sub_eq_add_neg 1 z⁻¹).symm
  unfold thetaProduct
  rw [hc, thetaPositive_shift hτ z⁻¹, hb]
  calc
    thetaPositive τ (τ * z) * ((-z⁻¹ * (1 - z)) * thetaPositive τ (τ * z⁻¹)) =
        -z⁻¹ * (((1 - z) * thetaPositive τ (τ * z)) *
          thetaPositive τ (τ * z⁻¹)) := by ac_rfl
    _ = -z⁻¹ * (thetaPositive τ z * thetaPositive τ (τ * z⁻¹)) := by
      rw [← thetaPositive_shift hτ z]

/-- A theta factor with zero represented by `a` has multiplier `-a`.
This is the covering-space equation used for `D(1,-a)` in the manuscript. -/
theorem thetaProduct_scaled_automorphy {τ a z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    thetaProduct τ ((τ * z) / a) = (-a) * z⁻¹ * thetaProduct τ (z / a) := by
  simpa only [div_eq_mul_inv, mul_assoc, mul_inv_rev, inv_inv, neg_mul] using
    thetaProduct_automorphy hτ hτ0 (div_ne_zero hz ha)

/-- Away from zeros of its factors the positive product is nonzero. -/
theorem thetaPositive_ne_zero {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ)
    (hz : ∀ n : ℕ, 1 - τ ^ n * z ≠ 0) : thetaPositive τ z ≠ 0 := by
  have hn : Summable (fun n : ℕ ↦ ‖-(τ ^ n * z)‖) := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg τ) hτ).mul_right ‖z‖
  have hf : ∀ n : ℕ, 1 + -(τ ^ n * z) ≠ 0 := by
    simpa only [sub_eq_add_neg] using hz
  simpa only [thetaPositive, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable hf hn

/-- No extra zeros are introduced by passage to the infinite positive product. -/
theorem thetaPositive_eq_zero_iff {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    thetaPositive τ z = 0 ↔ ∃ n : ℕ, τ ^ n * z = 1 := by
  classical
  constructor
  · intro hp
    by_contra hf
    have hn : ∀ n : ℕ, 1 - τ ^ n * z ≠ 0 := by
      intro n hn
      apply hf
      exact ⟨n, (sub_eq_zero.mp hn).symm⟩
    exact thetaPositive_ne_zero hτ z hn hp
  · rintro ⟨n, hn⟩
    exact tprod_of_exists_eq_zero (f := fun n : ℕ ↦ 1 - τ ^ n * z)
      ⟨n, by change 1 - τ ^ n * z = 0; rw [hn, sub_self]⟩

/-- Exact factor-zero description of the full product, before identifying the
index set with the integer powers of a nonzero parameter. -/
theorem thetaProduct_eq_zero_iff_factors {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    thetaProduct τ z = 0 ↔
      (∃ n : ℕ, τ ^ n * z = 1) ∨ (∃ n : ℕ, τ ^ n * (τ * z⁻¹) = 1) := by
  rw [thetaProduct, mul_eq_zero, thetaPositive_eq_zero_iff hτ z,
    thetaPositive_eq_zero_iff hτ (τ * z⁻¹)]

end Nagata.W21

end

section

/-! Local uniform convergence and holomorphy of the genuine theta product. -/
namespace Nagata.W21

open Filter Topology
open scoped BigOperators

/-- Compact uniform convergence after any continuous bounded substitution. -/
theorem thetaPositive_hasProdUniformlyOn_comp {α : Type*} [TopologicalSpace α]
    {τ : ℂ} (hτ : ‖τ‖ < 1) {K : Set α} (hK : IsCompact K)
    (g : α → ℂ) (hg : ContinuousOn g K) (R : ℝ)
    (hR : ∀ x ∈ K, ‖g x‖ ≤ R) :
    HasProdUniformlyOn (fun (n : ℕ) x ↦ 1 - τ ^ n * g x)
      (fun x ↦ thetaPositive τ (g x)) K := by
  have hu : Summable (fun n : ℕ ↦ ‖τ‖ ^ n * R) :=
    (summable_geometric_of_lt_one (norm_nonneg τ) hτ).mul_right R
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖-(τ ^ n * g x)‖ ≤ ‖τ‖ ^ n * R := by
    exact Eventually.of_forall fun n x hx ↦ by
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hR x hx) (pow_nonneg (norm_nonneg τ) n)
  have hc : ∀ n : ℕ, ContinuousOn (fun x ↦ -(τ ^ n * g x)) K :=
    fun n ↦ (continuousOn_const.mul hg).neg
  simpa only [sub_eq_add_neg, thetaPositive] using
    Summable.hasProdUniformlyOn_nat_one_add hK hu hb hc

/-- The positive product converges locally uniformly on the whole complex plane. -/
theorem thetaPositive_hasProdLocallyUniformlyOn {τ : ℂ} (hτ : ‖τ‖ < 1) :
    HasProdLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ 1 - τ ^ n * z)
      (thetaPositive τ) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact thetaPositive_hasProdUniformlyOn_comp hτ hK (fun z ↦ z)
    continuousOn_id R hR

/-- The positive product is entire, by local uniform convergence of polynomials. -/
theorem thetaPositive_differentiable {τ : ℂ} (hτ : ‖τ‖ < 1) :
    Differentiable ℂ (thetaPositive τ) := by
  have hlim := (thetaPositive_hasProdLocallyUniformlyOn hτ).tendstoLocallyUniformlyOn_finsetRange
  have hd : ∀ N : ℕ, DifferentiableOn ℂ
      (fun z ↦ ∏ n ∈ Finset.range N, (1 - τ ^ n * z)) Set.univ := by
    intro N
    exact DifferentiableOn.fun_finsetProd fun n _ ↦
      (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (τ ^ n)).mul differentiableOn_id)
  exact differentiableOn_univ.mp
    (hlim.differentiableOn (Eventually.of_forall hd) isOpen_univ)

/-- The source theta product is holomorphic on the punctured complex plane. -/
theorem thetaProduct_differentiableAt {τ z : ℂ} (hτ : ‖τ‖ < 1) (hz : z ≠ 0) :
    DifferentiableAt ℂ (thetaProduct τ) z := by
  have hp := thetaPositive_differentiable hτ
  exact (hp z).mul ((hp (τ * z⁻¹)).fun_comp' z
    ((differentiableAt_const τ).mul (differentiableAt_inv hz)))

theorem thetaPositive_parameter_ne_zero {τ : ℂ} (hτ : ‖τ‖ < 1) :
    thetaPositive τ τ ≠ 0 := by
  apply thetaPositive_ne_zero hτ τ
  intro n hn
  have he : τ ^ (n + 1) = 1 := by
    simpa only [pow_succ] using (sub_eq_zero.mp hn).symm
  have hlt : ‖τ ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg τ) hτ (Nat.succ_ne_zero n)
  rw [he, norm_one] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

/-- The theta product vanishes at the representative `1`. -/
theorem thetaProduct_one {τ : ℂ} (hτ : ‖τ‖ < 1) : thetaProduct τ 1 = 0 := by
  rw [thetaProduct, thetaPositive_shift hτ 1]
  simp

/-- The derivative at `1` comes from its single zero factor. -/
theorem thetaProduct_hasDerivAt_one {τ : ℂ} (hτ : ‖τ‖ < 1) :
    HasDerivAt (thetaProduct τ) (-(thetaPositive τ τ) ^ 2) 1 := by
  have hp := thetaPositive_differentiable hτ
  have hg : DifferentiableAt ℂ
      (fun z : ℂ ↦ thetaPositive τ (τ * z) * thetaPositive τ (τ * z⁻¹)) 1 :=
    ((hp (τ * 1)).fun_comp' 1 ((differentiableAt_const τ).mul differentiableAt_id)).mul
      ((hp (τ * (1 : ℂ)⁻¹)).fun_comp' 1
        ((differentiableAt_const τ).mul (differentiableAt_inv one_ne_zero)))
  have heq : thetaProduct τ = fun z : ℂ ↦
      (1 - z) * (thetaPositive τ (τ * z) * thetaPositive τ (τ * z⁻¹)) := by
    funext z
    rw [thetaProduct, thetaPositive_shift hτ z]
    exact mul_assoc _ _ _
  rw [heq]
  convert ((hasDerivAt_id' (x := (1 : ℂ))).const_sub 1).mul hg.hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  simp [pow_two]

/-- Nonzero derivative certifies that the theta zero at `1` is simple. -/
theorem thetaProduct_deriv_one_ne_zero {τ : ℂ} (hτ : ‖τ‖ < 1) :
    deriv (thetaProduct τ) 1 ≠ 0 := by
  rw [(thetaProduct_hasDerivAt_one hτ).deriv]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (thetaPositive_parameter_ne_zero hτ))

end Nagata.W21

end

section

namespace Nagata.W21

/-- Separate the inverse natural powers from the strictly positive powers. -/
theorem thetaProduct_eq_zero_iff_nat_powers {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (hz : z ≠ 0) :
    thetaProduct τ z = 0 ↔
      (∃ n : ℕ, z = (τ ^ n)⁻¹) ∨ (∃ n : ℕ, z = τ ^ (n + 1)) := by
  rw [thetaProduct_eq_zero_iff_factors hτ z]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inl ⟨n, ((mul_eq_one_iff_inv_eq₀ (pow_ne_zero n hτ0)).mp hn).symm⟩
    · have he : τ ^ (n + 1) * z⁻¹ = 1 := by
        simpa only [pow_succ, mul_assoc] using hn
      exact Or.inr ⟨n, ((mul_inv_eq_one₀ hz).mp he).symm⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inl ⟨n, (mul_eq_one_iff_inv_eq₀ (pow_ne_zero n hτ0)).mpr hn.symm⟩
    · right
      refine ⟨n, ?_⟩
      have he : τ ^ (n + 1) * z⁻¹ = 1 := (mul_inv_eq_one₀ hz).mpr hn.symm
      simpa only [pow_succ, mul_assoc] using he

/-- The source theta product has precisely the zeros `τ^ℤ` on `ℂ*`. -/
theorem thetaProduct_eq_zero_iff_zpow {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (hz : z ≠ 0) :
    thetaProduct τ z = 0 ↔ ∃ k : ℤ, z = τ ^ k := by
  rw [thetaProduct_eq_zero_iff_nat_powers hτ hτ0 hz]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨-(n : ℤ), by simpa only [zpow_neg, zpow_natCast] using hn⟩
    · exact ⟨((n + 1 : ℕ) : ℤ), by simpa only [zpow_natCast] using hn⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact Or.inl ⟨0, by simp⟩
      | succ n => exact Or.inr ⟨n, zpow_natCast τ (n + 1)⟩
    | negSucc n => exact Or.inl ⟨n + 1, by simp only [zpow_negSucc]⟩

/-- The zeros of the theta factor `Θ(z/a)` are exactly the lifts of `a`
in the multiplicative quotient. The quotient itself is not assumed here. -/
theorem thetaProduct_scaled_eq_zero_iff {τ a z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    thetaProduct τ (z / a) = 0 ↔ ∃ k : ℤ, z = a * τ ^ k := by
  rw [thetaProduct_eq_zero_iff_zpow hτ hτ0 (div_ne_zero hz ha)]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [mul_comm] using (div_eq_iff ha).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (div_eq_iff ha).mpr (by simpa only [mul_comm] using hk)⟩

end Nagata.W21

end

section

/-! Transport of the nonzero derivative at `1` along the theta period orbit. -/
namespace Nagata.W21

open Filter Topology

theorem thetaProduct_zpow_eq_zero {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (k : ℤ) : thetaProduct τ (τ ^ k) = 0 :=
  (thetaProduct_eq_zero_iff_zpow hτ hτ0 (zpow_ne_zero k hτ0)).mpr ⟨k, rfl⟩

/-- Differentiate the automorphy equation at a zero. -/
theorem thetaProduct_deriv_mul_at_zero {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (hz : z ≠ 0) (hzero : thetaProduct τ z = 0) :
    deriv (thetaProduct τ) (τ * z) * τ = -z⁻¹ * deriv (thetaProduct τ) z := by
  have hl := (thetaProduct_differentiableAt hτ (mul_ne_zero hτ0 hz)).hasDerivAt.comp z
    (hasDerivAt_const_mul τ (x := z))
  have hr := (hasDerivAt_inv hz).neg.mul
    (thetaProduct_differentiableAt hτ hz).hasDerivAt
  have heq : (fun w : ℂ ↦ thetaProduct τ (τ * w)) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ -w⁻¹ * thetaProduct τ w) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun w hw ↦
      thetaProduct_automorphy hτ hτ0 hw
  have he := (hl.congr_of_eventuallyEq heq.symm).unique hr
  simpa only [hzero, mul_zero, zero_add, Pi.neg_apply] using he

/-- At zeros, multiplying the argument by the nonzero period preserves a
nonzero first derivative. -/
theorem thetaProduct_deriv_mul_ne_zero_iff {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (hz : z ≠ 0) (hzero : thetaProduct τ z = 0) :
    deriv (thetaProduct τ) (τ * z) ≠ 0 ↔ deriv (thetaProduct τ) z ≠ 0 := by
  have he := thetaProduct_deriv_mul_at_zero hτ hτ0 hz hzero
  constructor
  · intro hmul hd
    have hbad : deriv (thetaProduct τ) (τ * z) * τ = 0 := by
      rw [he, hd, mul_zero]
    exact (mul_ne_zero hmul hτ0) hbad
  · intro hd hmul
    have hbad : -z⁻¹ * deriv (thetaProduct τ) z = 0 := by
      rw [← he, hmul, zero_mul]
    exact (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz)) hd) hbad

/-- The derivative is nonzero at every nonnegative power. -/
theorem thetaProduct_deriv_pow_ne_zero {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (n : ℕ) : deriv (thetaProduct τ) (τ ^ n) ≠ 0 := by
  induction n with
  | zero => simpa only [pow_zero] using thetaProduct_deriv_one_ne_zero hτ
  | succ n ih =>
    have hz : thetaProduct τ (τ ^ n) = 0 := by
      simpa only [zpow_natCast] using thetaProduct_zpow_eq_zero hτ hτ0 (n : ℤ)
    have hd := (thetaProduct_deriv_mul_ne_zero_iff hτ hτ0 (pow_ne_zero n hτ0) hz).mpr ih
    simpa only [pow_succ', Nat.succ_eq_add_one] using hd

/-- The derivative is nonzero at every inverse natural power. -/
theorem thetaProduct_deriv_inv_pow_ne_zero {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (n : ℕ) : deriv (thetaProduct τ) ((τ ^ n)⁻¹) ≠ 0 := by
  induction n with
  | zero => simpa only [pow_zero, inv_one] using thetaProduct_deriv_one_ne_zero hτ
  | succ n ih =>
    have hz : thetaProduct τ ((τ ^ (n + 1))⁻¹) = 0 := by
      simpa only [zpow_neg, zpow_natCast] using
        thetaProduct_zpow_eq_zero hτ hτ0 (-((n + 1 : ℕ) : ℤ))
    have hm : τ * (τ ^ (n + 1))⁻¹ = (τ ^ n)⁻¹ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
    have hd : deriv (thetaProduct τ) (τ * (τ ^ (n + 1))⁻¹) ≠ 0 := by
      rwa [hm]
    exact (thetaProduct_deriv_mul_ne_zero_iff hτ hτ0
      (inv_ne_zero (pow_ne_zero (n + 1) hτ0)) hz).mp hd

/-- Every theta zero on `ℂ*` has nonzero first derivative. -/
theorem thetaProduct_zero_has_nonzero_deriv {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (hz : z ≠ 0) (hzero : thetaProduct τ z = 0) :
    deriv (thetaProduct τ) z ≠ 0 := by
  obtain ⟨k, rfl⟩ := (thetaProduct_eq_zero_iff_zpow hτ hτ0 hz).mp hzero
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using thetaProduct_deriv_pow_ne_zero hτ hτ0 n
  | negSucc n =>
    simpa only [zpow_negSucc] using thetaProduct_deriv_inv_pow_ne_zero hτ hτ0 (n + 1)

end Nagata.W21

end

section

/-! The actual finite product of shifted theta factors used for the marked divisor. -/
namespace Nagata.W21
open scoped BigOperators

noncomputable def markedThetaProduct {ι : Type*} [Fintype ι] (τ : ℂ) (a : ι → ℂ)
    (z : ℂ) : ℂ := ∏ i, thetaProduct τ (z / a i)

theorem thetaProduct_scaled_differentiableAt {τ a z : ℂ} (hτ : ‖τ‖ < 1)
    (ha : a ≠ 0) (hz : z ≠ 0) : DifferentiableAt ℂ (fun w ↦ thetaProduct τ (w / a)) z :=
  (thetaProduct_differentiableAt (τ := τ) (z := z / a) hτ (div_ne_zero hz ha)).fun_comp' z
    ((differentiableAt_id (𝕜 := ℂ) (x := z)).div_const a)

theorem markedThetaProduct_differentiableAt {ι : Type*} [Fintype ι]
    {τ : ℂ} {a : ι → ℂ} {z : ℂ} (hτ : ‖τ‖ < 1) (ha : ∀ i, a i ≠ 0)
    (hz : z ≠ 0) : DifferentiableAt ℂ (markedThetaProduct τ a) z := by
  classical
  exact DifferentiableAt.fun_finsetProd fun i _ ↦
    thetaProduct_scaled_differentiableAt hτ (ha i) hz

/-- The actual rescaling preserves simplicity of every theta zero. -/
theorem thetaProduct_scaled_zero_has_nonzero_deriv {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hf : thetaProduct τ (z / a) = 0) :
    deriv (fun w ↦ thetaProduct τ (w / a)) z ≠ 0 := by
  have hd := (thetaProduct_differentiableAt hτ (div_ne_zero hz ha)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const a)
  change HasDerivAt (fun w ↦ thetaProduct τ (w / a))
    (deriv (thetaProduct τ) (z / a) * (1 / a)) z at hd
  rw [hd.deriv]
  exact mul_ne_zero (thetaProduct_zero_has_nonzero_deriv hτ hτ0 (div_ne_zero hz ha) hf)
    (div_ne_zero one_ne_zero ha)

end Nagata.W21

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaSections
attribute [-simp] _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normalized and marked theta sections of cubic divisors
-/

section

/-!
Packaging of the actual source theta product as a genuine holomorphic
multiplier section. This claims no divisor, degree, dimension, or plane embedding.
-/
noncomputable section
namespace Nagata.W08

open Nagata.W21

/-- A translate of the source theta product defines a section with multiplier `-a`. -/
def thetaProductSection {τ a : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) :
    automorphicSections τ 1 (-a) :=
  sectionOfFunction hτ0 (fun z ↦ thetaProduct τ (z / a))
    (fun z hz ↦ by
      have hd := thetaProduct_differentiableAt hτ (div_ne_zero hz ha)
      have hc : DifferentiableAt ℂ (fun z : ℂ ↦ z / a) z := by
        simp only [div_eq_mul_inv]
        exact differentiableAt_id.mul_const _
      exact hd.comp z hc)
    (fun z hz ↦ by
      simpa only [zpow_neg_one] using thetaProduct_scaled_automorphy hτ hτ0 ha hz)

/-- The packaged section has exactly the source covering-frame scalar values on `ℂ*`. -/
@[simp] theorem thetaProductSection_apply {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    (thetaProductSection hτ hτ0 ha).val z = thetaProduct τ (z / a) := by
  change normalizeAtZero (fun w ↦ thetaProduct τ (w / a)) z = thetaProduct τ (z / a)
  exact normalizeAtZero_of_ne _ hz

end Nagata.W08

end
end

section

/-! Actual finite marked theta products as genuine holomorphic multiplier sections. -/
noncomputable section
namespace Nagata.W08

open Nagata.W21
open scoped BigOperators

/-- The marked product has the exact tensor-product multiplier. -/
theorem markedThetaProduct_automorphy {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    markedThetaProduct τ a (τ * z) =
      (∏ i, -a i) * z ^ (-(Fintype.card ι : ℤ)) * markedThetaProduct τ a z := by
  classical
  unfold markedThetaProduct
  simp_rw [thetaProduct_scaled_automorphy hτ hτ0 (ha _) hz]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, zpow_neg, zpow_natCast, inv_pow]

/-- The actual marked divisor product as a genuine section of degree `card ι`. -/
def markedThetaSection {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    automorphicSections τ (Fintype.card ι : ℤ) (∏ i, -a i) :=
  sectionOfFunction hτ0 (markedThetaProduct τ a)
    (fun _ hz ↦ markedThetaProduct_differentiableAt hτ ha hz)
    (fun _ hz ↦ markedThetaProduct_automorphy hτ hτ0 a ha hz)

@[simp] theorem markedThetaSection_apply {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    (markedThetaSection hτ hτ0 a ha).val z = markedThetaProduct τ a z := by
  change normalizeAtZero (markedThetaProduct τ a) z = markedThetaProduct τ a z
  exact normalizeAtZero_of_ne _ hz

end Nagata.W08

end
end

section

/-! Global convergence and entire holomorphy of the literal normalized source
series, obtained from explicit summable Gaussian bounds at every allowed period. -/
noncomputable section
namespace Nagata.W08
open Nagata.W07

theorem normalizedThetaSeries_differentiable {n τ : ℝ} (hn : 0 < n)
    (hτ : 0 < τ) (hτone : τ < 1) (a K : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    Differentiable ℂ (fun x : ℂ ↦ ∑' p : ℤ, normalizedThetaTerm n a K ε τ p x) :=
  Nagata.W02.differentiable_normalizedThetaSeries_allTau hn hτ hτone hε

end Nagata.W08

end
end

section

/-! Exact divisor-support and simple-zero facts for the actual degree-one theta section. -/
namespace Nagata.W08

open Nagata.W21 Filter Topology

/-- The actual section has exactly the prescribed marked period orbit as its zero set on `ℂ*`. -/
theorem thetaProductSection_zero_iff {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    (thetaProductSection hτ hτ0 ha).val z = 0 ↔ ∃ k : ℤ, z = a * τ ^ k := by
  rw [thetaProductSection_apply hτ hτ0 ha hz]
  exact thetaProduct_scaled_eq_zero_iff hτ hτ0 ha hz

@[simp] theorem thetaProductSection_at_mark {τ a : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) :
    (thetaProductSection hτ hτ0 ha).val a = 0 := by
  rw [thetaProductSection_apply hτ hτ0 ha ha, div_self ha]
  exact thetaProduct_one hτ

/-- The zero extension changes no derivative at a genuine point. -/
theorem thetaProductSection_deriv {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    deriv (thetaProductSection hτ hτ0 ha).val z =
      deriv (fun w ↦ thetaProduct τ (w / a)) z := by
  apply Filter.EventuallyEq.deriv_eq
  exact normalizeAtZero_eventuallyEq (fun w ↦ thetaProduct τ (w / a)) hz

/-- Every actual section zero has nonzero derivative in the covering coordinate. -/
theorem thetaProductSection_zero_has_nonzero_deriv {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hf : (thetaProductSection hτ hτ0 ha).val z = 0) :
    deriv (thetaProductSection hτ hτ0 ha).val z ≠ 0 := by
  rw [thetaProductSection_deriv hτ hτ0 ha hz]
  apply thetaProduct_scaled_zero_has_nonzero_deriv hτ hτ0 ha hz
  simpa only [thetaProductSection_apply hτ hτ0 ha hz] using hf

end Nagata.W08

end

section

/-!
An actual global holomorphic section constructed from the normalized Laurent
series. The global logarithm-branch gluing and multiplier law are proved;
linear independence, dimension, divisors and the projective embedding are not
asserted by this construction.
-/
noncomputable section
namespace Nagata.W08

open Nagata.W07

/-- The normalized integer-frequency theta series as a genuine global multiplier section. -/
def normalizedThetaSection (n K : ℤ) (hn : 0 < n) (a : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) :
    automorphicSections (τ : ℂ) n (ε * ((τ ^ ((K : ℝ) - a) : ℝ) : ℂ)) :=
  automorphicSectionOfPeriodicFunction
    (fun x ↦ ∑' p : ℤ, normalizedThetaTerm (n : ℝ) a (K : ℝ) ε τ p x)
    (normalizedThetaSeries_differentiable (by exact_mod_cast hn) hτ hτone a (K : ℝ) hε)
    (fun x k ↦ normalizedThetaSeries_integerPeriod n K k a ε τ x)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))
    (fun x ↦ by
      rw [← Complex.ofReal_log hτ.le]
      simpa using normalizedThetaSeries_realShift (n : ℝ) a (K : ℝ) hε hτ x)

/-- Exact agreement with the normalized source series in every exponential coordinate. -/
theorem normalizedThetaSection_exp (n K : ℤ) (hn : 0 < n) (a : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (x : ℂ) :
    (normalizedThetaSection n K hn a hε hτ hτone).val (Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) a (K : ℝ) ε τ p x := by
  apply automorphicSectionOfPeriodicFunction_exp

end Nagata.W08

end
end

section

/-!
The actual global section, evaluated at the moving center `τ^x₀ * exp x`,
recovers exactly the normalized source series after the source scalar scaling.
-/
noncomputable section
namespace Nagata.W08

open Nagata.W07

/-- Centering the genuine section agrees with centering each actual source summand. -/
theorem normalizedThetaSection_centered (n K : ℤ) (hn : 0 < n) (a x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (x : ℂ) :
    ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) *
      (normalizedThetaSection n K hn a hε hτ hτone).val
        (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) (a + x₀ * (n : ℝ)) (K : ℝ) ε τ p x := by
  have he : Complex.exp (((x₀ * Real.log τ : ℝ) : ℂ)) = ((τ ^ x₀ : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
    congr 1
    rw [mul_comm x₀ (Real.log τ)]
  have hcenter : Complex.exp (((x₀ * Real.log τ : ℝ) : ℂ) + x) =
      ((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x := by
    rw [Complex.exp_add, he]
  rw [← hcenter, normalizedThetaSection_exp, ← tsum_mul_left]
  exact tsum_congr fun p ↦ normalizedThetaTerm_shift hτ (n : ℝ) a (K : ℝ) x₀ ε x p

end Nagata.W08

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaCoefficients
attribute [-instance] _root_.OAI.Nagata.Workers.W25.incidenceIndex_countable
attribute [-simp] _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic theta coefficient extraction on circles
-/

section

noncomputable section
namespace Nagata.W09
open Nagata.W07 Complex Metric

/-- On an imaginary logarithmic contour the frequency exponential has norm one. -/
theorem norm_normalizedThetaTerm_imaginary {n a K τ : ℝ} {ε : ℂ}
    (hτ : 0 < τ) (hε : ‖ε‖ = 1) (p : ℤ) (θ : ℝ) :
    ‖normalizedThetaTerm n a K ε τ p ((θ : ℂ) * Complex.I)‖ =
      τ ^ thetaExponent n a (p : ℝ) := by
  simp [normalizedThetaTerm, hε, Complex.norm_exp,
    Complex.mul_re, Complex.mul_im, abs_of_nonneg (Real.rpow_nonneg hτ.le _)]

/-- A bilateral geometric majorant, summable for every q in [0,1). -/
theorem summable_geometric_natAbs {q : ℝ} (hq : 0 ≤ q) (hqone : q < 1) :
    Summable (fun p : ℤ => q ^ p.natAbs) := by
  have hs := summable_geometric_of_lt_one hq hqone
  have hp : Summable (fun t : ℕ => q ^ (t : ℤ).natAbs) := by simpa using hs
  have hnat (t : ℕ) : ((t : ℤ) + 1).natAbs = t + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Int.natAbs_natCast (t + 1)
  have hm : Summable (fun t : ℕ => q ^ (-(t + 1 : ℤ)).natAbs) := by
    simpa only [Int.natAbs_neg, hnat] using
      (summable_nat_add_iff (f := fun t : ℕ => q ^ t) 1).2 hs
  exact hp.of_nat_of_neg_add_one hm

noncomputable def thetaImaginaryMajorant (τ n a : ℝ) (p : ℤ) : ℝ :=
  (τ ^ thetaMargin n a) ^ p.natAbs

theorem thetaImaginaryMajorant_summable {τ n a : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) (ha : 0 < a) (han : a < n) :
    Summable (thetaImaginaryMajorant τ n a) :=
  summable_geometric_natAbs (Real.rpow_nonneg hτ.le _)
    (Real.rpow_lt_one hτ.le hτone (thetaMargin_pos ha han))

theorem normalizedLaurentMonomial_circle_sharp_bound {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ ≤ 1) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ‖ε‖ = 1) {n : ℤ} (hn : 0 ≤ n)
    (K p : ℤ) {z : ℂ} (hz : z ∈ sphere 0 (τ ^ x₀)) :
    ‖normalizedLaurentCoefficient τ σ x₀ ε n K p * z ^ (K + n * p)‖ ≤
      thetaImaginaryMajorant τ (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ)) p := by
  obtain ⟨θ, _, rfl⟩ := exists_circle_angle_of_mem_sphere (Real.rpow_pos_of_pos hτ _) hz
  have heval : circleMap 0 (τ ^ x₀) θ = ((τ ^ x₀ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [circleMap, zero_add]
  rw [heval, normalizedLaurentCoefficient_eval hτ,
    norm_normalizedThetaTerm_imaginary hτ hε]
  exact theta_power_le_geometric (by exact_mod_cast hn) hτ hτone p

theorem normalizedThetaTerm_hasSum_imaginary {τ n a K : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) (hn : 0 ≤ n) (ha : 0 < a) (han : a < n)
    {ε : ℂ} (hε : ‖ε‖ = 1) (θ : ℝ) :
    HasSum (fun p : ℤ => normalizedThetaTerm n a K ε τ p ((θ : ℂ) * Complex.I))
      (∑' p : ℤ, normalizedThetaTerm n a K ε τ p ((θ : ℂ) * Complex.I)) := by
  apply Summable.hasSum
  apply Summable.of_norm
  apply (thetaImaginaryMajorant_summable hτ hτone ha han).of_nonneg_of_le
  · intro p; exact norm_nonneg _
  · intro p
    rw [norm_normalizedThetaTerm_imaginary hτ hε]
    exact theta_power_le_geometric hn hτ hτone.le p

end Nagata.W09

end
end

section

noncomputable section
namespace Nagata.W09

open Nagata.W07

/-- The manuscript's normalized theta section as a genuine holomorphic
multiplier section, with the common multiplier gamma=epsilon*tau^sigma. -/
def normalizedSourceThetaSection (n K : ℤ) (hn : 0 < n) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) :
    Nagata.W08.automorphicSections (τ : ℂ) n (ε * ((τ ^ σ : ℝ) : ℂ)) := by
  let g := Nagata.W08.normalizedThetaSection n K hn ((K : ℝ) - σ) hε hτ hτone
  let c : ℂ := ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ)
  refine ⟨fun z => c * g.val z, ?_, ?_, ?_⟩
  · change c * g.val 0 = 0
    rw [g.property.1, mul_zero]
  · intro z hz
    exact (differentiableAt_const c).mul (g.property.2.1 z hz)
  · intro z hz
    change c * g.val ((τ : ℂ) * z) = _
    rw [g.property.2.2 z hz]
    have hσ : (K : ℝ) - ((K : ℝ) - σ) = σ := by ring
    calc
      _ = (ε * ((τ ^ ((K : ℝ) - ((K : ℝ) - σ)) : ℝ) : ℂ)) *
          z ^ (-n) * (c * g.val z) := by ring
      _ = _ := congrArg (fun t : ℝ => (ε * (t : ℂ)) * z ^ (-n) * (c * g.val z))
        (congrArg (fun t : ℝ => τ ^ t) hσ)

@[simp] theorem normalizedSourceThetaSection_apply
    (n K : ℤ) (hn : 0 < n) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (z : ℂ) :
    (normalizedSourceThetaSection n K hn σ x₀ hε hτ hτone).val z =
      ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) *
        (Nagata.W08.normalizedThetaSection n K hn ((K : ℝ) - σ) hε hτ hτone).val z := rfl

/-- Exact local expression of the genuine global source-normalized section. -/
theorem normalizedSourceThetaSection_centered
    (n K : ℤ) (hn : 0 < n) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (x : ℂ) :
    (normalizedSourceThetaSection n K hn σ x₀ hε hτ hτone).val
      (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ))
        (K : ℝ) ε τ p x :=
  Nagata.W08.normalizedThetaSection_centered n K hn ((K : ℝ) - σ) x₀ hε hτ hτone x

end Nagata.W09

end
end

section

namespace Nagata.W09
open Complex Metric Nagata.W07

/-- The exact local theta-series identity and the checked fixed-disk majorant
supply a genuine monomial HasSum on the physical circle r=tau^x0. -/
theorem normalizedLaurentMonomial_hasSum_on_circle_all_tau
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ‖ε‖ = 1) {n : ℤ} (hn : 0 ≤ n) (K : ℤ)
    (ha : 0 < (K : ℝ) - σ + x₀ * (n : ℝ))
    (han : (K : ℝ) - σ + x₀ * (n : ℝ) < (n : ℝ))
    (f : ℂ → ℂ)
    (hlocal : ∀ x : ℂ, f (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ))
        (K : ℝ) ε τ p x)
    {z : ℂ} (hz : z ∈ sphere 0 (τ ^ x₀)) :
    HasSum (fun p : ℤ => normalizedLaurentCoefficient τ σ x₀ ε n K p * z ^ (K + n * p)) (f z) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_circle_angle_of_mem_sphere (Real.rpow_pos_of_pos hτ _) hz
  have heval : circleMap 0 (τ ^ x₀) θ = ((τ ^ x₀ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [circleMap, zero_add]
  rw [heval, hlocal]
  simpa only [normalizedLaurentCoefficient_eval hτ] using
    normalizedThetaTerm_hasSum_imaginary hτ hτone (by exact_mod_cast hn) ha han hε θ

/-- Under the exact local theta identity, actual contour extraction recovers
each explicit chosen Laurent coefficient; normal convergence is proved above. -/
theorem analyticLaurentCoeff_of_local_theta_series_all_tau
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ‖ε‖ = 1) {n : ℤ} (hn : 0 < n) (K : ℤ)
    (ha : 0 < (K : ℝ) - σ + x₀ * (n : ℝ))
    (han : (K : ℝ) - σ + x₀ * (n : ℝ) < (n : ℝ))
    (f : ℂ → ℂ)
    (hlocal : ∀ x : ℂ, f (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ))
        (K : ℝ) ε τ p x) (p : ℤ) :
    analyticLaurentCoeff (τ ^ x₀) f (K + n * p) = normalizedLaurentCoefficient τ σ x₀ ε n K p := by
  refine analyticLaurentCoeff_monomial_series_at (Real.rpow_pos_of_pos hτ _)
    (normalizedLaurentCoefficient τ σ x₀ ε n K) (fun p : ℤ => K + n * p)
    ?_ f (thetaImaginaryMajorant τ (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ)))
    (thetaImaginaryMajorant_summable hτ hτone ha han) ?_ ?_ p
  · intro a b hab
    exact mul_left_cancel₀ hn.ne' (add_left_cancel hab)
  · intro i z hz
    exact normalizedLaurentMonomial_circle_sharp_bound hτ hτone.le σ x₀ hε hn.le K i hz
  · intro z hz
    exact normalizedLaurentMonomial_hasSum_on_circle_all_tau hτ hτone σ x₀ hε hn.le K ha han f hlocal hz

/-- The analytic coefficient vanishes outside the selected residue class. -/
theorem analyticLaurentCoeff_local_theta_off_residue_all_tau
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ‖ε‖ = 1) {n : ℤ} (hn : 0 ≤ n) (K : ℤ)
    (ha : 0 < (K : ℝ) - σ + x₀ * (n : ℝ))
    (han : (K : ℝ) - σ + x₀ * (n : ℝ) < (n : ℝ))
    (f : ℂ → ℂ)
    (hlocal : ∀ x : ℂ, f (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ))
        (K : ℝ) ε τ p x) (k : ℤ) (hk : k % n ≠ K % n) :
    analyticLaurentCoeff (τ ^ x₀) f k = 0 := by
  refine analyticLaurentCoeff_monomial_series_eq_zero (Real.rpow_pos_of_pos hτ _)
    (normalizedLaurentCoefficient τ σ x₀ ε n K) (fun p : ℤ => K + n * p)
    f (thetaImaginaryMajorant τ (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ)))
    (thetaImaginaryMajorant_summable hτ hτone ha han) ?_ ?_ k ?_
  · intro i z hz
    exact normalizedLaurentMonomial_circle_sharp_bound hτ hτone.le σ x₀ hε hn K i hz
  · intro z hz
    exact normalizedLaurentMonomial_hasSum_on_circle_all_tau hτ hτone σ x₀ hε hn K ha han f hlocal hz
  · rintro ⟨p, hp⟩
    apply hk
    rw [← hp]
    simp

/-- Literal analytic extraction of the normalized local theta series equals
the explicitly constructed recurrence coefficient sequence at every integer. -/
theorem analyticLaurentCoeff_local_theta_eq_supportedOrbit_all_tau
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ‖ε‖ = 1) {n : ℤ} (hn : 0 < n) (K : ℤ)
    (ha : 0 < (K : ℝ) - σ + x₀ * (n : ℝ))
    (han : (K : ℝ) - σ + x₀ * (n : ℝ) < (n : ℝ))
    (f : ℂ → ℂ)
    (hlocal : ∀ x : ℂ, f (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      ∑' p : ℤ, normalizedThetaTerm (n : ℝ) ((K : ℝ) - σ + x₀ * (n : ℝ))
        (K : ℝ) ε τ p x) (k : ℤ) :
    analyticLaurentCoeff (τ ^ x₀) f k =
      supportedOrbitCoefficient (τ : ℂ) (ε * ((τ ^ σ : ℝ) : ℂ)) n K
        ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) k := by
  by_cases hdiv : n ∣ k - K
  · let p := (k - K) / n
    have hp : n * p = k - K := Int.mul_ediv_cancel_of_dvd hdiv
    have hk : k = K + n * p := by omega
    rw [hk, analyticLaurentCoeff_of_local_theta_series_all_tau hτ hτone σ x₀ hε hn K ha han f hlocal,
      supportedOrbitCoefficient_on_orbit _ _ hn.ne', normalizedLaurentCoefficient_eq_orbitValue hτ]
  · have hres : k % n ≠ K % n := by
      intro heq
      exact hdiv (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq))
    rw [analyticLaurentCoeff_local_theta_off_residue_all_tau hτ hτone σ x₀ hε hn.le K ha han f hlocal k hres]
    simp only [supportedOrbitCoefficient, ite_eq_right hdiv]

end Nagata.W09

end

section

noncomputable section
namespace Nagata.W09
open Nagata.W07

/-- The actual analytic extraction map of the genuine global theta section is
exactly the explicit supported Laurent orbit, for the concrete normal-convergence
parameter range used by the degeneration. -/
theorem laurentCoefficientMap_normalizedSourceThetaSection_all_tau
    (n K : ℤ) (hn : 0 < n) (σ x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) (hunit : ‖ε‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (ha : 0 < (K : ℝ) - σ + x₀ * (n : ℝ))
    (han : (K : ℝ) - σ + x₀ * (n : ℝ) < (n : ℝ)) (k : ℤ) :
    laurentCoefficientMap (τ : ℂ) n (ε * ((τ ^ σ : ℝ) : ℂ))
      (normalizedSourceThetaSection n K hn σ x₀ hε hτ hτone) k =
      supportedOrbitCoefficient (τ : ℂ) (ε * ((τ ^ σ : ℝ) : ℂ)) n K
        ((τ ^ (-x₀ * (K : ℝ)) : ℝ) : ℂ) k := by
  let f := normalizedSourceThetaSection n K hn σ x₀ hε hτ hτone
  change analyticLaurentCoeff 1 f.val k = _
  rw [← analyticLaurentCoeff_radius_independent (Real.rpow_pos_of_pos hτ x₀)
    zero_lt_one f.property.2.1 k]
  exact analyticLaurentCoeff_local_theta_eq_supportedOrbit_all_tau hτ hτone σ x₀ hunit hn K ha han
    f.val (normalizedSourceThetaSection_centered n K hn σ x₀ hε hτ hτone) k

end Nagata.W09

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaPolynomialBases
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Specialized theta and polynomial bases of section spaces
-/

section

/-! The actual polynomial-section space has the finite coefficient-product
presentation proved in PolynomialBlocks. No theta basis or dimension is assumed
in that equivalence. The subsequent basis constructor states all still-needed
coefficient-map inputs explicitly. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces

def polynomialSectionCoordinates (τ γL γP : ℂ) (d m : ℤ) (P : ℂ → ℂ) :
    polynomialSections τ γL γP d m P ≃ₗ[ℂ]
      ((j : Fin ((d / 3).toNat + 1)) → coefficientSpace τ γL γP d m (j.val : ℤ) P) :=
  boundedPolynomialEquiv (d / 3).toNat
    (fun j => coefficientSpace τ γL γP d m (j : ℤ) P)

@[simp] theorem polynomialSectionCoordinates_apply
    (τ γL γP : ℂ) (d m : ℤ) (P : ℂ → ℂ)
    (F : polynomialSections τ γL γP d m P) (j : Fin ((d / 3).toNat + 1)) :
    (polynomialSectionCoordinates τ γL γP d m P F j).val = F.val.coeff j.val := rfl

/-- Conditional assembly from actual block coefficient maps and actual delta
vectors. Each analytic input is exposed; no branch basis is supplied as a field. -/
def polynomialSectionBasisFromCoefficients (τ γL γP : ℂ) (d m : ℤ) (P : ℂ → ℂ)
    (I : Fin ((d / 3).toNat + 1) → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (c : ∀ j, coefficientSpace τ γL γP d m (j.val : ℤ) P →ₗ[ℂ] (I j → ℂ))
    (hc : ∀ j, Function.Injective (c j))
    (v : ∀ j, I j → coefficientSpace τ γL γP d m (j.val : ℤ) P)
    (hv : ∀ j i, c j (v j i) = Pi.single i 1) :
    Basis (Σ j, I j) ℂ (polynomialSections τ γL γP d m P) :=
  boundedPolynomialBasis (d / 3).toNat
    (fun j => coefficientSpace τ γL γP d m (j : ℤ) P) I
    (fun j => basisFromCoefficients (c j) (hc j) (v j) (hv j))

end Nagata.Workers.W10

end
end

section

noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W07 Nagata.W08 Nagata.W09

variable (n : ℤ) (hn : 0 < n) (σ x₀ : ℝ)
  {ε : ℂ} (hε : ε ≠ 0) (hunit : ‖ε‖ = 1)
  {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (hC : Function.Injective (laurentCoefficientMap (τ : ℂ) n (ε * ((τ ^ σ : ℝ) : ℂ))))
  (hU : σ - x₀ * (n : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ))

/-- The genuine centered source theta family is a basis for every real
parameter 0 < tau < 1, with the literal nonintegral residue interval. -/
def centeredThetaSectionBasis :
    Basis (thetaIndices (σ - x₀ * (n : ℝ)) n) ℂ
      (automorphicSections (τ : ℂ) n (ε * ((τ ^ σ : ℝ) : ℂ))) := by
  have hγ : ε * ((τ ^ σ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hε (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hτ σ)))
  apply basisFromSupportedOrbits (laurentCoefficientMap (τ : ℂ) n (ε * ((τ ^ σ : ℝ) : ℂ)))
    (τ : ℂ) (ε * ((τ ^ σ : ℝ) : ℂ)) (σ - x₀ * (n : ℝ)) n
    (fun K => ((τ ^ (-x₀ * (K.val : ℝ)) : ℝ) : ℂ))
    (fun K => normalization_scalar_ne_zero hτ x₀ K.val)
    (residueCoefficientMap_injective _ hC (τ : ℂ) (ε * ((τ ^ σ : ℝ) : ℂ))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)) hγ _ hn
      (laurentCoefficientMap_recurrence_pos_real hτ n _ hγ))
    (fun K => normalizedSourceThetaSection n K.val hn σ x₀ hε hτ hτone)
  intro K k
  have hmem := (mem_thetaIndices_iff hU).mp K.property
  exact laurentCoefficientMap_normalizedSourceThetaSection_all_tau n K.val hn σ x₀ hε hunit
    hτ hτone (by linarith [hmem.1]) (by linarith [hmem.2]) k

@[simp] theorem centeredThetaSectionBasis_apply
    (K : thetaIndices (σ - x₀ * (n : ℝ)) n) :
    centeredThetaSectionBasis n hn σ x₀ hε hunit hτ hτone hC hU K =
    normalizedSourceThetaSection n K.val hn σ x₀ hε hτ hτone := by
  unfold centeredThetaSectionBasis
  exact basisFromSupportedOrbits_apply _ _ _ _ _ _ _ _ _ _ K

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialBases
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial basis expressions and coefficient-branch bases
-/

section

/-! Genuine first and high coefficient branches, including the zero-degree tip
as a special source degree of the high branch. Multiplication injectivity uses
actual analyticity and finite zero orders of the marked product. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W08 Nagata.CoefficientSpaces

/-- The first branch is literally the common automorphic-section space. -/
def firstCoefficientEquiv (τ γL γP : ℂ) (d m j : ℤ) (P : ℂ → ℂ) (hj : j ≤ m) :
    automorphicSections τ (3 * (d - 3 * m))
      (γL ^ (d - 3 * m) * normalMinusMarkedMultiplier γL γP ^ (m - j)) ≃ₗ[ℂ]
      coefficientSpace τ γL γP d m j P :=
  LinearEquiv.ofEq _ _ (by simp only [coefficientSpace, ite_eq_left hj])

/-- The high-branch map is actual multiplication by the marked product power. -/
def highCoefficientMap (τ γL γP : ℂ) (d m j : ℤ) (P : ℂ → ℂ) (hj : m < j) :
    automorphicSections τ (3 * (d - 3 * j)) (γL ^ (d - 3 * j)) →ₗ[ℂ]
      coefficientSpace τ γL γP d m j P where
  toFun f := ⟨multiplyPower P (j - m).toNat f.val,
    (mem_coefficientSpace_second hj).mpr ⟨f.val, f.property, rfl⟩⟩
  map_add' f g := by apply Subtype.ext; exact (multiplyPower P (j - m).toNat).map_add f.val g.val
  map_smul' a f := by apply Subtype.ext; exact (multiplyPower P (j - m).toNat).map_smul a f.val

@[simp] theorem highCoefficientMap_apply (τ γL γP : ℂ) (d m j : ℤ)
    (P : ℂ → ℂ) (hj : m < j)
    (f : automorphicSections τ (3 * (d - 3 * j)) (γL ^ (d - 3 * j))) (z : ℂ) :
    (highCoefficientMap τ γL γP d m j P hj f).val z = P z ^ (j - m).toNat * f.val z := rfl

theorem highCoefficientMap_surjective (τ γL γP : ℂ) (d m j : ℤ)
    (P : ℂ → ℂ) (hj : m < j) :
    Function.Surjective (highCoefficientMap τ γL γP d m j P hj) := by
  intro g
  obtain ⟨f, hf, hfg⟩ := (mem_coefficientSpace_second hj).mp g.property
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  exact hfg

theorem highCoefficientMap_injective (τ γL γP : ℂ) (d m j : ℤ)
    (P : ℂ → ℂ) (hj : m < j)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤) :
    Function.Injective (highCoefficientMap τ γL γP d m j P hj) := by
  intro f g hfg
  apply multiplySection_injective τ (γL ^ (d - 3 * j)) (3 * (d - 3 * j))
    P (j - m).toNat hP hPfin
  exact congrArg Subtype.val hfg

/-- The high-branch image is linearly equivalent to its genuine source sections.
This applies equally when d-3j=0; no positive-degree assumption hides the tip. -/
def highCoefficientEquiv (τ γL γP : ℂ) (d m j : ℤ)
    (P : ℂ → ℂ) (hj : m < j)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤) :
    automorphicSections τ (3 * (d - 3 * j)) (γL ^ (d - 3 * j)) ≃ₗ[ℂ]
      coefficientSpace τ γL γP d m j P :=
  LinearEquiv.ofBijective (highCoefficientMap τ γL γP d m j P hj)
    ⟨highCoefficientMap_injective τ γL γP d m j P hj hP hPfin,
      highCoefficientMap_surjective τ γL γP d m j P hj⟩

end Nagata.Workers.W10

end
end

section

/-! Assembly of all literal coefficient branches into a basis indexed by the
actual exponent set. Analytic source coefficient injectivity and theta identities
remain explicit inputs. No basis or dimension is postulated. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents Nagata.W08

/-- The genuine source section space before high-branch multiplication by Pi. -/
def sourceBlock (τ γL γP : ℂ) (d m j : ℤ) : Submodule ℂ (ℂ → ℂ) :=
  if j ≤ m then
    automorphicSections τ (3 * (d - 3 * m))
      (γL ^ (d - 3 * m) * normalMinusMarkedMultiplier γL γP ^ (m - j))
  else automorphicSections τ (3 * (d - 3 * j)) (γL ^ (d - 3 * j))

/-- Both positive-degree branches and the degree-zero tip use the literal source
space and the actual injective marked-product multiplication. -/
def sourceCoefficientEquiv (τ γL γP : ℂ) (d m j : ℤ) (P : ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤) :
    sourceBlock τ γL γP d m j ≃ₗ[ℂ] coefficientSpace τ γL γP d m j P := by
  by_cases hj : j ≤ m
  · exact (LinearEquiv.ofEq _ _ (by simp only [sourceBlock, ite_eq_left hj])).trans
      (firstCoefficientEquiv τ γL γP d m j P hj)
  · exact (LinearEquiv.ofEq _ _ (by simp only [sourceBlock, ite_eq_right hj])).trans
      (highCoefficientEquiv τ γL γP d m j P (lt_of_not_ge hj) hP hPfin)

/-- Extract the source coordinates after the proved coefficient-image equivalence. -/
def blockCoordinateMap (τ γL γP : ℂ) (d m j : ℤ) (a Δ : ℝ) (P : ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
    (c : sourceBlock τ γL γP d m j →ₗ[ℂ] (ColumnFiber d m a Δ j → ℂ)) :
    coefficientSpace τ γL γP d m j P →ₗ[ℂ] (ColumnFiber d m a Δ j → ℂ) :=
  c.comp (sourceCoefficientEquiv τ γL γP d m j P hP hPfin).symm.toLinearMap

theorem blockCoordinateMap_injective (τ γL γP : ℂ) (d m j : ℤ) (a Δ : ℝ) (P : ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
    (c : sourceBlock τ γL γP d m j →ₗ[ℂ] (ColumnFiber d m a Δ j → ℂ))
    (hc : Function.Injective c) :
    Function.Injective (blockCoordinateMap τ γL γP d m j a Δ P hP hPfin c) :=
  hc.comp (sourceCoefficientEquiv τ γL γP d m j P hP hPfin).symm.injective

/-- A genuine basis on the literal polynomial-section space, conditional exactly
on the source Laurent-coordinate injectivity and theta coefficient identities.
Every index is an actual column in the manuscript's three-branch exponent set. -/
def literalPolynomialBasis (τ γL γP : ℂ) (d m : ℤ) (a Δ : ℝ) (P : ℂ → ℂ)
    (hm : 0 ≤ m) (hd : 3 * m < d)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
    (c : ∀ j : Fin ((d / 3).toNat + 1), sourceBlock τ γL γP d m (j.val : ℤ) →ₗ[ℂ]
      (ColumnFiber d m a Δ (j.val : ℤ) → ℂ))
    (hc : ∀ j, Function.Injective (c j))
    (theta : ∀ j : Fin ((d / 3).toNat + 1), ColumnFiber d m a Δ (j.val : ℤ) →
      sourceBlock τ γL γP d m (j.val : ℤ))
    (htheta : ∀ j K, c j (theta j K) = Pi.single K 1) :
    Basis (Column d m a Δ) ℂ (polynomialSections τ γL γP d m P) := by
  classical
  let I := fun j : Fin ((d / 3).toNat + 1) => ColumnFiber d m a Δ (j.val : ℤ)
  let e := fun j : Fin ((d / 3).toNat + 1) =>
    sourceCoefficientEquiv τ γL γP d m (j.val : ℤ) P hP hPfin
  let cc := fun j => blockCoordinateMap τ γL γP d m (j.val : ℤ) a Δ P hP hPfin (c j)
  have hinj : ∀ j, Function.Injective (cc j) := fun j =>
    blockCoordinateMap_injective τ γL γP d m (j.val : ℤ) a Δ P hP hPfin (c j) (hc j)
  let v := fun j K => e j (theta j K)
  have hv : ∀ j K, cc j (v j K) = Pi.single K 1 := by
    intro j K
    change c j ((e j).symm (e j (theta j K))) = _
    rw [LinearEquiv.symm_apply_apply, htheta]
  exact (polynomialSectionBasisFromCoefficients τ γL γP d m P I cc hinj v hv).reindex
    (columnFiberEquiv d m a Δ hm hd)

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ConstantSections
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
attribute [-simp] _root_.OAI.Nagata.W08.markedThetaSection_apply _root_.OAI.Nagata.W08.quotientSectionOfAutomorphic_apply _root_.OAI.Nagata.W08.thetaProductSection_apply _root_.OAI.Nagata.W08.thetaProductSection_at_mark _root_.OAI.Nagata.W09.normalizedSourceThetaSection_apply _root_.OAI.Nagata.Workers.W10.centeredThetaSectionBasis_apply _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Contraction constancy and zero-degree sections
-/

section

/-! A bounded holomorphic function on the punctured plane invariant under a
strict contraction is constant there. The proof uses the actual removable
singularity limit and convergence of contraction iterates. -/

namespace Nagata.W19

open Filter Topology

theorem contraction_invariant_nat_pow {τ : ℂ} (hτ : τ ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, z ≠ 0 → f (τ * z) = f z)
    (z : ℂ) (hz : z ≠ 0) (n : ℕ) : f (τ ^ n * z) = f z := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ', mul_assoc, hf _ (mul_ne_zero (pow_ne_zero n hτ) hz), hn]

theorem contraction_invariant_zpow {τ : ℂ} (hτ : τ ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, z ≠ 0 → f (τ * z) = f z)
    (z : ℂ) (hz : z ≠ 0) (n : ℤ) : f (τ ^ n * z) = f z := by
  cases n with
  | ofNat n => simpa using contraction_invariant_nat_pow hτ hf z hz n
  | negSucc n =>
    have h := contraction_invariant_nat_pow hτ hf
      (τ ^ (-(n + 1 : ℤ)) * z) (mul_ne_zero (zpow_ne_zero _ hτ) hz) (n + 1)
    have hcancel : τ ^ (n + 1) * (τ ^ (-(n + 1 : ℤ)) * z) = z := by
      rw [zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp,
        zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ), one_mul]
    rw [hcancel] at h
    exact h.symm

theorem bounded_holomorphic_contraction_constant {τ : ℂ}
    (hτ : τ ≠ 0) (hτ1 : ‖τ‖ < 1) (f : ℂ → ℂ)
    (hhol : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (hperiod : ∀ z, z ≠ 0 → f (τ * z) = f z)
    (hbounded : ∃ B : ℝ, ∀ z, z ≠ 0 → ‖f z‖ ≤ B) :
    ∀ z, z ≠ 0 → f z = f 1 := by
  obtain ⟨B, hB⟩ := hbounded
  have hlim : Tendsto f (𝓝[≠] (0 : ℂ))
      (𝓝 (limUnder (𝓝[≠] (0 : ℂ)) f)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun z hz => hhol z hz
    · refine ⟨B + ‖f 0‖, ?_⟩
      change ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z - f 0‖ ≤ B + ‖f 0‖
      exact Filter.Eventually.mono self_mem_nhdsWithin fun z hz =>
        norm_sub_le_of_le (hB z hz) le_rfl
  have hvalue : ∀ z, z ≠ 0 → f z = limUnder (𝓝[≠] (0 : ℂ)) f := by
    intro z hz
    have horbit : Tendsto (fun n : ℕ => τ ^ n * z) atTop (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hτ1).mul_const z
      · exact mul_ne_zero (pow_ne_zero n hτ) hz
    have hc : Tendsto (fun _ : ℕ => f z) atTop
        (𝓝 (limUnder (𝓝[≠] (0 : ℂ)) f)) := by
      simpa only [Function.comp_def, contraction_invariant_nat_pow hτ hperiod z hz] using
        hlim.comp horbit
    exact tendsto_nhds_unique tendsto_const_nhds hc
  intro z hz
  exact (hvalue z hz).trans (hvalue 1 one_ne_zero).symm

end Nagata.W19

end

section

/-! The actual degree-zero trivial-multiplier automorphic section space is
one-dimensional, by compact annulus bounds and removable singularities. -/

noncomputable section
namespace Nagata.W19

open Nagata.W08 Nagata.Workers.W05 Nagata.Workers.W10

theorem periodic_holomorphic_bounded {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (f : ℂ → ℂ) (hhol : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (hperiod : ∀ z, z ≠ 0 → f ((τ : ℂ) * z) = f z) :
    ∃ B : ℝ, ∀ z, z ≠ 0 → ‖f z‖ ≤ B := by
  have hcont : ContinuousOn (fun z => ‖f z‖) (closedAnnulus τ) := by
    intro z hz
    exact (hhol z (norm_pos_iff.mp (lt_of_lt_of_le hτ hz.1))).continuousAt.norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedAnnulus τ).bddAbove_image hcont
  refine ⟨B, ?_⟩
  intro z hz
  obtain ⟨k, hk⟩ := exists_zpow_in_annulus hτ hτ1 z hz
  have hval := contraction_invariant_zpow (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))
    hperiod z hz k
  rw [← hval]
  exact hB (Set.mem_image_of_mem _ hk)

theorem degree_zero_section_constant {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (f : automorphicSections (τ : ℂ) 0 1) (z : ℂ) (hz : z ≠ 0) :
    f.val z = f.val 1 := by
  have hp : ∀ z, z ≠ 0 → f.val ((τ : ℂ) * z) = f.val z := by
    intro z hz
    simpa using f.property.2.2 z hz
  exact bounded_holomorphic_contraction_constant
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))
    (by simpa only [Complex.norm_of_nonneg hτ.le] using hτ1)
    f.val f.property.2.1 hp (periodic_holomorphic_bounded hτ hτ1 f.val f.property.2.1 hp) z hz

/-- Evaluation at one is a genuine linear equivalence for actual sections. -/
def degreeZeroSectionEquiv {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    automorphicSections (τ : ℂ) 0 1 ≃ₗ[ℂ] ℂ where
  toFun f := f.val 1
  invFun a := normalizedConstantSection (τ : ℂ)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)) a
  left_inv f := by
    apply automorphicSections_ext
    intro z hz
    rw [normalizedConstantSection_apply _ _ _ hz]
    exact (degree_zero_section_constant hτ hτ1 f z hz).symm
  right_inv a := normalizedConstantSection_apply _ _ _ one_ne_zero
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A basis of the actual section space with its single constant-one vector. -/
def degreeZeroConstantBasis {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    Module.Basis PUnit ℂ (automorphicSections (τ : ℂ) 0 1) :=
  (Module.Basis.singleton PUnit ℂ).map (degreeZeroSectionEquiv hτ hτ1).symm

@[simp] theorem degreeZeroConstantBasis_apply {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (i : PUnit) : degreeZeroConstantBasis hτ hτ1 i =
      normalizedConstantSection (τ : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)) 1 := by
  simp [degreeZeroConstantBasis, degreeZeroSectionEquiv]

end Nagata.W19

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Fourier
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

/-!
# Circle traces, Fourier uniqueness, and Laurent reconstruction
-/

/-! Actual restrictions of punctured-plane functions to circles of positive radius. -/
namespace Nagata.W01

section

abbrev AngularCircle := AddCircle (2 * Real.pi)

def circleParam (r : ℝ) (t : AngularCircle) : ℂ :=
  (r : ℂ) * (AddCircle.toCircle t : ℂ)

theorem circleParam_ne_zero {r : ℝ} (hr : 0 < r) (t : AngularCircle) :
    circleParam r t ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (AddCircle.toCircle t).coe_ne_zero

theorem continuous_circleParam (r : ℝ) : Continuous (circleParam r) :=
  continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)

theorem circleParam_coe (r θ : ℝ) :
    circleParam r (θ : AngularCircle) = circleMap 0 r θ := by
  simp [circleParam, AddCircle.toCircle_apply_mk, Real.two_pi_pos.ne', Circle.coe_exp, circleMap]

theorem circleParam_arg (z : ℂ) :
    circleParam ‖z‖ (Complex.arg z : AngularCircle) = z := by
  rw [circleParam_coe]
  simp [circleMap]

def circleTrace (r : ℝ) (f : ℂ → ℂ) : AngularCircle → ℂ :=
  fun t => f (circleParam r t)

@[simp] theorem circleTrace_coe (r : ℝ) (f : ℂ → ℂ) (θ : ℝ) :
    circleTrace r f (θ : AngularCircle) = f (circleMap 0 r θ) := by
  rw [circleTrace, circleParam_coe]

theorem continuous_circleTrace {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : ∀ z, z ≠ 0 → ContinuousAt f z) : Continuous (circleTrace r f) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hf _ (circleParam_ne_zero hr t)).comp (continuous_circleParam r).continuousAt

/-- The actual continuous restriction to the circle, with continuity proved locally. -/
def circleTraceMap (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → ContinuousAt f z) : C(AngularCircle, ℂ) :=
  ⟨circleTrace r f, continuous_circleTrace hr hf⟩

/-- Positive-radius circles exhaust the genuine domain C*. -/
theorem punctured_eq_zero_of_circleTrace_zero {f : ℂ → ℂ}
    (h : ∀ r : ℝ, 0 < r → ∀ t : AngularCircle, circleTrace r f t = 0) :
    ∀ z : ℂ, z ≠ 0 → f z = 0 := by
  intro z hz
  have hh := h ‖z‖ (norm_pos_iff.mpr hz) (Complex.arg z : AngularCircle)
  simpa [circleTrace, circleParam_arg] using hh

/-! Genuine continuous-circle Fourier uniqueness, for Laurent reconstruction. -/

variable {T : ℝ} [Fact (0 < T)]

/-- A genuine continuous function on a circle is determined by its Fourier coefficients. -/
theorem continuous_circle_zero_of_fourier_zero (f : C(AddCircle T, ℂ))
    (h : ∀ k : ℤ, fourierCoeff f k = 0) : f = 0 := by
  have hs : Summable (fourierCoeff f) := by
    simpa only [show fourierCoeff f = (fun _ : ℤ => (0 : ℂ)) from funext h]
      using (summable_zero : Summable (fun _ : ℤ => (0 : ℂ)))
  ext x
  have hsum := has_pointwise_sum_fourier_series_of_summable hs x
  simp only [h, zero_smul] at hsum
  exact hsum.unique hasSum_zero

end

/-! Exact algebraic factors in the genuine Laurent/Fourier integral comparison. -/
open Complex

theorem laurent_tangent_integrand (z w : ℂ) (hz : z ≠ 0) (k : ℤ) :
    (z * I) * (z ^ (-k - 1) * w) = I * z ^ (-k) * w := by
  have hpow : z * z ^ (-k - 1) = z ^ (-k) := by
    conv_lhs => lhs; rw [← zpow_one z]
    rw [← zpow_add₀ hz]
    congr 1
    omega
  calc
    _ = I * (z * z ^ (-k - 1)) * w := by ring
    _ = _ := by rw [hpow]

theorem laurent_radius_factor_ne_zero {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (r : ℂ) ^ (-k) ≠ 0 :=
  zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')

end Nagata.W01

section

/-! The actual circle-integral Laurent coefficients are scaled Fourier coefficients.
This identifies genuine analytic extraction and proves uniqueness on C* once the
coefficients vanish on every positive-radius circle. -/
open Complex Real
namespace Nagata.W01

local instance instFactLtRealOfNatHMulPi_solutions : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem fourier_eq_circle_zpow (k : ℤ) (t : AngularCircle) :
    fourier k t = (AddCircle.toCircle t : ℂ) ^ k := by
  rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem circleMap_zpow_fourier (r θ : ℝ) (k : ℤ) :
    circleMap 0 r θ ^ k = (r : ℂ) ^ k * fourier k (θ : AngularCircle) := by
  rw [← circleParam_coe, circleParam, mul_zpow, fourier_eq_circle_zpow]

theorem laurent_integrand_parameterization {r : ℝ} (hr : 0 < r)
    (f : ℂ → ℂ) (k : ℤ) (θ : ℝ) :
    (circleMap 0 r θ * I) * ((circleMap 0 r θ) ^ (-k - 1) * f (circleMap 0 r θ)) =
      (I * (r : ℂ) ^ (-k)) * (fourier (-k) (θ : AngularCircle) * f (circleMap 0 r θ)) := by
  have hz : circleMap 0 r θ ≠ 0 := by
    simpa [circleParam_coe] using circleParam_ne_zero hr (θ : AngularCircle)
  rw [laurent_tangent_integrand _ _ hz, circleMap_zpow_fourier]
  ring
/-- Exact comparison of the genuine complex circle integral with Fourier extraction. -/
theorem analyticLaurentCoeff_eq_fourier {r : ℝ} (hr : 0 < r)
    (f : ℂ → ℂ) (k : ℤ) :
    Nagata.W09.analyticLaurentCoeff r f k =
      (r : ℂ) ^ (-k) * fourierCoeff (circleTrace r f) k := by
  unfold Nagata.W09.analyticLaurentCoeff circleIntegral
  simp only [deriv_circleMap, smul_eq_mul]
  have hi : (fun θ : ℝ => (circleMap 0 r θ * I) *
      ((circleMap 0 r θ) ^ (-k - 1) * f (circleMap 0 r θ))) =
      (fun θ : ℝ => (I * (r : ℂ) ^ (-k)) *
        (fourier (-k) (θ : AngularCircle) * f (circleMap 0 r θ))) :=
    funext (laurent_integrand_parameterization hr f k)
  rw [hi, intervalIntegral.integral_const_mul (a := 0) (b := 2 * Real.pi)
    (μ := MeasureTheory.volume) (I * (r : ℂ) ^ (-k))
    (fun θ : ℝ => fourier (-k) (θ : AngularCircle) * f (circleMap 0 r θ))]
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, smul_eq_mul, circleTrace_coe, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, Complex.I_ne_zero]

/-- Zero Laurent coefficients on a radius force the actual circle restriction to vanish. -/
theorem circleTrace_zero_of_laurentCoeff_zero {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → ContinuousAt f z)
    (hc : ∀ k : ℤ, Nagata.W09.analyticLaurentCoeff r f k = 0) :
    ∀ t : AngularCircle, circleTrace r f t = 0 := by
  have hz : circleTraceMap r hr f hf = 0 := by
    apply continuous_circle_zero_of_fourier_zero
    intro k
    have h := hc k
    rw [analyticLaurentCoeff_eq_fourier hr] at h
    exact (mul_eq_zero.mp h).resolve_left (laurent_radius_factor_ne_zero hr k)
  intro t
  exact congrArg (fun g : C(AngularCircle, ℂ) => g t) hz

/-- Laurent uniqueness on C* via actual continuous restrictions and circle exhaustion. -/
theorem punctured_zero_of_all_laurentCoeff_zero (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → ContinuousAt f z)
    (hc : ∀ r : ℝ, 0 < r → ∀ k : ℤ, Nagata.W09.analyticLaurentCoeff r f k = 0) :
    ∀ z : ℂ, z ≠ 0 → f z = 0 := by
  apply punctured_eq_zero_of_circleTrace_zero
  intro r hr
  exact circleTrace_zero_of_laurentCoeff_zero hr f hf (hc r hr)

end Nagata.W01

end

/-! Genuine Laurent uniqueness and injective extraction for actual holomorphic
multiplier sections on C*. Radius invariance and continuous Fourier reconstruction
are explicit imported lemmas; no injectivity field or formal-series substitute occurs. -/
namespace Nagata.W01

theorem punctured_zero_of_radius_one_laurentCoeff_zero (f : ℂ → ℂ)
    (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (hc : ∀ k : ℤ, Nagata.W09.analyticLaurentCoeff 1 f k = 0) :
    ∀ z : ℂ, z ≠ 0 → f z = 0 := by
  apply punctured_zero_of_all_laurentCoeff_zero f (fun z hz => (hf z hz).continuousAt)
  intro r hr k
  rw [Nagata.W09.analyticLaurentCoeff_radius_independent hr zero_lt_one hf k]
  exact hc k

/-- Actual extraction at radius one is injective on genuine holomorphic sections. -/
theorem laurentCoefficientMap_injective (τ : ℂ) (n : ℤ) (γ : ℂ) :
    Function.Injective (Nagata.W09.laurentCoefficientMap τ n γ) := by
  intro f g hfg
  have hzero : Nagata.W09.laurentCoefficientMap τ n γ (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  have hz := punctured_zero_of_radius_one_laurentCoeff_zero (f - g).val
    (f - g).property.2.1 (fun k => congrFun hzero k)
  apply Nagata.W08.automorphicSections_ext
  intro z hzne
  have h := hz z hzne
  change f.val z - g.val z = 0 at h
  exact sub_eq_zero.mp h

end Nagata.W01

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionDimensions
attribute [-simp] _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Dimensions and lower-endpoint theta bases of section spaces
-/

section

/-! Exact positive-degree dimensions for genuine automorphic sections with
arbitrary nonzero multipliers, via the proved theta coefficient basis. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W08 Nagata.W09

/-- Arbitrary nonzero multipliers admit the actual positive-degree theta basis.
Only injectivity of the genuine circle coefficient map remains an explicit input. -/
theorem positiveSectionBasis_exists {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Nonempty (Basis (Fin n.toNat) ℂ (automorphicSections (τ : ℂ) n γ)) := by
  obtain ⟨σ, x₀, ε, heps, hgamma, _, hU⟩ :=
    Nagata.W02.exists_normalized_multiplier_frame (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn) hτ hτone hγ
  have heps0 : ε ≠ 0 := by intro hz; simp [hz] at heps
  let b := centeredThetaSectionBasis n hn σ x₀ heps0 heps hτ hτone (hC _ _) hU
  have hc : Fintype.card (thetaIndices (σ - x₀ * (n : ℝ)) n) = n.toNat := by
    rw [Fintype.card_coe, card_thetaIndices]
  let e : thetaIndices (σ - x₀ * (n : ℝ)) n ≃ Fin n.toNat :=
    (Fintype.equivFin _).trans (finCongr hc)
  let E : automorphicSections (τ : ℂ) n (ε * ((τ ^ σ : ℝ) : ℂ)) ≃ₗ[ℂ]
      automorphicSections (τ : ℂ) n γ := LinearEquiv.ofEq _ _ (by rw [hgamma])
  exact ⟨(b.map E).reindex e⟩

def positiveSectionBasisFin {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Basis (Fin n.toNat) ℂ (automorphicSections (τ : ℂ) n γ) :=
  Classical.choice (positiveSectionBasis_exists hτ hτone hC hn hγ)

theorem positiveSection_finrank {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Module.finrank ℂ (automorphicSections (τ : ℂ) n γ) = n.toNat := by
  rw [Module.finrank_eq_card_basis (positiveSectionBasisFin hτ hτone hC hn hγ), Fintype.card_fin]

end Nagata.Workers.W10

end
end

section

/-! The source-compatible form of the genuine centered theta basis, parameterized
by the literal lower endpoint U. Only actual Laurent injectivity remains explicit. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W07 Nagata.W08 Nagata.W09

def thetaLowerIndexEquiv (U x₀ : ℝ) (n : ℤ) :
    thetaIndices ((U + x₀ * (n : ℝ)) - x₀ * (n : ℝ)) n ≃ thetaIndices U n :=
  Equiv.subtypeEquivRight (fun K => by rw [add_sub_cancel_right])

def thetaSectionBasisAtLower (n : ℤ) (hn : 0 < n) (U x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) (hunit : ‖ε‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : Function.Injective (laurentCoefficientMap (τ : ℂ) n
      (ε * ((τ ^ (U + x₀ * (n : ℝ)) : ℝ) : ℂ))))
    (hU : U ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Basis (thetaIndices U n) ℂ
      (automorphicSections (τ : ℂ) n (ε * ((τ ^ (U + x₀ * (n : ℝ)) : ℝ) : ℂ))) :=
  (centeredThetaSectionBasis n hn (U + x₀ * (n : ℝ)) x₀ hε hunit hτ hτone hC
    (by simpa only [add_sub_cancel_right] using hU)).reindex (thetaLowerIndexEquiv U x₀ n)

@[simp] theorem thetaSectionBasisAtLower_apply (n : ℤ) (hn : 0 < n) (U x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) (hunit : ‖ε‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : Function.Injective (laurentCoefficientMap (τ : ℂ) n
      (ε * ((τ ^ (U + x₀ * (n : ℝ)) : ℝ) : ℂ))))
    (hU : U ∉ Set.range (Int.cast : ℤ → ℝ)) (K : thetaIndices U n) :
    thetaSectionBasisAtLower n hn U x₀ hε hunit hτ hτone hC hU K =
      normalizedSourceThetaSection n K.val hn (U + x₀ * (n : ℝ)) x₀ hε hτ hτone := by
  simp only [thetaSectionBasisAtLower, Basis.reindex_apply, centeredThetaSectionBasis_apply]
  rfl

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Parameterized coefficient blocks, their bases, evaluation, and interpolation
-/

section

/-! Exact multiplier identities in the manuscript's fixed covering-space frames.
These are equalities of the displayed complex scalars, without replacing bundles
by other isomorphic multiplier presentations. -/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents

/-- Positive real powers embedded into the actual complex multiplier field. -/
abbrev tauPower (τ s : ℝ) : ℂ := ((τ ^ s : ℝ) : ℂ)

theorem tauPower_add {τ : ℝ} (hτ : 0 < τ) (s t : ℝ) :
    tauPower τ (s + t) = tauPower τ s * tauPower τ t := by
  simp only [tauPower, Real.rpow_add hτ, Complex.ofReal_mul]

theorem tauPower_zpow {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (k : ℤ) :
    tauPower τ s ^ k = tauPower τ ((k : ℝ) * s) := by
  simp only [tauPower, ← Complex.ofReal_zpow, ← Real.rpow_mul_intCast hτ.le]
  rw [mul_comm]

theorem tauPower_div {τ : ℝ} (hτ : 0 < τ) (s t : ℝ) :
    tauPower τ s / tauPower τ t = tauPower τ (s - t) := by
  simp only [tauPower, Real.rpow_sub hτ, Complex.ofReal_div]

/-- The displayed multiplier of A is exactly minus tau to rho. -/
theorem normalMinusMarkedMultiplier_source {τ : ℝ} (hτ : 0 < τ) (s ρ : ℝ) :
    normalMinusMarkedMultiplier (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) =
      -tauPower τ ρ := by
  unfold normalMinusMarkedMultiplier
  have hp : tauPower τ ((s + ρ) / 3) ^ (3 : ℕ) = tauPower τ (s + ρ) := by
    have h := tauPower_zpow hτ ((s + ρ) / 3) (3 : ℤ)
    norm_num at h
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    ring
  rw [hp, div_neg, tauPower_div hτ]
  congr 2
  ring

/-- Literal low-branch multiplier and exponent, including its sign character. -/
theorem firstSourceMultiplier {τ : ℝ} (hτ : 0 < τ) (s ρ : ℝ) (d m j : ℤ) :
    tauPower τ ((s + ρ) / 3) ^ (d - 3 * m) *
      normalMinusMarkedMultiplier (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) ^ (m - j) =
    (-1 : ℂ) ^ (m - j) *
      tauPower τ (((d - 3 * m : ℤ) : ℝ) * ((s + ρ) / 3) + ((m - j : ℤ) : ℝ) * ρ) := by
  rw [normalMinusMarkedMultiplier_source hτ, tauPower_zpow hτ]
  rw [show -tauPower τ ρ = (-1 : ℂ) * tauPower τ ρ by ring, mul_zpow,
    tauPower_zpow hτ, tauPower_add hτ]
  ring

/-- The high-branch source multiplier has no sign character. -/
theorem secondSourceMultiplier {τ : ℝ} (hτ : 0 < τ) (s ρ : ℝ) (d j : ℤ) :
    tauPower τ ((s + ρ) / 3) ^ (d - 3 * j) =
      tauPower τ (((d - 3 * j : ℤ) : ℝ) * ((s + ρ) / 3)) :=
  tauPower_zpow hτ _ _

theorem firstSourceEndpoint (s ρ Δ x₀ : ℝ) (d m j : ℤ) (hs : s = 9 * x₀ - Δ) :
    (((d - 3 * m : ℤ) : ℝ) * ((s + ρ) / 3) + ((m - j : ℤ) : ℝ) * ρ) -
      x₀ * (commonDegree d m : ℝ) = firstLower d m j ρ Δ := by
  simpa only [commonDegree, firstLower, Int.cast_mul, Int.cast_sub, Int.cast_ofNat] using
    Nagata.BundleArithmetic.first_interval_parameter (d : ℝ) (m : ℝ) (j : ℝ) s ρ Δ x₀ hs

theorem secondSourceEndpoint (s ρ Δ x₀ : ℝ) (d j : ℤ) (hs : s = 9 * x₀ - Δ) :
    (((d - 3 * j : ℤ) : ℝ) * ((s + ρ) / 3)) -
      x₀ * (sourceDegree d j : ℝ) = secondLower d j ρ Δ := by
  simpa only [sourceDegree, secondLower, Int.cast_mul, Int.cast_sub, Int.cast_ofNat] using
    Nagata.BundleArithmetic.second_interval_parameter (d : ℝ) (j : ℝ) s ρ Δ x₀ hs

end Nagata.Workers.W10

end
end

section

/-! Exact genuine source block identifications for the fixed manuscript
multipliers and centered theta parameters. -/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents Nagata.W08

/-- Low blocks use the exact centered theta multiplier, including the sign. -/
def firstSourceThetaEquiv {τ : ℝ} (hτ : 0 < τ) (s ρ Δ x₀ : ℝ)
    (d m j : ℤ) (hs : s = 9 * x₀ - Δ) (hj : j ≤ m) :
    sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d m j ≃ₗ[ℂ]
    automorphicSections (τ : ℂ) (commonDegree d m)
      ((-1 : ℂ) ^ (m - j) * tauPower τ (firstLower d m j ρ Δ + x₀ * (commonDegree d m : ℝ))) :=
  LinearEquiv.ofEq _ _ (by
    simp only [sourceBlock, ite_eq_left hj]
    rw [firstSourceMultiplier hτ]
    have he : (((d - 3 * m : ℤ) : ℝ) * ((s + ρ) / 3) + ((m - j : ℤ) : ℝ) * ρ) =
        firstLower d m j ρ Δ + x₀ * (commonDegree d m : ℝ) := by
      have h := firstSourceEndpoint s ρ Δ x₀ d m j hs
      linarith
    rw [he]
    rfl)

/-- Positive high blocks have the exact centered theta multiplier with epsilon1. -/
def secondSourceThetaEquiv {τ : ℝ} (hτ : 0 < τ) (s ρ Δ x₀ : ℝ)
    (d m j : ℤ) (hs : s = 9 * x₀ - Δ) (hj : m < j) :
    sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d m j ≃ₗ[ℂ]
    automorphicSections (τ : ℂ) (sourceDegree d j)
      ((1 : ℂ) * tauPower τ (secondLower d j ρ Δ + x₀ * (sourceDegree d j : ℝ))) :=
  LinearEquiv.ofEq _ _ (by
    simp only [sourceBlock, ite_eq_right (not_le.mpr hj), one_mul]
    rw [secondSourceMultiplier hτ]
    congr 1
    congr 1
    have he := secondSourceEndpoint s ρ Δ x₀ d j hs
    linarith)

/-- The literal degree-zero tip is exactly the genuine constant section space. -/
def zeroSourceThetaEquiv (τ s ρ : ℝ) (d m j : ℤ) (hj : m < j) (hz : d - 3 * j = 0) :
    sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d m j ≃ₗ[ℂ]
      automorphicSections (τ : ℂ) 0 1 :=
  LinearEquiv.ofEq _ _ (by
    simp only [sourceBlock, ite_eq_right (not_le.mpr hj), hz, mul_zero, zpow_zero])

end Nagata.Workers.W10

end
end

section

/-! The final algebraic assembly layer for actual independently constructed
source bases. Applications must supply the actual proved theta bases. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents

variable (τ γL γP : ℂ) (d : ℤ) (m : ℕ) (a Δ : ℝ) (P : ℂ → ℂ)
  (hd : 3 * (m : ℤ) < d)
  (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
  (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
  (b : ∀ j : Fin ((d / 3).toNat + 1),
    Basis (ColumnFiber d (m : ℤ) a Δ (j.val : ℤ)) ℂ
      (sourceBlock τ γL γP d (m : ℤ) (j.val : ℤ)))

def polynomialBasisFromSourceBases :
    Basis (Column d (m : ℤ) a Δ) ℂ (polynomialSections τ γL γP d (m : ℤ) P) :=
  literalPolynomialBasis τ γL γP d (m : ℤ) a Δ P (Int.natCast_nonneg m) hd hP hPfin
    (fun j => (b j).equivFun.toLinearMap) (fun j => (b j).equivFun.injective) (fun j K => b j K)
    (fun j K => by ext L; simp [Basis.equivFun_self, Pi.single_apply, eq_comm])

end Nagata.Workers.W10

end
end

section

/-! The actual literal degree-zero source block has its constant-one basis,
without any Laurent injectivity assumption. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents

def zeroSourceBlockBasis {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (s ρ Δ : ℝ) (d m j : ℤ) (hj : m < j) (hz : d - 3 * j = 0) :
    Basis (ColumnFiber d m ρ Δ j) ℂ
      (sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d m j) :=
  ((Nagata.W19.degreeZeroConstantBasis.{0} hτ hτone).map
    (zeroSourceThetaEquiv τ s ρ d m j hj hz).symm).reindex
    (zeroColumnFiberEquiv.{1} d m j ρ Δ hj hz).symm

@[simp] theorem zeroSourceBlockBasis_apply {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (s ρ Δ : ℝ) (d m j : ℤ) (hj : m < j) (hz : d - 3 * j = 0)
    (K : ColumnFiber d m ρ Δ j) (z : ℂ) (hz0 : z ≠ 0) :
    (zeroSourceBlockBasis hτ hτone s ρ Δ d m j hj hz K).val z = 1 := by
  simp only [zeroSourceBlockBasis, Basis.reindex_apply, Basis.map_apply, Equiv.symm_symm]
  change (Nagata.W19.degreeZeroConstantBasis.{0} hτ hτone
    (zeroColumnFiberEquiv.{1} d m j ρ Δ hj hz K)).val z = 1
  rw [Nagata.W19.degreeZeroConstantBasis_apply]
  exact normalizedConstantSection_apply _ _ _ hz0

end Nagata.Workers.W10

end
end

section

/-! Actual positive source block bases in the manuscript's exact multiplier
frames. All scalar and interval identifications are proved. The sole analytic
completeness input is injectivity of the genuine circle coefficient map. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents Nagata.W08 Nagata.W09

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
  (s ρ Δ x₀ : ℝ) (d m j : ℤ) (hs : s = 9 * x₀ - Δ)

def firstSourceBlockBasis (hd : 3 * m < d) (hj0 : 0 ≤ j) (hj : j ≤ m)
    (hU : firstLower d m j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Basis (ColumnFiber d m ρ Δ j) ℂ
      (sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d m j) :=
  ((thetaSectionBasisAtLower (commonDegree d m) (by unfold commonDegree; omega)
    (firstLower d m j ρ Δ) x₀ (zpow_ne_zero _ (by norm_num)) (by simp) hτ hτone
    (hC _ _) hU).map (firstSourceThetaEquiv hτ s ρ Δ x₀ d m j hs hj).symm).reindex
    (firstColumnFiberEquiv d m j ρ Δ hj0 hj hU).symm

def positiveSourceBlockBasis (hj : m < j) (hjd : j ≤ d / 3) (hn : 0 < d - 3 * j)
    (hU : secondLower d j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Basis (ColumnFiber d m ρ Δ j) ℂ
      (sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d m j) :=
  ((thetaSectionBasisAtLower (sourceDegree d j) (by unfold sourceDegree; omega)
    (secondLower d j ρ Δ) x₀ one_ne_zero (by simp) hτ hτone
    (hC _ _) hU).map (secondSourceThetaEquiv hτ s ρ Δ x₀ d m j hs hj).symm).reindex
    (positiveColumnFiberEquiv d m j ρ Δ hj hjd hn hU).symm

end Nagata.Workers.W10

end
end

section

/-! Assembly of every actual source block, including the constant tip. The sole
external analytic input is the genuine Laurent coefficient injectivity theorem. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents Nagata.W09

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
  (s ρ Δ x₀ : ℝ) (d : ℤ) (m : ℕ) (hs : s = 9 * x₀ - Δ)
  (hd : 3 * (m : ℤ) < d)
  (hUfirst : ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
    firstLower d (m : ℤ) j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))
  (hUsecond : ∀ j : ℤ, (m : ℤ) < j → j ≤ d / 3 → 0 < d - 3 * j →
    secondLower d j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))

def allSourceBlockBases (j : Fin ((d / 3).toNat + 1)) :
    Basis (ColumnFiber d (m : ℤ) ρ Δ (j.val : ℤ)) ℂ
      (sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d (m : ℤ) (j.val : ℤ)) := by
  have hj0 : 0 ≤ (j.val : ℤ) := Int.natCast_nonneg _
  have hjd : (j.val : ℤ) ≤ d / 3 := by omega
  by_cases hj : (j.val : ℤ) ≤ (m : ℤ)
  · exact firstSourceBlockBasis hτ hτone hC s ρ Δ x₀ d (m : ℤ) (j.val : ℤ) hs hd hj0 hj
      (hUfirst _ hj0 hj)
  · have hmj : (m : ℤ) < (j.val : ℤ) := lt_of_not_ge hj
    by_cases hn : 0 < d - 3 * (j.val : ℤ)
    · exact positiveSourceBlockBasis hτ hτone hC s ρ Δ x₀ d (m : ℤ) (j.val : ℤ) hs hmj hjd hn
        (hUsecond _ hmj hjd hn)
    · exact zeroSourceBlockBasis hτ hτone s ρ Δ d (m : ℤ) (j.val : ℤ) hmj (by omega)

end Nagata.Workers.W10

end
end

section

/-! Unconditional genuine source-block bases, with the manuscript's exact finite
index set and local scalar expressions. No Laurent completeness input remains. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (s ρ Δ x₀ : ℝ) (d : ℤ) (m : ℕ) (hs : s = 9 * x₀ - Δ)
  (hd : 3 * (m : ℤ) < d)
  (hUfirst : ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
    firstLower d (m : ℤ) j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))
  (hUsecond : ∀ j : ℤ, (m : ℤ) < j → j ≤ d / 3 → 0 < d - 3 * j →
    secondLower d j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))

def actualSourceBlockBases (j : Fin ((d / 3).toNat + 1)) :
    Basis (ColumnFiber d (m : ℤ) ρ Δ (j.val : ℤ)) ℂ
      (sourceBlock (τ : ℂ) (tauPower τ ((s + ρ) / 3)) (-tauPower τ s) d (m : ℤ) (j.val : ℤ)) :=
  allSourceBlockBases hτ hτone (Nagata.W01.laurentCoefficientMap_injective (τ : ℂ))
    s ρ Δ x₀ d m hs hd hUfirst hUsecond j

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Linear forms, projective minors, and coordinate line ideals
-/

section

/-! A genuine homogeneous degree-one polynomial defines its actual linear
functional; nonzero equations yield nonzero functionals. -/
noncomputable section
namespace Nagata.Workers.W14
open scoped BigOperators

 def homogeneousLinearMap {K : Type*} [Field K] (L : MvPolynomial (Fin 3) K) :
    (Fin 3 → K) →ₗ[K] K :=
  ∑ i : Fin 3, L.coeff (Finsupp.single i 1) • LinearMap.proj i

end Nagata.Workers.W14

end
end

section

/-! The actual ideal of the coordinate line X₂=0, with its binary polynomial
restriction and homogeneous degree preserved. -/
noncomputable section
namespace Nagata.Workers.W14

 def coordinateLineRestriction : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0,MvPolynomial.X 1,0]

 def polynomialInLastCoordinate : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ]
    Polynomial (MvPolynomial (Fin 2) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 3) 2)).trans
    (MvPolynomial.finSuccEquiv ℂ 2)

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Rows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer and complex rows, slices, and exponent interpolation; Ordered integer rows of finite sets
-/

section

namespace Nagata.W29

def rowPositions (S : Finset (ℤ × ℤ)) (K : ℤ) : Finset ℤ :=
  (S.image Prod.fst).filter fun j => (j, K) ∈ S

def rowHeights (S : Finset (ℤ × ℤ)) : Finset ℤ := S.image Prod.snd

def largeRows (S : Finset (ℤ × ℤ)) (t : ℕ) : Finset ℤ :=
  (rowHeights S).filter fun K => t ≤ (rowPositions S K).card

@[simp] theorem mem_rowPositions (S : Finset (ℤ × ℤ)) (j K : ℤ) :
    j ∈ rowPositions S K ↔ (j, K) ∈ S := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(j, K), h, rfl⟩, h⟩

/-- Positive threshold rows automatically have a represented height. This
identifies the finite filter with the manuscript's quantification over all ℤ. -/
@[simp] theorem mem_largeRows (S : Finset (ℤ × ℤ)) (t : ℕ) (ht : 1 ≤ t)
    (K : ℤ) : K ∈ largeRows S t ↔ t ≤ (rowPositions S K).card := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hn : (rowPositions S K).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr
      ⟨(j, K), (mem_rowPositions S j K).mp hj, rfl⟩, h⟩

end Nagata.W29

end

section

/-! The integer-to-complex bridge preserves the actual finite row cardinalities.
This makes the integer-row estimates applicable to complex polynomial interpolation. -/
noncomputable section
namespace Nagata.W29

/-- Coordinatewise standard inclusion ℤ² → ℂ². -/
def complexPoint (p : ℤ × ℤ) : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))

def complexSet (S : Finset (ℤ × ℤ)) : Finset (ℂ × ℂ) := by
  classical
  exact S.image complexPoint

theorem complexPoint_injective : Function.Injective complexPoint := by
  intro p q hpq
  apply Prod.ext
  · have h := congrArg Prod.fst hpq
    change (p.1 : ℂ) = (q.1 : ℂ) at h
    exact_mod_cast h
  · have h := congrArg Prod.snd hpq
    change (p.2 : ℂ) = (q.2 : ℂ) at h
    exact_mod_cast h

/-- Actual exponent columns and their complex-image columns are equivalent. -/
def complexColumnEquiv (S : Finset (ℤ × ℤ)) : S ≃ complexSet S := by
  classical
  let f : S → complexSet S := fun p =>
    ⟨complexPoint p.val, Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    apply Subtype.ext
    exact complexPoint_injective (congrArg Subtype.val hpq)
  · intro z
    obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨p, hp⟩, Subtype.ext hpz⟩

@[simp] theorem complexColumnEquiv_val (S : Finset (ℤ × ℤ)) (p : S) :
    (complexColumnEquiv S p).val = complexPoint p.val := rfl

end Nagata.W29

end
end

section

/-! Conversion from the source point exponents x_i to the actual scalar-product
arguments a_i=x₀−x_i, with x₀=1/2. -/
namespace Nagata.W29
open scoped BigOperators

/-- The exponents in Θ(τ^(x₀−x_i)e^x), not the point exponents x_i themselves. -/
noncomputable def sourceOffsets (x : Fin 9 → ℝ) : Fin 9 → ℝ := fun i => 1 / 2 - x i

end Nagata.W29

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ExponentMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Exponent evaluation matrices, row spans, and rank
-/

section

/-! The actual finite limiting matrix and its column reindexing. The matrix
entries and both finite index sets are the manuscript's literal constructions. -/

noncomputable section
namespace Nagata.Workers.W12
open Nagata.FiniteExponents Nagata.Workers.W30

/-- Literal matrix in `eq:limiting-matrix`: row `(ell,b)`, column `(j,K)`,
entry `K^ell*j^b`.  Both index types are the finite source constructions. -/
def B0 (d : ℤ) (q m : ℕ) (a delta : ℝ) :
    Matrix (JetIndex q m) (Column d (m : ℤ) a delta) ℂ :=
  fun row col => (col.val.2 : ℂ) ^ row.2.val * (col.val.1 : ℂ) ^ row.1.val

@[simp] theorem B0_apply (d : ℤ) (q m : ℕ) (a delta : ℝ)
    (row : JetIndex q m) (col : Column d (m : ℤ) a delta) :
    B0 d q m a delta row col =
      (col.val.2 : ℂ) ^ (jetIndexPair row).1 *
        (col.val.1 : ℂ) ^ (jetIndexPair row).2 := rfl

/-- Inclusion of a genuine exponent column into the coordinatewise complex image. -/
def columnToComplex (d m : ℤ) (a delta : ℝ) (col : Column d m a delta) :
    Nagata.W29.complexSet (exponentSet d m a delta) := by
  classical
  exact ⟨Nagata.W29.complexPoint col.val,
    Finset.mem_image.mpr ⟨col.val, col.property, rfl⟩⟩

/-- Standard complex inclusion gives a bijection, not a quotient losing columns. -/
theorem columnToComplex_bijective (d m : ℤ) (a delta : ℝ) :
    Function.Bijective (columnToComplex d m a delta) := by
  classical
  constructor
  · intro c c' h
    apply Subtype.ext
    apply Nagata.W29.complexPoint_injective
    exact congrArg Subtype.val h
  · intro z
    obtain ⟨p, hp, hz⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨p, hp⟩, Subtype.ext hz⟩

/-- Explicit equivalence between the genuine integer columns and interpolation's
complex finite set. Its map is the ordinary ℤ²→ℂ² inclusion. -/
def columnComplexEquiv (d m : ℤ) (a delta : ℝ) :
    Column d m a delta ≃ Nagata.W29.complexSet (exponentSet d m a delta) :=
  Equiv.ofBijective (columnToComplex d m a delta)
    (columnToComplex_bijective d m a delta)

@[simp] theorem columnComplexEquiv_val (d m : ℤ) (a delta : ℝ)
    (col : Column d m a delta) :
    (columnComplexEquiv d m a delta col).val = Nagata.W29.complexPoint col.val := rfl

end Nagata.Workers.W12

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_JetGerms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local holomorphic jets and finite jet noncancellation
-/

section

/-!
# Actual mixed derivatives of separated local scalar expressions
-/

noncomputable section
open Filter Topology

namespace Nagata.Workers.W11

open Nagata.Workers.W12 Nagata.Workers.W30 Nagata.FiniteExponents

/-- First take `b` derivatives in `y`, then `ell` derivatives in `x`, at the
origin, exactly as in the source's jet rows. -/
def mixedJetAtZero (F : ℂ → ℂ → ℂ) (ell b : ℕ) : ℂ :=
  iteratedDeriv ell (fun x => iteratedDeriv b (F x) 0) 0

/-- Genuine mixed-derivative matrix on the source's fixed row and column types. -/
def separatedJetMatrix (d : ℤ) (q m : ℕ) (a delta : ℝ)
    (coeff : Column d (m : ℤ) a delta → ℂ → ℂ) :
    Matrix (JetIndex q m) (Column d (m : ℤ) a delta) ℂ :=
  fun row col => mixedJetAtZero
    (fun x y => coeff col x * Complex.exp ((col.val.1 : ℂ) * y))
    row.2.val row.1.val

end Nagata.Workers.W11

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaLimits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Marked theta products and scalar-basis degeneration
-/

section

/-! Degeneration of the actual theta product in the common logarithmic chart. -/
noncomputable section
open Filter Topology

namespace Nagata.W22
open Nagata.W21

/-- One half of the theta product, after substituting a shrinking center. -/
def scaledThetaPositive (a : ℝ) (δ : ℂ) (τ : ℝ) (x : ℂ) : ℂ :=
  thetaPositive (τ : ℂ) (((τ ^ a : ℝ) : ℂ) * Complex.exp (δ * x))

/-- The actual theta product evaluated at the shrinking center. -/
def shiftedThetaProduct (a : ℝ) (τ : ℝ) (x : ℂ) : ℂ :=
  thetaProduct (τ : ℂ) (((τ ^ a : ℝ) : ℂ) * Complex.exp x)

end Nagata.W22

end
end

section

/-! The actual nine-mark product, its powers, and the positive-degree second
basis block. All convergence assumptions are proved for these explicit functions. -/
noncomputable section
open Filter Topology

namespace Nagata.W22

/-- The product `Π` in the local covering frame, with offsets `aᵢ=x₀−xᵢ`. -/
def markedPi (a : Fin 9 → ℝ) (τ : ℝ) (x : ℂ) : ℂ :=
  ∏ i : Fin 9, shiftedThetaProduct (a i) τ x

end Nagata.W22

end
end

section

/-! Exact moving-center evaluation of the genuine nine-mark section. -/
noncomputable section
namespace Nagata.W22

/-- The actual nine-mark multiplier section for ray lifts `τ^ξᵢ`. -/
def rayMarkedSection {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (ξ : Fin 9 → ℝ) :=
  Nagata.W08.markedThetaSection
    (τ := (τ : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone)
    (Complex.ofReal_ne_zero.mpr hτ.ne')
    (fun i => ((τ ^ ξ i : ℝ) : ℂ))
    (fun i => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ (ξ i)).ne')

end Nagata.W22

end
end

section

noncomputable section
open Filter Topology
namespace Nagata.W22

/-- The exact second-branch scalar coefficient. -/
def multipliedThetaCoefficient (marks : Fin 9 → ℝ) (n a K : ℝ) (ε : ℂ)
    (e : ℕ) (τ : ℝ) (x : ℂ) : ℂ :=
  markedPi marks τ x ^ e * normalizedThetaSeries n a K ε τ x

end Nagata.W22

end
end

section

noncomputable section
open Filter Topology

namespace Nagata.W22
open Nagata.FiniteExponents

/-- Actual scalar expression of every basis column, retaining the degree-zero tip. -/
def basisCoefficient (d m : ℤ) (ρ Δ : ℝ) (marks : Fin 9 → ℝ)
    (τ : ℝ) (col : Column d m ρ Δ) : ℂ → ℂ :=
  let j := col.val.1
  let K := col.val.2
  if j ≤ m then
    normalizedThetaSeries (commonDegree d m : ℝ)
      ((K : ℝ) - firstLower d m j ρ Δ) (K : ℝ) ((-1 : ℂ) ^ (m - j)) τ
  else if 0 < d - 3 * j then
    multipliedThetaCoefficient marks (sourceDegree d j : ℝ)
      ((K : ℝ) - secondLower d j ρ Δ) (K : ℝ) 1 (Int.toNat (j - m)) τ
  else
    fun x => markedPi marks τ x ^ Int.toNat (j - m)

end Nagata.W22

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Theta jet matrices and their basis data
-/

section

noncomputable section
open Filter Topology
namespace Nagata.Workers.W11
open Nagata.Workers.W12 Nagata.Workers.W30 Nagata.FiniteExponents

/-- The actual mixed-derivative matrix of all three scalar coefficient branches.
The `marks` are offsets `aᵢ = x₀ - xᵢ` in `(0,1)`, as in §03's product limit;
they are not the original point exponents `xᵢ`. -/
def thetaJetMatrix (d : ℤ) (q m : ℕ) (a delta : ℝ)
    (marks : Fin 9 → ℝ) (τ : ℝ) :
    Matrix (JetIndex q m) (Column d (m : ℤ) a delta) ℂ :=
  separatedJetMatrix d q m a delta
    (Nagata.W22.basisCoefficient d (m : ℤ) a delta marks τ)

end Nagata.Workers.W11

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_DividedFamilies
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Divided analytic families, moving centres, and specialization jets; Local graph representation of inverse normal charts
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

/-- Actual argument of the inverse normal chart in parameter and fiber variables. -/
def normalFamilyArgument (z : ℂ × ComplexPlane) : ComplexPlane := (z.2.1, z.1 * z.2.2)

/-- Finite divided normal family; every exponent is a natural number, so the
formula defines an actual function at the central parameter zero. -/
def dividedAnalyticFamily (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → MvPolynomial (Fin 2) ℂ) (u : ℕ) (κ : ComplexPlane → ComplexPlane)
    (z : ℂ × ComplexPlane) : ℂ :=
  ∑ α ∈ I, z.1 ^ (α + j α - u) * z.2.2 ^ j α *
    planePolynomialEval (R α) (κ (normalFamilyArgument z))

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- The actual divided normal coordinate, extended at zero by the derivative. -/
def dividedNormalCoordinate (G : ComplexPlane → ℂ) (L : ComplexPlane →L[ℂ] ℂ)
    (p V : ComplexPlane) : ℂ → ℂ :=
  Function.update (fun s : ℂ => s⁻¹ * G (p + s • V)) 0 (L V)

/-- Actual center in the rescaled normal chart for an affine moving point. -/
def dividedNormalCenter (G : ComplexPlane → ℂ) (L : ComplexPlane →L[ℂ] ℂ)
    (p V : ComplexPlane) (s : ℂ) : ComplexPlane :=
  ((p + s • V).1, dividedNormalCoordinate G L p V s)

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The actual polynomial in the original affine plane at fixed parameter s,
with its finite G-adic coefficient decomposition made explicit. -/
def factoredPlaneFamily (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → MvPolynomial (Fin 2) ℂ) (G : MvPolynomial (Fin 2) ℂ)
    (s : ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ α ∈ I, MvPolynomial.C (s ^ α) * (G ^ j α * R α)

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicEvaluation
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
attribute [-simp] _root_.OAI.Nagata.W08.markedThetaSection_apply _root_.OAI.Nagata.W08.quotientSectionOfAutomorphic_apply _root_.OAI.Nagata.W08.thetaProductSection_apply _root_.OAI.Nagata.W08.thetaProductSection_at_mark _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.W09.normalizedSourceThetaSection_apply _root_.OAI.Nagata.W19.degreeZeroConstantBasis_apply _root_.OAI.Nagata.Workers.W10.centeredThetaSectionBasis_apply _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply _root_.OAI.Nagata.Workers.W10.thetaSectionBasisAtLower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Evaluation of cubic theta sections
-/

section

/-!
# Evaluation and first jets on genuine multiplier sections
-/

noncomputable section

namespace Nagata.W07

open Nagata.W08

/-- Evaluation in the actual covering-space frame. -/
def sectionEval (τ : ℂ) (n : ℤ) (γ z : ℂ) :
    automorphicSections τ n γ →ₗ[ℂ] ℂ where
  toFun f := f.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sectionEval_apply (τ : ℂ) (n : ℤ) (γ z : ℂ)
    (f : automorphicSections τ n γ) : sectionEval τ n γ z f = f.val z := rfl

/-- Actual complex derivative at a point of the punctured plane. -/
def sectionDeriv (τ : ℂ) (n : ℤ) (γ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    automorphicSections τ n γ →ₗ[ℂ] ℂ where
  toFun f := deriv f.val z
  map_add' f g := deriv_add (f.property.2.1 z hz) (g.property.2.1 z hz)
  map_smul' c f := deriv_const_mul c (f.property.2.1 z hz)

@[simp] theorem sectionDeriv_apply (τ : ℂ) (n : ℤ) (γ : ℂ) {z : ℂ}
    (hz : z ≠ 0) (f : automorphicSections τ n γ) :
    sectionDeriv τ n γ hz f = deriv f.val z := rfl

/-- Values at two specified covering points. -/
def sectionTwoEval (τ : ℂ) (n : ℤ) (γ z w : ℂ) :
    automorphicSections τ n γ →ₗ[ℂ] ℂ × ℂ :=
  (sectionEval τ n γ z).prod (sectionEval τ n γ w)

@[simp] theorem mem_sectionEval_ker (τ : ℂ) (n : ℤ) (γ z : ℂ)
    (f : automorphicSections τ n γ) :
    f ∈ LinearMap.ker (sectionEval τ n γ z) ↔ f.val z = 0 := Iff.rfl

@[simp] theorem mem_sectionTwoEval_ker (τ : ℂ) (n : ℤ) (γ z w : ℂ)
    (f : automorphicSections τ n γ) :
    f ∈ LinearMap.ker (sectionTwoEval τ n γ z w) ↔ f.val z = 0 ∧ f.val w = 0 := by
  change (f.val z, f.val w) = (0, 0) ↔ _
  simp only [Prod.mk.injEq]

/-- Rank-nullity gives surjectivity when the actual kernel has the expected codimension. -/
theorem linearMap_surjective_of_kernel_codimension
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (L : V →ₗ[ℂ] W)
    (hdim : Module.finrank ℂ (LinearMap.ker L) + Module.finrank ℂ W =
      Module.finrank ℂ V) : Function.Surjective L := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hr := L.finrank_range_add_finrank_ker
  omega

/-- Dimension three and a two-dimensional vanishing kernel exclude a base point. -/
theorem cubic_eval_surjective (τ γ z : ℂ)
    (h3 : Module.finrank ℂ (automorphicSections τ 3 γ) = 3)
    (hker : Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2) :
    Function.Surjective (sectionEval τ 3 γ z) := by
  let : FiniteDimensional ℂ (automorphicSections τ 3 γ) :=
    FiniteDimensional.of_finrank_pos (by omega)
  apply linearMap_surjective_of_kernel_codimension
  simp [h3, hker]

theorem cubic_exists_section_eval_one (τ γ z : ℂ)
    (h3 : Module.finrank ℂ (automorphicSections τ 3 γ) = 3)
    (hker : Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2) :
    ∃ f : automorphicSections τ 3 γ, f.val z = 1 :=
  cubic_eval_surjective τ γ z h3 hker 1

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaEvaluation
attribute [-simp] _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.W09.normalizedSourceThetaSection_apply _root_.OAI.Nagata.W19.degreeZeroConstantBasis_apply _root_.OAI.Nagata.Workers.W10.centeredThetaSectionBasis_apply _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply _root_.OAI.Nagata.Workers.W10.thetaSectionBasisAtLower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Evaluation kernels and orbit jets of theta sections
-/

section

noncomputable section

namespace Nagata.W07

open Nagata.W08 Filter Topology

theorem section_zero_mul_iff {τ γ z : ℂ} {n : ℤ} (hγ : γ ≠ 0) (hz : z ≠ 0)
    (f : automorphicSections τ n γ) : f.val (τ * z) = 0 ↔ f.val z = 0 := by
  rw [f.property.2.2 z hz]
  simp only [mul_eq_zero, hγ, zpow_ne_zero _ hz, false_or]

/-- Invariance under one invertible generator implies invariance under all integer powers. -/
theorem invariant_zpow {G α : Type*} [CommGroup G] (τ : G) (F : G → α)
    (hstep : ∀ z, F (τ * z) = F z) (z : G) (k : ℤ) : F (τ ^ k * z) = F z := by
  have he : (fun k : ℤ => F (τ ^ k * z)) = (fun _ : ℤ => F z) := by
    apply Nagata.W08.biInfinite_unique (fun _ x => x)
    · intro _ _ _ h
      exact h
    · intro j
      rw [zpow_add, zpow_one, mul_comm (τ ^ j) τ, mul_assoc]
      exact hstep (τ ^ j * z)
    · intro _
      rfl
    · simp
  exact congrFun he k

theorem section_zero_orbit_iff {τ γ a : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (hγ : γ ≠ 0) (ha : a ≠ 0)
    (f : automorphicSections τ n γ) (k : ℤ) :
    f.val (τ ^ k * a) = 0 ↔ f.val a = 0 := by
  let τu : ℂˣ := Units.mk0 τ hτ
  let au : ℂˣ := Units.mk0 a ha
  have h := invariant_zpow τu (fun z : ℂˣ => f.val (z : ℂ) = 0)
    (fun z => propext (section_zero_mul_iff hγ z.ne_zero f)) au k
  simpa [τu, au] using Iff.of_eq h

/-- Order at least one means the ordinary value vanishes, including the zero section. -/
theorem section_order_one_iff {τ γ z : ℂ} {n : ℤ}
    (f : automorphicSections τ n γ) (hz : z ≠ 0) :
    (1 : ℕ∞) ≤ analyticOrderAt f.val z ↔ f.val z = 0 := by
  have h := natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (n := 1) (automorphicSection_analyticAt f hz)
  simpa using h

end Nagata.W07

end
end

section

noncomputable section

namespace Nagata.W07

open Nagata.W08 Nagata.CoefficientSpaces

/-- Multiplication by the actual marked theta section to its `k`th power. -/
def pointThetaMultiply {τ a : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0)
    (n : ℤ) (γ : ℂ) (k : ℕ) :
    automorphicSections τ (n - (k : ℤ)) (γ / (-a) ^ k) →ₗ[ℂ]
      automorphicSections τ n γ :=
  LinearMap.codRestrict (automorphicSections τ n γ)
    (multiplySection τ (γ / (-a) ^ k) (n - (k : ℤ))
      (thetaProductSection hτ hτ0 ha).val k) (by
    intro G
    change multiplyPower (thetaProductSection hτ hτ0 ha).val k G.val ∈
      automorphicSections τ n γ
    have h := multiplyPower_mem_sections (thetaProductSection hτ hτ0 ha).property G.property k
    have hdeg : n - (k : ℤ) + (k : ℤ) * 1 = n := by ring
    have hgam : (γ / (-a) ^ k) * (-a) ^ k = γ :=
      div_mul_cancel₀ γ (pow_ne_zero k (neg_ne_zero.mpr ha))
    simpa only [hdeg, hgam] using h)

@[simp] theorem pointThetaMultiply_apply {τ a : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (n : ℤ) (γ : ℂ) (k : ℕ)
    (G : automorphicSections τ (n - (k : ℤ)) (γ / (-a) ^ k)) (z : ℂ) :
    (pointThetaMultiply hτ hτ0 ha n γ k G).val z =
      (thetaProductSection hτ hτ0 ha).val z ^ k * G.val z := rfl

/-- The actual theta multiplier has finite zero order at every genuine point. -/
theorem pointTheta_order_ne_top {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    analyticOrderAt (thetaProductSection hτ hτ0 ha).val z ≠ ⊤ := by
  by_cases hP : (thetaProductSection hτ hτ0 ha).val z = 0
  · rw [(automorphicSection_analyticAt _ hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      hP (thetaProductSection_zero_has_nonzero_deriv hτ hτ0 ha hz hP)]
    simp
  · rw [(automorphicSection_analyticAt _ hz).analyticOrderAt_eq_zero.mpr hP]
    simp

theorem pointThetaMultiply_injective {τ a : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (n : ℤ) (γ : ℂ) (k : ℕ) :
    Function.Injective (pointThetaMultiply hτ hτ0 ha n γ k) := by
  have hinj := multiplySection_injective τ (γ / (-a) ^ k) (n - (k : ℤ))
    (thetaProductSection hτ hτ0 ha).val k
    (automorphicSection_analyticOnNhd _) (fun z hz => pointTheta_order_ne_top hτ hτ0 ha hz)
  intro f g hfg
  apply hinj
  exact congrArg Subtype.val hfg

/-- Dividing a section vanishing at the marked point by its genuine theta factor. -/
theorem pointThetaMultiply_range_eq_eval_kernel {τ a γ : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hγ : γ ≠ 0) (n : ℤ) :
    LinearMap.range (pointThetaMultiply hτ hτ0 ha n γ 1) =
      LinearMap.ker (sectionEval τ n γ a) := by
  ext f
  constructor
  · rintro ⟨G, rfl⟩
    change (thetaProductSection hτ hτ0 ha).val a ^ 1 * G.val a = 0
    simp
  · intro hf
    have hfa : f.val a = 0 := hf
    have hzero : ∀ z ≠ 0, (thetaProductSection hτ hτ0 ha).val z = 0 →
        deriv (thetaProductSection hτ hτ0 ha).val z ≠ 0 ∧
          (1 : ℕ∞) ≤ analyticOrderAt f.val z := by
      intro z hz hP
      refine ⟨thetaProductSection_zero_has_nonzero_deriv hτ hτ0 ha hz hP, ?_⟩
      apply (section_order_one_iff f hz).mpr
      obtain ⟨k, hk⟩ := (thetaProductSection_zero_iff hτ hτ0 ha hz).mp hP
      rw [hk, mul_comm a]
      exact (section_zero_orbit_iff hτ0 hγ ha f k).mpr hfa
    obtain ⟨G, hG⟩ : ∃ G : automorphicSections τ (n - (1 : ℤ)) (γ / (-a) ^ 1),
        ∀ z ≠ 0, f.val z = (thetaProductSection hτ hτ0 ha).val z ^ 1 * G.val z := by
      obtain ⟨G, hG⟩ := exists_holomorphic_quotient hτ0 (neg_ne_zero.mpr ha)
        f (thetaProductSection hτ hτ0 ha) 1 hzero
      refine ⟨⟨G.val, ?_⟩, hG⟩
      simpa only [Nat.cast_one, mul_one] using G.property
    refine ⟨G, automorphicSections_ext _ _ ?_⟩
    intro z hz
    exact (hG z hz).symm

/-- Exact kernel dimension transfer; the lower-degree section dimension remains explicit. -/
theorem sectionEval_kernel_finrank {τ a γ : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hγ : γ ≠ 0) (n : ℤ) :
    Module.finrank ℂ (LinearMap.ker (sectionEval τ n γ a)) =
      Module.finrank ℂ (automorphicSections τ (n - 1) (γ / (-a))) := by
  rw [← pointThetaMultiply_range_eq_eval_kernel hτ hτ0 ha hγ n,
    LinearMap.finrank_range_of_inj (pointThetaMultiply_injective hτ hτ0 ha n γ 1)]
  rw [pow_one]
  rfl

end Nagata.W07

end
end

section

/-! Two distinct point conditions are handled by actual theta multiplication
followed by a second genuine evaluation kernel. The first theta factor is
nonzero at the second point by its proved exact orbit zero set. -/

noncomputable section

namespace Nagata.W07

open Nagata.W08

/-- Restrict multiplication by the first theta factor to sections vanishing at the second point. -/
def twoPointThetaMultiply {τ a : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0)
    (n : ℤ) (γ b : ℂ) :
    LinearMap.ker (sectionEval τ (n - (1 : ℤ)) (γ / (-a) ^ 1) b) →ₗ[ℂ]
      automorphicSections τ n γ :=
  (pointThetaMultiply hτ hτ0 ha n γ 1).comp
    (LinearMap.ker (sectionEval τ (n - (1 : ℤ)) (γ / (-a) ^ 1) b)).subtype

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicMap
attribute [-simp] _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Projective cubic maps, separation, local coordinates, and differentials
-/

section

/-!
# The actual projective map defined by three multiplier sections
-/

noncomputable section

namespace Nagata.W07

open Nagata.W08 Nagata.W21

/-- Three actual evaluation coordinates associated to a basis of `D(3,γ)`. -/
def cubicEvaluationVector {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ)) (z : ℂ) : Fin 3 → ℂ :=
  fun i => (b i).val z

theorem cubic_basis_finrank {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ)) :
    Module.finrank ℂ (automorphicSections τ 3 γ) = 3 := by
  simpa using Module.finrank_eq_card_basis b

/-- No base point means the actual coordinate vector is nonzero. -/
theorem cubicEvaluationVector_ne_zero {τ γ z : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    (hker : Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2) :
    cubicEvaluationVector b z ≠ 0 := by
  intro hv
  obtain ⟨f, hf⟩ := cubic_exists_section_eval_one τ γ z (cubic_basis_finrank b) hker
  have heval : sectionEval τ 3 γ z = 0 := by
    apply b.ext
    intro i
    exact congrFun hv i
  have hf0 : f.val z = 0 := congrArg (fun L : automorphicSections τ 3 γ →ₗ[ℂ] ℂ => L f) heval
  exact one_ne_zero (hf.symm.trans hf0)

/-- The actual projective map on the nonzero complex covering space. -/
def cubicCoverMap {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (z : ℂˣ) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (cubicEvaluationVector b (z : ℂ))
    (cubicEvaluationVector_ne_zero b (hbase z z.ne_zero))

/-- Common automorphy multipliers give invariance under the period generator. -/
theorem cubicCoverMap_period (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (z : ℂˣ) : cubicCoverMap b hbase (τ * z) = cubicCoverMap b hbase z := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨γ * (z : ℂ) ^ (-3 : ℤ), ?_⟩
  funext i
  exact ((b i).property.2.2 (z : ℂ) z.ne_zero).symm

/-- Period invariance holds in both integer directions, without a choice of lift. -/
theorem cubicCoverMap_zpow (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (z : ℂˣ) (k : ℤ) :
    cubicCoverMap b hbase (τ ^ k * z) = cubicCoverMap b hbase z := by
  have he : (fun k : ℤ => cubicCoverMap b hbase (τ ^ k * z)) =
      (fun _ : ℤ => cubicCoverMap b hbase z) := by
    apply Nagata.W08.biInfinite_unique (fun _ x => x)
    · intro _ _ _ h
      exact h
    · intro j
      rw [zpow_add, zpow_one, mul_comm (τ ^ j) τ, mul_assoc]
      exact cubicCoverMap_period τ b hbase (τ ^ j * z)
    · intro _
      rfl
    · simp
  exact congrFun he k

/-- The map on the actual multiplicative torus quotient. -/
def cubicTorusMap (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2) :
    TorusPoint τ → Projectivization ℂ (Fin 3 → ℂ) :=
  Quotient.lift (cubicCoverMap b hbase) (by
    intro z w h
    obtain ⟨k, rfl⟩ := h
    exact (cubicCoverMap_zpow τ b hbase z k).symm)

@[simp] theorem cubicTorusMap_mk (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (z : ℂˣ) : cubicTorusMap τ b hbase (torusPointMk τ z) = cubicCoverMap b hbase z := rfl

end Nagata.W07

end
end

section

/-!
# Separation by genuine degree-three multiplier sections
-/

noncomputable section

namespace Nagata.W07

open Nagata.W08 Nagata.W21

theorem cubic_eval_kernel_dimension {τ γ z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hγ : γ ≠ 0) (hz : z ≠ 0)
    (h2 : ∀ δ : ℂ, δ ≠ 0 → Module.finrank ℂ (automorphicSections τ 2 δ) = 2) :
    Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2 := by
  rw [sectionEval_kernel_finrank hτ hτ0 hz hγ 3]
  exact h2 _ (div_ne_zero hγ (neg_ne_zero.mpr hz))

end Nagata.W07

end
end

section

/-!
# Actual cubic map: no dimension or basis assumptions
-/
noncomputable section
namespace Nagata.W07
open Nagata.W08 Nagata.W21 Nagata.ProjectiveGeometry

/-- The actual nonzero real period as a complex unit. -/
def cubicPeriod {τ : ℝ} (hτ : 0 < τ) : ℂˣ :=
  Units.mk0 (τ : ℂ) (by exact_mod_cast ne_of_gt hτ)

@[simp] theorem cubicPeriod_val {τ : ℝ} (hτ : 0 < τ) :
    ((cubicPeriod hτ : ℂˣ) : ℂ) = (τ : ℂ) := rfl

theorem realPeriod_norm_lt_one {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) :
    ‖(τ : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone

/-- Actual positive-degree dimensions, with Laurent injectivity discharged. -/
theorem actualPositiveSection_finrank {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Module.finrank ℂ (automorphicSections (τ : ℂ) n γ) = n.toNat :=
  Nagata.Workers.W10.positiveSection_finrank hτ hτone
    (fun n γ => Nagata.W01.laurentCoefficientMap_injective _ n γ) hn hγ

/-- A chosen actual basis of D(3,γ), built from convergent theta sections. -/
def actualCubicBasis {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {γ : ℂ} (hγ : γ ≠ 0) :
    Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ) :=
  Nagata.Workers.W10.positiveSectionBasisFin hτ hτone
    (fun n γ => Nagata.W01.laurentCoefficientMap_injective _ n γ)
    (show (0 : ℤ) < 3 by decide) hγ

theorem actualCubic_eval_kernel_dimension {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {γ : ℂ} (hγ : γ ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (sectionEval (τ : ℂ) 3 γ z)) = 2 :=
  cubic_eval_kernel_dimension (realPeriod_norm_lt_one hτ hτone)
    (cubicPeriod hτ).ne_zero hγ hz
    (fun _ hd => actualPositiveSection_finrank hτ hτone (by decide) hd)

/-- The genuine projective map on the genuine multiplicative torus quotient. -/
def actualCubicMap {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {γ : ℂ} (hγ : γ ≠ 0) : TorusPoint (cubicPeriod hτ) → PlanePoint :=
  cubicTorusMap (cubicPeriod hτ) (actualCubicBasis hτ hτone hγ)
    (fun _ hz => actualCubic_eval_kernel_dimension hτ hτone hγ hz)

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ProjectiveTopology
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Hausdorff projective spaces and topological projective maps
-/

section

/-! The canonical quotient topology on genuine projectivization. -/
namespace Nagata.W21

instance projectivizationTopologicalSpace (K V : Type*) [DivisionRing K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] :
    TopologicalSpace (Projectivization K V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid K V)))

end Nagata.W21

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Cubic relations, closed embeddings, image containment, and gradients
-/

section

/-! Actual linear equations obtained from degree-three sections in a chosen basis. -/
noncomputable section
namespace Nagata.W21
open Nagata.W07 Nagata.W08 Nagata.W16
open scoped BigOperators

/-- The literal projective linear equation corresponding to a section. -/
def sectionLinePolynomial {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    (f : automorphicSections τ 3 γ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, MvPolynomial.C ((b.repr f) i) * MvPolynomial.X i

end Nagata.W21

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_RelationIdeals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial relation ideals, generators, and prime relations
-/

section

/-! The actual ideal of polynomial relations among three complex cover functions.
Membership means vanishing at every nonzero complex argument. No image geometry,
homogeneity, holomorphicity, or primeness is built into the definition. -/
noncomputable section
namespace Nagata.Workers.W25

/-- Every relation is tested by evaluation at every point of the punctured plane. -/
def polynomialRelationIdeal (s : Fin 3 → ℂ → ℂ) :
    Ideal (MvPolynomial (Fin 3) ℂ) :=
  ⨅ z : {z : ℂ // z ≠ 0}, RingHom.ker (MvPolynomial.eval (fun i => s i z.val))

@[simp] theorem mem_polynomialRelationIdeal (s : Fin 3 → ℂ → ℂ)
    (P : MvPolynomial (Fin 3) ℂ) :
    P ∈ polynomialRelationIdeal s ↔
      ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i => s i z) P = 0 := by
  simp only [polynomialRelationIdeal, Ideal.mem_iInf, RingHom.mem_ker]
  exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.val z.property⟩

end Nagata.Workers.W25

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalPolynomials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normal frame identities, restricted polynomials, and automorphy
-/

section

/-! Coefficientwise restriction of an actual ambient normal polynomial.
Zero-extension at the removed origin is additive, not unital; `mapRange`
therefore retains the correct punctured-plane representation for constants. -/
noncomputable section
namespace Nagata.Workers.W17

variable {σ : Type*}

def restrictedCoefficient (X : σ → ℂ → ℂ) (T : MvPolynomial σ ℂ) : ℂ → ℂ :=
  Nagata.W08.normalizeAtZero (fun z => MvPolynomial.eval (fun i => X i z) T)

@[simp] theorem restrictedCoefficient_zero (X : σ → ℂ → ℂ) :
    restrictedCoefficient X 0 = 0 := by
  funext z
  simp [restrictedCoefficient, Nagata.W08.normalizeAtZero]

def restrictedNormalPolynomial (X : σ → ℂ → ℂ)
    (F : Polynomial (MvPolynomial σ ℂ)) : Polynomial (ℂ → ℂ) :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (F.toFinsupp.coeff.mapRange (restrictedCoefficient X) (restrictedCoefficient_zero X)))

@[simp] theorem restrictedNormalPolynomial_coeff
    (X : σ → ℂ → ℂ) (F : Polynomial (MvPolynomial σ ℂ)) (j : ℕ) :
    (restrictedNormalPolynomial X F).coeff j = restrictedCoefficient X (F.coeff j) := rfl

/-- Evaluation at a genuine punctured-plane point is a unital ring map. -/
def functionEvaluation (z : ℂ) : (ℂ → ℂ) →+* ℂ where
  toFun f := f z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end Nagata.Workers.W17

end
end

section

/-! Actual affine-coordinate swap for the alternative smooth normal direction.
This is the algebraic transport needed when the nonzero normal partial is X0
rather than X1 in the fixed ordered projective chart. -/
noncomputable section
namespace Nagata.Workers.W17
open Nagata.Workers.W28

/-- The genuine polynomial-ring equivalence exchanging the two affine variables. -/
def affineSwap : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

end Nagata.Workers.W17

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local, orbit, and marked order of normal polynomial sections
-/

section

namespace Nagata.CoefficientSpaces
open Nagata.Workers.W28

/-- Actual covering lifts of the moving logarithmic centers, on fibre value one. -/
noncomputable def logarithmicPoints {q : ℕ} (z₀ : ℂ) (ξ : Fin q → ℂ) : Fin q → ℂ × ℂ :=
  fun i => (z₀ * Complex.exp (ξ i), 1)

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open Nagata.Workers.W17 Nagata.Workers.W28 Filter Topology

/-- Actual evaluation of an ambient normal polynomial on the chosen cubic
coordinate functions and the normal fibre coordinate. -/
noncomputable def ambientNormalScalar {σ : Type*} (X : σ → ℂ → ℂ)
    (F : Polynomial (MvPolynomial σ ℂ)) (y : ℂ × ℂ) : ℂ :=
  (F.map (MvPolynomial.eval (fun i => X i y.1))).eval y.2

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.W21 Filter Topology

/-- A finite product of actual analytic functions of finite order has finite
order. Repeated zeros are allowed; no disjointness assumption is required. -/
theorem finite_product_finite_order {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (ha : ∀ i ∈ S, AnalyticAt ℂ (f i) z)
    (hf : ∀ i ∈ S, analyticOrderAt (f i) z ≠ ⊤) :
    AnalyticAt ℂ (fun w => ∏ i ∈ S, f i w) z ∧
      analyticOrderAt (fun w => ∏ i ∈ S, f i w) z ≠ ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hc : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
      simpa only [Finset.prod_empty] using And.intro hc
        (by rw [hc.analyticOrderAt_eq_zero.mpr one_ne_zero]; simp)
  | @insert i S hi ih =>
      have hai := ha i (Finset.mem_insert_self _ _)
      have hfi := hf i (Finset.mem_insert_self _ _)
      have ht := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have he : (fun w => ∏ j ∈ insert i S, f j w) = f i * (fun w => ∏ j ∈ S, f j w) := by
        funext w
        simp only [Finset.prod_insert hi, Pi.mul_apply]
      rw [he]
      refine ⟨hai.mul ht.1, ?_⟩
      rw [analyticOrderAt_mul hai ht.1]
      exact WithTop.add_ne_top.mpr ⟨hfi, ht.2⟩

/-- All actual shifted theta factors have finite order at every point of C*. -/
theorem shiftedTheta_finite_order {τ a z : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (ha : a ≠ 0) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w => thetaProduct τ (w / a)) z ∧
      analyticOrderAt (fun w => thetaProduct τ (w / a)) z ≠ ⊤ := by
  have hd : DifferentiableOn ℂ (fun w => thetaProduct τ (w / a)) {w : ℂ | w ≠ 0} :=
    fun w hw => (thetaProduct_scaled_differentiableAt hτ ha hw).differentiableWithinAt
  have han := hd.analyticAt (isOpen_ne.mem_nhds hz)
  refine ⟨han, ?_⟩
  by_cases hf : thetaProduct τ (z / a) = 0
  · rw [han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf
      (thetaProduct_scaled_zero_has_nonzero_deriv hτ hτ0 ha hz hf)]
    simp
  · rw [han.analyticOrderAt_eq_zero.mpr hf]
    simp

/-- Actual marked theta sections have finite order even with repeated marked
orbits; the finite-product proof supplies the required noncancellation. -/
theorem markedThetaSection_finite_order {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt (Nagata.W08.markedThetaSection hτ hτ0 a ha).val z ≠ ⊤ := by
  change analyticOrderAt (Nagata.W08.normalizeAtZero (markedThetaProduct τ a)) z ≠ ⊤
  rw [analyticOrderAt_congr (Nagata.W08.normalizeAtZero_eventuallyEq (markedThetaProduct τ a) hz)]
  exact (finite_product_finite_order Finset.univ (fun i w => thetaProduct τ (w / a i)) z
    (fun i _ => (shiftedTheta_finite_order hτ hτ0 (ha i) hz).1)
    (fun i _ => (shiftedTheta_finite_order hτ hτ0 (ha i) hz).2)).2

/-- Analyticity input for the genuine polynomial-basis multiplication map. -/
theorem rayMarkedSection_analyticOnNhd {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (ξ : Fin 9 → ℝ) :
    AnalyticOnNhd ℂ (Nagata.W22.rayMarkedSection hτ hτone ξ).val {z : ℂ | z ≠ 0} :=
  Nagata.W08.automorphicSection_analyticOnNhd _

/-- Finite-order input for injectivity of the genuine Pi-power map. -/
theorem rayMarkedSection_finite_order {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (ξ : Fin 9 → ℝ) {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt (Nagata.W22.rayMarkedSection hτ hτone ξ).val z ≠ ⊤ :=
  markedThetaSection_finite_order _ _ _ _ hz

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_BasisNoncancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Same-basis coefficient and polynomial noncancellation
-/

section

noncomputable section
open Module Filter Topology
open scoped BigOperators
namespace Nagata.Workers.W12
open Nagata.Workers.W10 Nagata.W20 Nagata.Workers.W11 Nagata.FiniteExponents
open Nagata.W22 Nagata.CoefficientSpaces

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (ξ : Fin 9 → ℝ) (a delta x0 : ℝ) (d : ℤ) (m : ℕ)
  (hs : (∑ i, ξ i) = 9 * x0 - delta)
  (hd : 3 * (m : ℤ) < d)
  (hfirst : ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
    firstLower d (m : ℤ) j a delta ∉ Set.range (Int.cast : ℤ → ℝ))
  (hsecond : ∀ j : ℤ, (m : ℤ) < j → j ≤ d / 3 → 0 < d - 3 * j →
    secondLower d j a delta ∉ Set.range (Int.cast : ℤ → ℝ))

/-- The genuine global section space at the actual nine marked ray lifts. -/
def genuineSourceSections :=
  ActualSection (τ : ℂ) (tauPower τ (((∑ i, ξ i) + a) / 3))
    (-tauPower τ (∑ i, ξ i)) d m (rayMarkedSection hτ hτone ξ).val

/-- The full actual section basis indexed by all literal manuscript columns. -/
def genuineSourceBasis : Basis (Column d (m : ℤ) a delta) ℂ
    (genuineSourceSections hτ hτone ξ a d m) :=
  polynomialBasisFromSourceBases (τ : ℂ) (tauPower τ (((∑ i, ξ i) + a) / 3))
    (-tauPower τ (∑ i, ξ i)) d m a delta (rayMarkedSection hτ hτone ξ).val hd
    (rayMarkedSection_analyticOnNhd hτ hτone ξ)
    (fun _ hz => rayMarkedSection_finite_order hτ hτone ξ hz)
    (actualSourceBlockBases hτ hτone (∑ i, ξ i) a delta x0 d m hs hd hfirst hsecond)

end Nagata.Workers.W12

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientTransforms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coefficient and polynomial transforms for marked normal polynomials
-/

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators

/-- The actual nine-theta product as a degree-nine section. -/
noncomputable def nineThetaSection {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0) :
    Nagata.W08.automorphicSections τ 9 (∏ i, -a i) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    Nagata.W08.markedThetaSection hτ hτ0 a ha

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousFamilies
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial families, homogeneous lifts, and parameter transposition; Factored homogeneous families in affine charts
-/

section

/-!
# Actual polynomial lifts indexed by normal degree

The source initially labels selected coefficients by the parameter exponent α.
Here we retain all actual lifts in one polynomial F(w) over the ambient ring;
its coefficient at normal degree n is the finite sum of the selected lifts
having jα=n. Mapping coefficients to A/(G) recovers the checked nonzero normal
polynomial. This is suitable for literal line restriction and evaluation maps.
-/

namespace Nagata.Workers.W17

open scoped BigOperators
variable {A : Type*} [CommRing A]

noncomputable def liftedNormalPolynomial
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) : Polynomial A :=
  ∑ α ∈ indices, Polynomial.monomial (j α) (T α)

end Nagata.Workers.W17

end

section

/-!
# The actual homogeneous-monomial jet-matrix family
-/

namespace Nagata.Workers.W17

open scoped BigOperators
open Nagata.W27

variable {K : Type*} [CommRing K]

noncomputable def indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) : Polynomial (MvPolynomial (Fin 3) K) :=
  ∑ ν : HomogeneousMonomial d, (q ν).map MvPolynomial.C *
    Polynomial.C (MvPolynomial.monomial ν.val (1 : K))

end Nagata.Workers.W17

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MixedDerivatives
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Mixed partial derivatives and ordinary polynomial jets
-/

section

/-! Genuine ordinary mixed analytic derivatives of complex plane polynomials. -/

namespace Nagata.Workers.W30

open MvPolynomial
open scoped BigOperators

/-- The ordinary affine point `(x,y)`. -/
def planePoint (x y : ℂ) : Fin 2 → ℂ := Fin.cases x (fun _ => y)

@[simp] lemma planePoint_zero (x y : ℂ) : planePoint x y 0 = x := rfl
@[simp] lemma planePoint_one (x y : ℂ) : planePoint x y 1 = y := rfl

/-- Evaluate a genuine bivariate polynomial on its two complex coordinates. -/
noncomputable def planeValue (p : Bivariate ℂ) (x y : ℂ) : ℂ :=
  eval (planePoint x y) p

/-- Take Y-derivatives first, and then X-derivatives, at an ordinary affine point. -/
noncomputable def mixedDerivative (ell b : ℕ) (p : Bivariate ℂ) (x y : ℂ) : ℂ :=
  iteratedDeriv ell (fun z => iteratedDeriv b (fun w => planeValue p z w) y) x

end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_GraphOrder
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nested, parametric, and line order along normal graphs
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The actual normal polynomial with univariate graph-restricted coefficients. -/
def selectedGraphPolynomial (I : Finset ℕ) (j : ℕ → ℕ)
    (B : ℕ → Polynomial ℂ) (u : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ α ∈ I.filter (fun α => α + j α = u), Polynomial.monomial (j α) (B α)

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Actual reparametrization and homogeneous normal-fiber rescaling. -/
def curveNormalParameter (p : ℂ → ComplexPlane) (a : ℂ → ℂ) (k : ℕ)
    (q : ComplexPlane) : ComplexPlane := ((p q.1).1, q.2 / a q.1 ^ k)

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous multiplicity in normal frames and swapped charts; Homogeneous smooth curve charts
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- Actual affine chart coordinates of a homogeneous analytic parametrization. -/
def normalizedCurvePoint (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z : ℂ) : ComplexPlane :=
  (X (c.succAbove 0) z / X c z, X (c.succAbove 1) z / X c z)

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineBases
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial coordinates and bases on a projective line
-/

section

noncomputable section
open Module
namespace Nagata.W01

variable {K : Type*} [Field K]
abbrev ProjectivePlaneVector (K : Type*) := Fin 3 → K

end Nagata.W01

end
end

section

noncomputable section
open Module MvPolynomial
open scoped BigOperators
namespace Nagata.W01

abbrev PlanePolynomial := MvPolynomial (Fin 3) ℂ
abbrev ComplexPlaneVector := Fin 3 → ℂ

/-- The jth coordinate linear polynomial of an actual linear map. -/
def linearCoordinate (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector) (j : Fin 3) :
    PlanePolynomial := ∑ i : Fin 3, C (T (Pi.single i 1) j) * X i

/-- Literal substitution of the three coordinate linear forms. -/
def linearSubstitution (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector) :
    PlanePolynomial →ₐ[ℂ] PlanePolynomial := aeval (linearCoordinate T)

@[simp] theorem linearSubstitution_X
    (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector) (j : Fin 3) :
    linearSubstitution T (X j) = linearCoordinate T j := aeval_X _ _

/-- Evaluation of a coordinate polynomial is the corresponding coordinate of T(v). -/
theorem eval_linearCoordinate (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector)
    (v : ComplexPlaneVector) (j : Fin 3) :
    eval v (linearCoordinate T j) = T v j := by
  have hv : v = ∑ i : Fin 3, v i • (Pi.single i (1 : ℂ) : ComplexPlaneVector) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [linearCoordinate, map_sum, map_mul, eval_C, eval_X,
    Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Actual polynomial evaluation commutes with the actual linear coordinate map. -/
theorem eval_linearSubstitution (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector)
    (P : PlanePolynomial) (v : ComplexPlaneVector) :
    eval v (linearSubstitution T P) = eval (T v) P := by
  change aeval v (aeval (linearCoordinate T) P) = aeval (T v) P
  rw [comp_aeval_apply]
  have hg : (fun j => aeval v (linearCoordinate T j)) = T v := by
    funext j
    exact eval_linearCoordinate T v j
  rw [hg]

/-- The inverse coordinate map reverses substitution on actual polynomials. -/
theorem linearSubstitution_inverse
    (e : ComplexPlaneVector ≃ₗ[ℂ] ComplexPlaneVector) (P : PlanePolynomial) :
    linearSubstitution e.symm.toLinearMap (linearSubstitution e.toLinearMap P) = P := by
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [eval_linearSubstitution, eval_linearSubstitution]
  simp

/-- Genuine invertible polynomial coordinate substitution. -/
def polynomialCoordinateEquiv (e : ComplexPlaneVector ≃ₗ[ℂ] ComplexPlaneVector) :
    PlanePolynomial ≃ₐ[ℂ] PlanePolynomial :=
  AlgEquiv.ofAlgHom (linearSubstitution e.toLinearMap) (linearSubstitution e.symm.toLinearMap)
    (by
      apply DFunLike.ext
      intro P
      exact linearSubstitution_inverse e.symm P)
    (by
      apply DFunLike.ext
      intro P
      exact linearSubstitution_inverse e P)

@[simp] theorem polynomialCoordinateEquiv_apply
    (e : ComplexPlaneVector ≃ₗ[ℂ] ComplexPlaneVector) (P : PlanePolynomial) :
    polynomialCoordinateEquiv e P = linearSubstitution e.toLinearMap P := rfl

/-- Basis coordinates send a coordinate vector to the corresponding original vector. -/
def basisPolynomialChange (b : Basis (Fin 3) ℂ ComplexPlaneVector) :
    PlanePolynomial ≃ₐ[ℂ] PlanePolynomial := polynomialCoordinateEquiv b.equivFun.symm

@[simp] theorem basisPolynomialChange_eval
    (b : Basis (Fin 3) ℂ ComplexPlaneVector) (P : PlanePolynomial) (v : ComplexPlaneVector) :
    eval v (basisPolynomialChange b P) = eval (b.equivFun.symm v) P :=
  eval_linearSubstitution _ _ _

end Nagata.W01

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MovingConfigurations
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial motion of tuples, exceptional parameters, and gradients
-/

section

/-! Polynomial-coordinate nonvanishing and minor separation outside one finite
parameter set. The projective interpretation is proved separately. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Evaluate a polynomial homogeneous-coordinate motion at a parameter. -/
def evaluateMotion {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → Polynomial K) (s : K) (i : Fin r) : Fin n → K :=
  fun c => (P i c).eval s

end Nagata.Workers.W14

end
end

section

/-! Polynomial motions in genuine projective charts and compatibility of
ordinary projective-chart multiplicity with the finite matrix's chart equations. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry

/-- Polynomial homogeneous representatives with fixed distinguished coordinate
one in a separately chosen affine chart at every marked point. -/
def chartPolynomialRepresentatives {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → Polynomial ℂ) : Fin r → Fin 3 → Polynomial ℂ :=
  fun i => (c i).insertNth 1 (fun j => p (i, j))

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalReduction
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Permutation, universal support, and simultaneous multiplicity reduction
-/

section

/-!
# The permutation-product reduction for actual homogeneous equations
-/

noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- Every ordered distinct tuple supports a nonzero equation with the given
multiplicity vector. This is a definition of the intermediate universal system,
not an assumption about which such systems exist. -/
def UniversalSupport (r d : ℕ) (m : Fin r → ℕ) : Prop :=
  ∀ p : OrderedDistinctPoints r,
    ∃ F : MvPolynomial (Fin 3) ℂ,
      F ≠ 0 ∧ F.IsHomogeneous d ∧
      ∀ i, multiplicityAtLeast F (p.val i) (m i)

end Nagata.W13

end
end

section

noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- The actual homogeneous-polynomial incidence condition at a configuration. -/
def supportLocus (r : ℕ) (i : Workers.W25.IncidenceIndex r) :
    Set (OrderedDistinctPoints r) :=
  {p | ∃ F : MvPolynomial (Fin 3) ℂ,
    F ≠ 0 ∧ F.IsHomogeneous i.1.val ∧
      ∀ j, multiplicityAtLeast F (p.val j) (i.2 j)}

/-- One exceptional union indexed by all positive degrees and all nonnegative
multiplicity vectors, retaining exactly the proper support loci. -/
def supportExceptionalUnion (r : ℕ) : Set (OrderedDistinctPoints r) :=
  Workers.W25.exceptionalUnion (supportLocus r)

end Nagata.W13

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalFamilies
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal polynomial families and moving matrix kernels
-/

section

/-!
# Polynomial-coordinate substitution in the actual jet coefficient matrix
-/
noncomputable section
namespace Nagata.Workers.W14

/-- Substitute genuine polynomial coordinate motions into every matrix entry. -/
def parameterMatrix {K σ ρ κ : Type*} [CommRing K]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K) :
    Matrix ρ κ (Polynomial K) :=
  fun row col => MvPolynomial.eval₂ Polynomial.C p (A row col)

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoverNormal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal normal polynomials on line and smooth curve coverings
-/

section

/-! Literal polynomial motions with prescribed homogeneous normal displacement.
The vectors are constructed from the actual partial derivative, never supplied
by a normal-bundle existence field. -/
noncomputable section
namespace Nagata.Workers.W17
open Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- Ordered affine coordinates of an actual complex-plane point. -/
def planeCoordinate (p : ComplexPlane) (a : Fin 2) : ℂ := if a = 0 then p.1 else p.2

/-- A literal polynomial affine motion, valid for every parameter. -/
def affineCoordinateMotion (p V : ComplexPlane) (a : Fin 2) : Polynomial ℂ :=
  Polynomial.C (planeCoordinate p a) + Polynomial.X * Polynomial.C (planeCoordinate V a)

@[simp] theorem affineCoordinateMotion_eval (p V : ComplexPlane) (a : Fin 2) (s : ℂ) :
    (affineCoordinateMotion p V a).eval s = planeCoordinate (p+s • V) a := by
  simp only [affineCoordinateMotion, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  dsimp only [planeCoordinate]
  split_ifs <;> simp

end Nagata.Workers.W17

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousIdeals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous relation components and principal cubic ideals
-/

section

/-! A polynomial vanishing on infinitely many scalar multiples of a fixed vector
has every homogeneous component vanishing there. This is finite polynomial algebra;
its application to automorphic section orbits is proved separately. -/
noncomputable section
namespace Nagata.Workers.W25
open scoped BigOperators

/-- Polynomial obtained by evaluating a multivariate polynomial on a scalar line. -/
def scalarLinePolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (x : σ → ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial n (MvPolynomial.eval x (MvPolynomial.homogeneousComponent n P))

end Nagata.Workers.W25

end
end

section

/-! Common automorphy produces infinitely many scalar multiples at each nonzero
cover point. The argument uses finite sets, not an assumed density theorem. -/
noncomputable section
namespace Nagata.Workers.W25

/-- The scalar accumulated along nonnegative iterates of the period. -/
def cubicOrbitScale (τ γ z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => γ * (τ ^ n * z) ^ (-3 : ℤ) * cubicOrbitScale τ γ z n

end Nagata.Workers.W25

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Homogenization
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Guarded homogenization of affine incidence equations
-/

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

variable {r : ℕ} {R : Type*} [CommRing R]

/-- Affine degree in one point-coordinate block. -/
def blockOrder (a : (Fin r × Fin 2) →₀ ℕ) (i : Fin r) : ℕ :=
  a (i, 0) + a (i, 1)

/-- A separate degree bound for each point-coordinate block. -/
def blockDegreeBound (f : MvPolynomial (Fin r × Fin 2) R) (i : Fin r) : ℕ :=
  f.support.sup (fun a => blockOrder a i)

theorem blockOrder_le_bound (f : MvPolynomial (Fin r × Fin 2) R)
    (a : (Fin r × Fin 2) →₀ ℕ) (ha : a ∈ f.support) (i : Fin r) :
    blockOrder a i ≤ blockDegreeBound f i := by
  exact Finset.le_sup (f := fun a => blockOrder a i) ha

/-- Insert the distinguished projective-coordinate exponent. The extra one
is the guard: every term vanishes outside the chosen product affine chart. -/
def guardedExponent (c : Fin r → Fin 3) (D : Fin r → ℕ)
    (a : (Fin r × Fin 2) →₀ ℕ) : (Fin r × Fin 3) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij : Fin r × Fin 3 =>
    Fin.insertNth (α := fun _ : Fin 3 => ℕ) (c ij.1)
      (D ij.1 - blockOrder a ij.1 + 1)
      (fun j => a (ij.1, j)) ij.2

@[simp] theorem guardedExponent_same (c : Fin r → Fin 3) (D : Fin r → ℕ)
    (a : (Fin r × Fin 2) →₀ ℕ) (i : Fin r) :
    guardedExponent c D a (i, c i) = D i - blockOrder a i + 1 := by
  simp [guardedExponent]

@[simp] theorem guardedExponent_other (c : Fin r → Fin 3) (D : Fin r → ℕ)
    (a : (Fin r × Fin 2) →₀ ℕ) (i : Fin r) (j : Fin 2) :
    guardedExponent c D a (i, (c i).succAbove j) = a (i, j) := by
  simp [guardedExponent]

theorem guardedExponent_block_sum (c : Fin r → Fin 3) (D : Fin r → ℕ)
    (a : (Fin r × Fin 2) →₀ ℕ) (i : Fin r) (ha : blockOrder a i ≤ D i) :
    (∑ j : Fin 3, guardedExponent c D a (i, j)) = D i + 1 := by
  rw [Fin.sum_univ_succAbove _ (c i)]
  simp only [guardedExponent_same, guardedExponent_other, Fin.sum_univ_two]
  unfold blockOrder at *
  omega

/-- Guarded block homogenization of an arbitrary affine polynomial. -/
def guardedHomogenize (c : Fin r → Fin 3)
    (f : MvPolynomial (Fin r × Fin 2) R) : MvPolynomial (Fin r × Fin 3) R :=
  ∑ a ∈ f.support, monomial (guardedExponent c (blockDegreeBound f) a) (f.coeff a)

/-- Each actual support monomial has the prescribed degree in every block. -/
theorem guardedHomogenize_homogeneous (c : Fin r → Fin 3)
    (f : MvPolynomial (Fin r × Fin 2) R)
    (b : (Fin r × Fin 3) →₀ ℕ) (hb : b ∈ (guardedHomogenize c f).support)
    (i : Fin r) : (∑ j : Fin 3, b (i, j)) = blockDegreeBound f i + 1 := by
  classical
  have hcoeff : (guardedHomogenize c f).coeff b ≠ 0 := mem_support_iff.mp hb
  simp only [guardedHomogenize, coeff_sum] at hcoeff
  obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have heq : guardedExponent c (blockDegreeBound f) a = b := by
    by_contra hne
    exact hterm (by simp [coeff_monomial, hne])
  rw [← heq]
  exact guardedExponent_block_sum c _ a i (blockOrder_le_bound f a ha i)

end Nagata.W27

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Incidence
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Projective incidence and closed multiplicity support loci; Geometric realization of universal multiplicity reduction
-/

section

/-!
# Gluing polynomial equations on genuine configuration charts
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

open scoped BigOperators

/-- An actual guarded multihomogeneous extension of an affine chart equation. -/
def guardedEquation {r : ℕ} (c : ConfigurationChart r)
    (f : MvPolynomial (Fin r × Fin 2) ℂ) : MultihomogeneousEquation r where
  polynomial := W27.guardedHomogenize c f
  multidegree := fun i => W27.blockDegreeBound f i + 1
  homogeneous := W27.guardedHomogenize_homogeneous c f

def productCommonZeroLocus {r : ℕ} {ι : Type*}
    (F : ι → MultihomogeneousEquation r) : Set (Fin r → PlanePoint) :=
  {p | ∀ i, equationVanishes (F i) p}

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineIntersections
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Projective line intersections, singular intersections, and binary roots
-/

section

/-! Binary homogeneous root counting in the affine parameter [1:t], retaining
the point at infinity [0:1] by its top-coefficient equation. -/
noncomputable section
namespace Nagata.Workers.W14
open scoped BigOperators

 def binaryAtOne (F : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => if i = 0 then 1 else Polynomial.X) F

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MovingLines
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial motion of smooth line configurations
-/

section

/-! Concrete chart-2 motions for the checked k²+n line-arrangement marks.
The same construction covers square k² (n=0) and every triangle r≥10 (k=3,
n=r-9). Normal displacements are arbitrary complex numbers. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.W06.LineArrangement Nagata.ProjectiveGeometry

/-- The certified Y derivative of the actual reduced line-union equation. -/
def lineMarkYDerivative (k n : ℕ) (i : Fin (k * k + n)) : ℂ :=
  planeEval (Nagata.Workers.W24.lineUnionEquation ℂ k).derivative
    (orderedAffinePoint k n i).1 (orderedAffinePoint k n i).2

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SquareNormal
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normal evaluation and obstructions for square line arrangements
-/

section

/-! Actual homogeneous-plane lifts in the lower-index square argument. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial Nagata.W18
open Nagata.W04.ReducibleSquare

/-- The literal normal polynomial restricted coefficientwise to component i. -/
def planeNormalOnLine (F : Polynomial (MvPolynomial (Fin 3) ℂ)) (i : ℕ) :
    Polynomial (Polynomial ℂ) := F.map (Nagata.W04.ReducibleSquare.lineRestriction (i : ℂ))

@[simp] theorem planeNormalOnLine_coeff (F : Polynomial (MvPolynomial (Fin 3) ℂ))
    (i j : ℕ) : (planeNormalOnLine F i).coeff j =
      Nagata.W04.ReducibleSquare.lineRestriction (i : ℂ) (F.coeff j) :=
  Polynomial.coeff_map _ _

end Nagata.Workers.W24

end
end

section

/-! Equality exclusion using actual degree-zero and degree-k homogeneous lifts. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial Nagata.W18

/-- Literal normalized homogeneous coordinates on a selected line. -/
def componentCoordinates (i : ℕ) (a : ℂ) : Fin 3 → ℂ :=
  ![a, (i : ℂ) ^ 2 - (i : ℂ) * a, 1]

end Nagata.Workers.W24

end
end

section

/-! Algebraic square obstruction on the k-line marked arrangement. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial Nagata.W18
open Nagata.W06.LineArrangement

def squareMarkedBase (k : ℕ) (p : Fin k × Fin k) : ℂ :=
  -(markedCoordinate k p.1.val p.2 : ℂ)

def squareMarkedCoordinates (k : ℕ) (p : Fin k × Fin k) : Fin 3 → ℂ :=
  componentCoordinates p.1.val (squareMarkedBase k p)

end Nagata.Workers.W24

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineNormalData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nested derivatives and normal data for moving lines
-/

section

/-! All geometric inputs to selected-line specialization, certified at the
actual k²+n marked points. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.W06.LineArrangement Nagata.Workers.W28

/-- The component containing an ordered mark; all additional marks are on zero. -/
def orderedLineIndex (k n : ℕ) (hk : 0 < k) (i : Fin (k*k+n)) : Fin k :=
  Sum.elim (fun p : Fin k × Fin k => p.1) (fun _ : Fin n => ⟨0,hk⟩)
    ((configurationIndexEquiv k n).symm i)

def orderedLineScalar (k n : ℕ) (hk : 0 < k) (i : Fin (k*k+n)) : ℂ :=
  ((orderedLineIndex k n hk i).val : ℂ)

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LowDegree
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nonzero low-degree homogeneous equations and configurations
-/

section

/-!
# Reduced-triangle algebraic low-degree obstruction
-/
noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare

variable {K : Type*} [Field K]

/-- Actual normal polynomial restricted to component i, with coefficients in
its affine coordinate ring K[U]. The outer polynomial variable is the fiber. -/
def lineNormalPolynomial (R : ℕ → MvPolynomial (Fin 3) K) (d i : ℕ) :
    Polynomial (Polynomial K) :=
  ∑ j ∈ Finset.range (d / 3 + 1),
    Polynomial.monomial j (lineRestriction (i : K) (R j))

/-- The ordinary fiber polynomial above the affine point with parameter U. -/
def fiberPolynomial (R : ℕ → MvPolynomial (Fin 3) K) (d i : ℕ) (U : K) : K[X] :=
  (lineNormalPolynomial R d i).map (Polynomial.evalRingHom U)

end Nagata.W03.LowDegree

end
end

section

noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare
variable {K : Type*} [Field K]

/-- Normal polynomial with coefficients in the actual coordinate ring modulo G. -/
def quotientNormalPolynomial (R : ℕ → MvPolynomial (Fin 3) K) (d : ℕ)
    (G : MvPolynomial (Fin 3) K) :
    Polynomial (MvPolynomial (Fin 3) K ⧸ Ideal.span ({G} : Set (MvPolynomial (Fin 3) K))) :=
  ∑ j ∈ Finset.range (d / 3 + 1), Polynomial.monomial j
    (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) K))) (R j))

end Nagata.W03.LowDegree

end
end

section

/-!
# Low-degree contradiction on the actual every-r triangle configuration
-/
noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare Nagata.W06.LineArrangement Nagata.Workers.W17

abbrev TriangleIndex (r : ℕ) := (Fin 3 × Fin 3) ⊕ Fin (r - 9)

def triangleComponent {r : ℕ} : TriangleIndex r → ℕ :=
  Sum.elim (fun p => p.1.val) (fun _ => 0)

def triangleBasePoint (r : ℕ) : TriangleIndex r → ℂ × ℂ :=
  mixedPoint ℂ 3 (r - 9)

def triangleDisplacement {r : ℕ} : TriangleIndex r → ℂ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

end Nagata.W03.LowDegree

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedDisplacements
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nonintegral displacements in global and marked theta products; Assembly of marked smooth cubic configurations; Distinct torus configurations at a fixed period
-/

section

/-!
# Actual marked theta product and the nine-zero/q-Pi displacement list
-/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05
open Nagata.W21
open scoped BigOperators

/-- The actual finite product of the nine actual infinite theta products. -/
def markedPi (τ : ℝ) (xi : Fin 9 → ℝ) (z : ℂ) : ℂ :=
  markedThetaProduct (τ : ℂ) (fun i => (rayPoint τ (xi i) : ℂ)) z

end Nagata.W06.TorusConfiguration

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NecessarySections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Necessary section data for normal polynomials; Polynomial multiplicity and compatibility at nine marked points; Nonzero loci of sections
-/

section

namespace Nagata.CoefficientSpaces
open Filter Topology

/-- The genuine nonvanishing locus of a section in the punctured covering plane. -/
def sectionNonzeroLocus {τ γ : ℂ} {n : ℤ}
    (P : Nagata.W08.automorphicSections τ n γ) : Set ℂ := {z | z ≠ 0 ∧ P.val z ≠ 0}

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalSections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nonzero necessary sections, marked Taylor orders, and local smooth constructions; Automorphic normal polynomials on curves and smooth curves
-/

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- The actual nine marked lifts followed by the moving base lifts. -/
def markedNormalBase {q : ℕ} (a : Fin 9 → ℂ) (p : Fin q → ℂ × ℂ) : Fin (9 + q) → ℂ :=
  Fin.addCases a (fun i => (p i).1)

/-- Zero normal displacements at the nine marks and Pi-scaled moving displacements. -/
def markedNormalFibre {q : ℕ} (P : ℂ → ℂ) (p : Fin q → ℂ × ℂ) : Fin (9 + q) → ℂ :=
  Fin.addCases (fun _ => 0) (fun i => P (p i).1 * (p i).2)

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedCubic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Marked cubic charts, multipliers, coordinate compatibility, and smooth geometry
-/

section

/-! Literal multiplier equalities in the fixed covering frames. No change by an
isomorphic presentation or reduction of any exponent modulo integers is made. -/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05
open scoped BigOperators

@[simp] theorem rayPoint_zero (τ : ℝ) : rayPoint τ 0 = 1 := by
  apply Units.ext
  simp [rayPoint]

end Nagata.W06.TorusConfiguration

end
end

section

noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.W07 Nagata.W21 Nagata.ProjectiveGeometry Nagata.W16

/-- Actual degree-three theta evaluation vector at each selected covering lift. -/
def actualMarkedVector {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) : Fin 3 → ℂ :=
  cubicEvaluationVector (actualCubicBasis hτ hτone (rayPoint τ η).ne_zero)
    (coverTuple τ x0 xi ξ t : ℂ)

theorem actualMarkedVector_ne_zero {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) :
    actualMarkedVector hτ hτone η x0 xi ξ t ≠ 0 :=
  cubicEvaluationVector_ne_zero _ (actualCubic_eval_kernel_dimension hτ hτone
    (rayPoint τ η).ne_zero (coverTuple τ x0 xi ξ t).ne_zero)

/-- The actual cubic-map point, with multiplier exactly τ^η. -/
def actualMarkedPoint {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) : PlanePoint :=
  actualCubicMap hτ hτone (rayPoint τ η).ne_zero (torusTuple τ hτ x0 xi ξ t)

@[simp] theorem actualMarkedVector_left {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (i : Fin 9) :
    actualMarkedVector hτ hτone η x0 xi ξ (finSumFinEquiv (Sum.inl i)) =
      cubicEvaluationVector (actualCubicBasis hτ hτone (rayPoint τ η).ne_zero)
        (rayPoint τ (xi i) : ℂ) := by
  unfold actualMarkedVector
  rw [coverTuple_left]

@[simp] theorem actualMarkedVector_right {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (j : Fin q) :
    actualMarkedVector hτ hτone η x0 xi ξ (finSumFinEquiv (Sum.inr j)) =
      cubicEvaluationVector (actualCubicBasis hτ hτone (rayPoint τ η).ne_zero)
        (chartPoint τ x0 (ξ j) : ℂ) := by
  unfold actualMarkedVector
  rw [coverTuple_right]

end Nagata.W06.TorusConfiguration

end
end

section

/-! Exact actual cubic coordinate functions and affine normal-chart input.
The partial derivative needed for a normal chart is deliberately not asserted. -/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.W07 Nagata.W08 Nagata.W21 Nagata.ProjectiveGeometry
open Nagata.Workers.W17 Nagata.Workers.W28

/-- The three actual holomorphic multiplier sections defining the genuine map. -/
def actualCoordinateSections {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (η : ℝ) :
    Fin 3 → automorphicSections (τ : ℂ) 3 (rayPoint τ η : ℂ) :=
  actualCubicBasis hτ hτone (rayPoint τ η).ne_zero

/-- Literal covering-space coordinate functions; no representative choices enter. -/
def actualCoordinateFunctions {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (η : ℝ) :
    Fin 3 → ℂ → ℂ := fun a => (actualCoordinateSections hτ hτone η a).val

@[simp] theorem actualMarkedVector_coordinate {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) (a : Fin 3) :
    actualMarkedVector hτ hτone η x0 xi ξ t a =
      actualCoordinateFunctions hτ hτone η a (coverTuple τ x0 xi ξ t : ℂ) := rfl

theorem exists_actualMarkedChart {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) :
    ∃ c : Fin 3, actualCoordinateFunctions hτ hτone η c (coverTuple τ x0 xi ξ t : ℂ) ≠ 0 := by
  by_contra! h
  apply actualMarkedVector_ne_zero hτ hτone η x0 xi ξ t
  funext a
  exact h a

/-- A genuine nonzero homogeneous coordinate is chosen at every actual marked point. -/
def actualMarkedChart {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) : Fin 3 :=
  Classical.choose (exists_actualMarkedChart hτ hτone η x0 xi ξ t)

end Nagata.W06.TorusConfiguration

end
end

section

noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.Workers.W10 Nagata.W08 Nagata.CoefficientSpaces
open scoped BigOperators

/-- Actual coordinate sections, with the source's unreduced τ^η multiplier type. -/
def sourceCoordinateSections {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (marks : Fin 9 → ℝ) (a : ℝ) :
    Fin 3 → automorphicSections (τ : ℂ) 3 (tauPower τ (((∑ i, marks i) + a) / 3)) :=
  fun i => ⟨(actualCoordinateSections hτ hτone (((∑ i, marks i) + a) / 3) i).val,
    by simpa only [rayPoint_eq_real_rpow hτ, tauPower] using
      (actualCoordinateSections hτ hτone (((∑ i, marks i) + a) / 3) i).property⟩

@[simp] theorem sourceCoordinateSections_val {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (marks : Fin 9 → ℝ) (a : ℝ) (i : Fin 3) :
    (sourceCoordinateSections hτ hτone marks a i).val =
      actualCoordinateFunctions hτ hτone (((∑ j, marks j) + a) / 3) i := rfl

end Nagata.W06.TorusConfiguration

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Nagata
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nagata's inequality for very general complex plane configurations; Equivalence of homogeneous-coordinate and effective-cycle statements
-/

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.ProjectiveGeometry Nagata.W16
open scoped BigOperators

/-- Full strict simultaneous target on genuine nonzero effective curve cycles.
No square-only, equal-multiplicity, degree, or reducedness restriction is added. -/
def FullNagataCurves : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ C : EffectivePlaneCurve, ∀ m : Fin r → ℕ,
          (∀ i, curveMultiplicityAtLeast C (p.val i) (m i)) →
          (∑ i, (m i : ℝ)) < (curveDegree C : ℝ) * Real.sqrt (r : ℝ)

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.ProjectiveGeometry
open scoped BigOperators

/-- One exceptional union handles every genuine effective curve and every
unequal nonnegative multiplicity vector. All positive degrees, reducible curves
and repeated components remain quantified. -/
def FullNagataEffectiveCurves : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ C : EffectivePlaneCurve, ∀ m : Fin r → ℕ,
          (∀ i, m i ≤ Nagata.W15.curveOrdinaryMultiplicity C (p.val i)) →
          (∑ i, (m i : ℝ)) < (curveDegree C : ℝ) * Real.sqrt (r : ℝ)

end Nagata.Workers.W10

end
end

end OAI
end


