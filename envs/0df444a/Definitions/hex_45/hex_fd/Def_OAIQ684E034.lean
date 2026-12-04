-- Prove2me | Definitions.hex_45.hex_fd.Def_OAIQ684E034
-- name    : OAIQ684E034
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:33:22.743809+00:00
-- url     : https://prove2.me/theorems/45fd9f40-2087-500a-b429-72b186cfac89
-- title:
--   Definitions bundle OAIQ684E034 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 48 declarations of OpenAI's Lean: 28 definitions, 3 inductive types or structures and 17 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.passVisit`, `OAI.Computability.MultitapeWeakETH.NativeGrid.replay`, `OAI.Computability.MultitapeWeakETH.NativeGrid.visitor`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.bank`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.arguments`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.baseExpr`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.diagonalExpr`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.encode`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.field`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.guard`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.packet`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.party`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.siteExpr`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.width`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.widthExpr`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.Level`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.Level.head`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.SiteArguments.Ready`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.SiteArguments.buffers`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.external`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.rowMotif`, `OAI.Computability.VPVNP.CompressorRecords.BlockGroups.shrink`, `OAI.Computability.VPVNP.CompressorRecords.BlockGroups.shrinkWindow`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.abWindow`, `OAI.Computability.VPVNP.CompressorRecords.PublishedHeads.Ready`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.placementWord`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.counts`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.rows`, `OAI.Computability.VPVNP.PairSimulation.MapResidentRows.entry`, `OAI.Computability.VPVNP.PairSimulation.ShrinkAB.Physical.members`, `OAI.Computability.VPVNP.PairSimulation.ShrinkAB.Physical.row`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryVisit`, `MultitapeWeakETH_RefreshDiagonal`, `MultitapeWeakETH_RefreshRecipe`, `MultitapeWeakETH_Replay`, `MultitapeWeakETH_ShrinkDemandAddress`, `MultitapeWeakETH_ShrinkSiteArguments`, `MultitapeWeakETH_SupplyCoordinates`, `MultitapeWeakETH_SwitchBanks`, `VPVNP_CompressorBlockGroups`, `VPVNP_CompressorBlockHeadWindows`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedPreimages`, `VPVNP_CompressorShrinkABSliceWindow`, `VPVNP_PairNodeArguments`, `VPVNP_PairShrinkABFrameAddress`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairSimulationHistoryBounds`, `VPVNP_PairSimulationMapResidentRows`, `VPVNP_PairSimulationNodeFieldSpace`.
--
--   **Imports.** It imports the bundles `OAIQ684E009`, `OAIQ684E010` and `OAIQ684E011` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E014`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_61.hex_fe.Def_OAIQ684E009
import Definitions.hex_bb.hex_ed.Def_OAIQ684E010
import Definitions.hex_12.hex_2a.Def_OAIQ684E011

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling current-level formulas to native row planners

Expressions can read the level pointer, the five controller ports, and memory
at computed addresses. The compiler allocates disjoint output registers and
reuses a bounded scratch interval between formulas. Natural literals are
synthesized from their binary digits using word additions. Every read finishes
before the row writer installs its first field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open scoped Fin.CommRing

variable {w r g : ℕ}

theorem recipe_words (P : Phase g) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    P.recipe.words pub s m = P.words pub s m := by
  simp only [Recipe.words, Recipe.fields, Phase.words, List.map_cons, List.map_ofFn]
  change P.recipe.values pub s m (P.out (0 : Fin (g+3)).succ) ::
    P.recipe.values pub s m (P.out (0 : Fin (g+2)).succ.succ) ::
    P.recipe.values pub s m (P.out (0 : Fin (g+1)).succ.succ.succ) ::
    List.ofFn (fun i : Fin g ↦ P.recipe.values pub s m (P.out i.succ.succ.succ.succ)) = _
  simp only [eval_out, Phase.formulas, Fin.cons_succ, Fin.cons_zero, Expr.eval]

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistoryBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the binary stream at a final vertex

Only locally summed fields contribute bits at an internal history node.
The other bits belong to the placement-fiber children. This gives the
same recursion as the occurrence count in Theorem 7.1, with the maximum
per-record or initial-validator bit length as its multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords Compression
open scoped Classical

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A} {N Y : Network}

section Slots

variable {a b g n : ℕ} (X : State a g)

theorem stateHalf_length (u : X.network.Site) (src : Order {e // u = X.network.src e})
    (dst : Order {e // u = X.network.dst e}) (h : X.network.Half u) :
    ((half X.network u src dst (statePayload X)).encode h).length =
      ∑ dir : Bool, ∑ j, X.halfWidth u dir j := by
  rw [half_length]
  simp only [statePayload_length]
  rw [Fintype.sum_bool, Nat.add_comm (∑ j, X.halfWidth u true j)]
  congr 1
  · symm
    apply Fintype.sum_equiv (outgoingOrder X u).entries
    intro j
    rfl
  · symm
    apply Fintype.sum_equiv (incomingOrder X u).entries
    intro j
    rfl

end Slots

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consecutive score, placement and role arrays for a selected shrinking term

The two scores and the chosen layout follow the actual motif term rows.
Four old-position columns then contain the selected placement, and four
words per absolute old arc contain its demand-role record.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedArena

open Compression BurstRAM
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable (termBase stride : Word w)

/-- Machine-word address of the start of placement column `t`, spaced by the number of old
positions. -/
def placementWord (t : Fin 4) : Word w := Fin.ofNat _ (placementBase X termBase stride+t.val*positions X)

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The private argument buffer for a descriptor node

One contiguous interval per node holds its outgoing half-wire bits followed
by its incoming half-wire bits. An incoming slot looks up the width of the
matched outgoing arc. The two half-wires are independent in a child guess,
including when the graph has parallel arcs or loops. A child later reads
exactly the private words that its parent filled.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open BurstRAM BurstRAM.PrivateRAM Compression LocalHistory CompressorRecords
open scoped Fin.CommRing

variable {a g : ℕ} (X : State a g) (u : X.network.Site)

theorem packed_length (h : X.network.Half u) :
    (packed X u h).length = ∑ dir : Bool, ∑ j, X.halfWidth u dir j := by
  rw [packed_eq_encode, stateHalf_length]

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationNodeFieldSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word capacity of the private DFS argument frames

Section 13 indexes a private argument interval by the absolute address of its
DFS row. The row lies in the selected branch's descriptor region, while the
stride only needs to accommodate the two sets of half-wire fields of a single
site. Bounding both before choosing the branch gives a live-word bound on the
product of row address and stride, including all offsets used by the map
entry readers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open CursorBounds CursorNetwork Compression CompressorRecords TraversalRows Filter
open MotifBlocks MotifConversion MotifSelector MotifGrid

variable {a g : ℕ}

/-- All the independent half-wires at a vertex fit in two degree-sized rows
of maximum-width slots. -/
theorem packed_length_le (X : State a g) (v : X.network.Site) (h : X.network.Half v) :
    (packed X v h).length ≤ 2 * (2 ^ a) * X.maxWireWidth := by
  rw [packed_length]
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : Fin (2 ^ a), X.maxWireWidth :=
      Finset.sum_le_sum fun dir _ ↦ Finset.sum_le_sum fun j _ ↦ X.halfWidth_le_max v dir j
    _ = _ := by simp [two_mul, Nat.add_mul]

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-pass native preimage directory following the selected role rows -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM PrimedStackRAM SelectedArena
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

/-- Encode the base address of the selected preimage count column as a machine word. -/
def counts : Word w := Fin.ofNat _ (countStart X term stride)
/-- Encode the base address of the selected preimage rows as a machine word. -/
def rows : Word w := Fin.ofNat _ (rowStart X term stride)

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Windows for source runs in the online descriptor script

Each native source trace occupies a contiguous range in the fixed block.
The windows identify the worker for each visit and its ordinal among all
the heterogeneous substeps. They can be applied to the source packets
without numbering the repeated instances of the same instruction table by hand.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockGroups

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The window occupied by shrinking step `i` in the complete block script. -/
def shrinkWindow (i : Fin S.steps) : Window (BlockProgram.script B) (BlockProgram.shrink B i) :=
  ⟨BlockIndex.earlier B i,BlockIndex.later B i,BlockIndex.split_block B i⟩

/-- Locate one of the twelve visit groups of a shrinking step in the global script. -/
def shrink (i : Fin S.steps) (j : Fin 12) : Window (BlockProgram.script B)
    ((parts B i)[j.val]'j.isLt) :=
  within (shrinkWindow B i) (parts B i) (parts_flatten B i) j

end CompressorRecords.BlockGroups

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four DFS publication windows of a compression block

A shrinking block publishes four term operands and fourteen addresses.
The refresh publishes four term operands and the next level address.
Every group runs at its occurrence in the global online script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner Schedule SourceTransport Compression
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (m : Memory w)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt

/-- The controller words on entry to a publication group. -/
structure Ready : Prop where
  block : t < blocks
  room : endAddress L < 2^w
  rows : m (pt).rows.val = (directoryRows L : Word w)
  pitch : m (pub 1-1).val = (levelWords L : Word w)
  clock : SourceOnline.scanCap prog 7 ≤ cap

end CompressorRecords.PublishedHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldHalfAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stored old half-wires at the four shrink demand endpoints

At A and B each demand coordinate uses the old wire and bit selected by
the common bundle ordering. At C and D it uses the original unsplit wire.
The incoming pointer is at the actual target and its incoming slot. All
four reads allow arbitrary independent child half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkOldHalves

open Compression Compression.PackingData LocalHistory NodeArguments BurstRAM DFS
open scoped Fin.CommRing

variable {a g w endAddr : ℕ} (X : State a (packingLaneBits a g))
local notation "old" => X.packingData.oldWireNetwork X.packingWidth
local notation "I" => X.packingInputIso


variable (layout : Bool)

variable {A : Arena} {nodes : X.network.Site → ℕ} {priv : Word w → Word w}

namespace Physical

open CompressorRecords CompressorRecords.PhaseRecipe BurstRAM.PrivateRAM
open CompressorRecords.PortRefresh.ArgumentAddress

variable (H : Header) (T : IncidenceDirectory w) (A : Arena)
variable (layer stride : ℕ) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)

/-- Evaluation of the physical expression yields the old half-wire pointer
at the real descriptor address of this endpoint's child. -/
theorem field_eq (stored : H.Stored T A layer stride pub state mem) (cols : T.ActualColumns X mem)
    (capacity : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
    (degreeFits : 2 ^ a < 2 ^ w) (e : (old).Edge) (arc : Expr)
    (ha : arc.eval pub state mem = IncidenceDirectory.actualPort X ((I).edge e)) (dir : Bool) :
    (H.field (2 ^ a) arc dir).eval pub state mem = CursorRAM.encode w
      (address X A (fun u ↦ layer + stride * siteOrdinal X u) e dir) := by
  let u := (I).site (position X e dir)
  let j := slot X e dir
  let p := H.port arc dir
  let E := H.input (2 ^ a) p
  let n := siteOrdinal X u
  have word := port_eq X H T A layer stride pub state mem stored cols e arc ha dir
  rw [IncidenceDirectory.actualPort_number] at word
  have idFit := (IncidenceDirectory.actualOrder X (u,j)).isLt.trans_le capacity
  have val : (p.eval pub state mem).val = n * 2 ^ a + j.val := by
    rw [show p.eval pub state mem = _ from word]
    exact (Nat.mod_eq_of_lt idFit).trans (IncidenceDirectory.actualOrder_val X (u,j))
  have dval : ((CursorRAM.encode w (2 ^ a))).val = 2 ^ a := Nat.mod_eq_of_lt degreeFits
  have split := unpack (p.eval pub state mem) (CursorRAM.encode w (2 ^ a)) n j.val
    (by rw [dval]; exact val) (by rw [dval]; exact j.isLt)
  have quotient : (p.div (.lit (2 ^ a))).eval pub state mem = CursorRAM.encode w n :=
    word_of_val split.1
  have remainder : (p.mod (.lit (2 ^ a))).eval pub state mem = CursorRAM.encode w j.val :=
    word_of_val split.2
  have rep : Represents pub state mem E X u T A (layer + stride * n) := {
    arena := stored.arenaBase
    stride := stored.arenaStride
    node := by
      change H.layerBase.eval pub state mem +
        H.layerStride.eval pub state mem * (p.div (.lit (2 ^ a))).eval pub state mem = _
      rw [stored.layerBase, stored.layerStride, quotient]
      apply Fin.ext
      change (_ + _ * _ : Word w).val = (layer + stride * n) % _
      simp only [CursorRAM.encode, Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_add_mod,
        Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
    site := quotient
    actualIn := stored.actualIn
    width := stored.width }
  exact eval_field rep cols dir _ j degreeFits remainder

end Physical

end PairSimulation.ShrinkOldHalves

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkABFrameAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical pointers for the AB operand copies

The resident map supplies its dense motif ordinal. Dividing this by the
number of AB pieces selects a thick-wire list, in the order actually written
by the preimage scan. Its old arc ID locates the independent child half. The
rank at that same ID selects the source-major slice frame in the bundle bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkAB.Physical

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists ShrinkSliceArrays
open scoped Fin.CommRing

variable {w a g : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "d" => 2 ^ a
local notation "c" => Shrink.colors a
local notation "arcs" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "arcCount" => Fintype.card X.Base * 2 ^ (packingLaneBits a g) * d
local notation "bundleCount" => (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * d
local notation "count" => 2 ^ c * d / 4
local notation "pieces" => pieceCount d c

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkAB.Physical.instDecidableEqBase
/-- Convert a fixed loop ordinal to the old thick arc encountered by the
original ID list. This is a bijection even if the key ordering differs. -/
noncomputable def members (arcFit : arcCount ≤ 2 ^ w)
    (bucketFit : bundleCount + bundleCount ≤ 2 ^ w)
    (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port X.Base (BitWord (Shrink.J a)) (BitWord g) d) :
    Fin count ≃ (P).ThickFiber b :=
  let size := arcList_length (P) arcs sites (State.two_le_packingColors a) arcFit bucketFit (.inl b)
  ((finCongr size.symm).trans (ordinalEquiv (P) arcs sites arcFit bucketFit (.inl b))).trans
    (thickEquiv (P) b)

variable (h : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (q : Fin 6 → Word w) (s : Fin 5 → Word w) (first dest : ℕ)

variable {q s first dest}
variable (m : X.packingData.Motif) (stored : h.Stored X pub state mem q s first dest m)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)
local notation "b" => X.packingData.bundle m
local notation "port" => portIndex sites b
local notation "fiber" => Subtype.mk m (Eq.refl b)

variable (i : Fin (2 ^ (Shrink.colors a) * 2 ^ a / 4))
local notation "t" => members X arcFit bucketFit b i

theorem actual_id (e : BundleKeys.OldArc X.Base a g) :
    Fin.ofNat (2 ^ w) (arcs e).val =
      IncidenceDirectory.actualPort X (packingInputEdges X.Base a g e) := by
  rw [BundleKeys.oldArcOrder_val, Shrink.oldNumber_original]
  rfl

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)

include stored pieceFit in
theorem old_id (reg : RowRegions q) (nrows : (q 2).val = bundleCount + bundleCount)
    (cap : count ≤ (q 4).val) (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount) :
    (h.arc pieces i.val).eval pub state mem = IncidenceDirectory.actualPort X
      (packingInputEdges X.Base a g (t).1.1) := by
  let v : Word w := Fin.ofNat _ (bucketIndex sites (.inl b)).val
  have vw : v.val = (bucketIndex sites (.inl b)).val :=
    Nat.mod_eq_of_lt ((bucketIndex sites (.inl b)).isLt.trans_le bucketFit)
  have below : v < q 2 := by
    change v.val < (q 2).val
    rw [vw, nrows]
    exact (bucketIndex sites (.inl b)).isLt
  have vport : CursorRAM.encode w (port).val = v := rfl
  have coord := (coordinates X h pub state mem m stored pieceFit).1.trans vport
  change mem ((h.lists.eval pub state mem + (h.bundle pieces).eval pub state mem *
    h.listStride.eval pub state mem) + (i.val : Word w)).val = _
  rw [stored.lists, stored.listStride, coord]
  change mem ((rowAt q v) + (i.val : Word w)).val = _
  have endRow := row_fits reg below
  have valid : (rowAt q v).val + i.val < 2 ^ w := by have := i.isLt; omega
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt valid]
  have size := arcList_length (P) arcs sites (State.two_le_packingColors a)
    arcFit bucketFit (.inl b)
  let j := Fin.cast size.symm i
  have read := (filled.rows v below).2 j
  have he := ordinalEquiv_id (P) arcs sites arcFit bucketFit (.inl b) j
  exact read.trans (he.trans (actual_id X (t).1.1))

include stored pieceFit in
theorem old_rank (reg : RowRegions q) (nrows : (q 2).val = bundleCount + bundleCount)
    (cap : count ≤ (q 4).val) (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites s mem
      X.packingWidth) :
    (Expr.load (h.rankBase.add (h.arc pieces i.val))).eval pub state mem =
      CursorRAM.encode w (X.shrinkOrder b (t)).val := by
  have arc := old_id X h pub state mem m stored arcFit bucketFit pieceFit i reg nrows cap filled
  change mem (h.rankBase.eval pub state mem + (h.arc pieces i.val).eval pub state mem).val = _
  rw [stored.rankBase, arc, ← actual_id]
  have rank := ranked.ranks (t).1.1
  rw [BundleWidthScatter.rank_thick (P) X.shrinkNumber X.shrinkOrder (t)] at rank
  exact rank


variable {thick ab : Fin 5 → Word w}

local notation "bank" => ShrinkABSliceTable.bank (w := w) first count pieces (Fin.val port)

include stored pieceFit in
theorem frame_address (reg : RowRegions q) (nrows : (q 2).val = bundleCount + bundleCount)
    (cap : count ≤ (q 4).val) (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites s mem
      X.packingWidth)
    (alloc : ShrinkABSliceTable.Layout thick ab bundleCount count pieces first) :
    (h.frame count pieces i.val).eval pub state mem =
      CursorRAM.encode w (ShrinkAB.frame (P) X.shrinkNumber X.shrinkOrder fiber bank (t)) := by
  obtain ⟨bundle, part⟩ := coordinates X h pub state mem m stored pieceFit
  have r := old_rank X h pub state mem m stored arcFit bucketFit pieceFit i
    reg nrows cap filled ranked
  change (h.banks.eval pub state mem + (h.bundle pieces).eval pub state mem *
    CursorRAM.encode w (IndexedStarts.capacity count pieces) +
      CursorRAM.encode w (count + pieces)) +
    CursorRAM.encode w 3 * ((Expr.load (h.rankBase.add (h.arc pieces i.val))).eval pub state mem *
      CursorRAM.encode w pieces + (h.piece pieces).eval pub state mem) = _
  rw [stored.banks, bundle, part, r]
  simp only [enc_mul, enc_add, ShrinkAB.frame, ShrinkABSliceTable.bank_val alloc, Nat.add_assoc]


variable (arena : NodeArguments.Arena) (nodes : X.network.Site → ℕ) (layout dir : Bool)
local notation "abSite" => ShrinkOldHalves.abSite X m dir
variable (x : X.packingData.PlacedHalf X.packingWidth layout (ShrinkOldHalves.abSite X m dir))
local notation "data" => ShrinkOldHalves.abData X layout m dir x
local notation "slice" =>
  X.packingData.demandSlice X.shrinkNumber X.shrinkOrder X.packingWidth b t fiber

/-- Logical copy at the actual old-ID row index. Its source and target offsets
refer to the same thick-rank / motif-rank frame as the pointer calculation. -/
noncomputable def row : ResidentColumn.Row :=
  ⟨ShrinkOldHalves.address X arena nodes (t).1.1 dir, dest,
    ShrinkAB.frame (P) X.shrinkNumber X.shrinkOrder fiber bank (t),
    (slice).sourceOffset, (slice).targetOffset,
    ShrinkAB.copyBits (P) X.shrinkNumber X.shrinkOrder X.packingWidth fiber data (t)⟩

open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkAB (frame_fit)

set_option maxHeartbeats 800000 in
-- Reduce the typed slice coordinate through the numbered old arc and field widths.
theorem reads {endAddr : ℕ} (priv : Word w → Word w)
    (ready : ShrinkOldHalves.PlacedPackets X layout arena nodes priv abSite x endAddr) :
    (row X m arcFit bucketFit i arena nodes layout dir x (first := first) (dest := dest)).reads
      priv := by
  intro j
  have len : (row X m arcFit bucketFit i arena nodes layout dir x
      (first := first) (dest := dest)).bits.length = (slice).length := List.length_ofFn
  let k : Fin (slice).length := ⟨j.val, len ▸ j.isLt⟩
  have bit := ShrinkOldHalves.read_ab X layout m dir ready (t)
    ⟨(slice).sourceOffset + j.val,
      ShrinkAB.source_bound (P) X.shrinkNumber X.shrinkOrder X.packingWidth fiber (t) k⟩
  simpa only [row, ShrinkAB.copyBits, List.getElem_ofFn, Nat.add_assoc] using bit

end PairSimulation.ShrinkAB.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native AB visits in the fixed shrinking script

The AB section starts after the thirty-six demand and selection visits and
the twelve resident-list visits. Its scalar expressions read the current
level header before the scratch region. Every source stage therefore uses
the operands evaluated from its own chronological input memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs DescriptorSpace SourceTransport
open ShrinkABSliceRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

local notation "A" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0
local notation "AB" => BlockProgram.arena B i.val 1

/-- The contiguous window of AB intersection visits in the fixed script for this shrinking
substep. -/
abbrev abWindow : Window A (intersections i O AB) := BlockGroups.shrink B i 6

end CompressorRecords.BlockSlices

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Replay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic replay of the outer sum from binary branch tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM BranchSegments Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

variable {w : ℕ}
  {Q : Type}
  (P : BurstRAM.Program w Q)
  (fuel : ℕ)
  (st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (m : Memory w)

/-- Decode actual call tapes, require canonical zero padding, execute the
fixed table on those tapes, and retain its halting reports. -/
def replay (input : List Bool) : Option (List (Report w)) := do
  let (tapes, tail) ← ProgramEncoding.readRecords input
  if tail ≠ List.replicate tail.length false then none else
  let logs ← runSegment P fuel st m tapes
  if endState st logs = none then some logs else none

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the refresh width table and its two packet reads -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM CompressorRecords PhaseRecipe Compression
open Compression.Refresh PortRefresh OperandInputs StackInterpreter NativeGrid TerminalWords

open scoped Fin.CommRing
noncomputable section
variable {A : Type} [Codec A]

def encode {w : ℕ} (ctx : A) (C : LevelRecipe.Context w) (old new : Bits.Word) (cap : ℕ) : Query A :=
  (((ctx,wordBits C.state),pack (wordBits ∘ C.pub)),(old,new),tally cap)

variable (read : A × Bits.Word → Bits.Word) (hr : Poly read)

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "shape₀" => RefreshBlockPlan.shape B
local notation "I" => input shape₀
local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent
local notation "Id" => MapFrameFields.FieldId D H
local notation "ties" => RefreshBlockPlan.order B

def siteExpr := ArgumentSite.portIndex D (I).parent.siteOrd (I).lanes

def widthExpr (f : Id) := MapFrameFields.storedWidth ties (shape₀).stride I f

def baseExpr (f : Id) := MapFrameFields.base S.graph.toSlotGraph S.degree_bounds.2 I f

def packet (f : Id) (x : Query A) : Bits.Word :=
  match f with
  | .inl (false,_) => x.2.1.1
  | _ => x.2.1.2

variable (eval : Expr → Query A → Bits.Word) (ep : ∀ e, Poly (eval e))

def party (x : Query A) := finitePort S.portExponent (eval (siteExpr B) x)
def width (f : Id) (x : Query A) := capped (eval (widthExpr B f) x,x.2.2)
def field (f : Id) (x : Query A × Tally) := OperandSpan.span ((packet f x.1,eval (baseExpr B f) x.1),x.2)

def arguments := MotifFields.bufferInput B.refresh (party B eval)
  (fun d => width B eval (.inl (false,d))) (fun e => width B eval (.inr (false,e)))
  (fun e => field B eval (.inl e)) (fun e => field B eval (.inr e))

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapResidentRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a shrinking map occurrence and its demand-grid point

The count and ID arrays published in the old level's header at offsets 34
and 35 are indexed by packed site. Each ID has the dense motif ordinal
as its quotient by six and the party as its remainder. The quotient indexes
the term table published at offsets 36 and 37, whose first word selects
the demand-grid point for that occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.MapResidentRows

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData CompressorRecords LocalHistory
open MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The motif and party of a position in a packed site’s ordered map row. -/
abbrev entry (layout : Bool) (site : Site X) (r : Fin (order X layout site).length) :=
  ((order X layout site).entries r).val

theorem length_eq (layout : Bool) (site : Site X) : (order X layout site).length = capacity a := by
  change Fintype.card {e : X.packingData.Motif × Fin 6 //
    site = X.packingData.shrinkPartySite layout e.1 e.2} = _
  exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans
    (ShrinkHistoryRows.map_count X layout site)

variable {layout : Bool} {p : Fin 6 → Word w} {mem : Memory w}

set_option maxHeartbeats 1200000 in
/-- A site ordinal indexes the ordered fiber. The word stored there is
the global motif-and-party ordinal, even if several parties share the site. -/
theorem id_read (rows : Directory X layout p mem) (rowSize : (p 4).val = capacity a)
    (fit : (ShrinkHistoryRows.mapOrder X).length ≤ 2^w) (site : Site X)
    (r : Fin (order X layout site).length) :
    (mem ((p 5).val + (siteIndex X site).val * capacity a + r.val)).val =
      (ordinal X (entry X layout site r).1).val * 6 + (entry X layout site r).2.val := by
  let e := entry X layout site r
  let i := (ShrinkHistoryRows.mapOrder X).entries.symm e
  have h := congrArg Fin.val (rows.idAt site r)
  rw [rowSize] at h
  exact h.trans ((Nat.mod_eq_of_lt (i.isLt.trans_le fit)).trans
    (ShrinkResidentLayout.map_id X e.1 e.2))

end PairSimulation.MapResidentRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkDemandAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Old demand addresses for child packets indexed by site ordinal -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open VPVNP BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation ShrinkBlockInputs MapResidentRows NodeArguments
open scoped Classical Fin.CommRing
noncomputable section

variable {k : Type}
  [_root_.Field k]
  {S : BlockSchedule k}
  (B : S.Templates)
  (i : Fin S.steps)
  {g w : ℕ}
  (X : State (a i) (packingLaneBits (a i) g))
  (sel : SelectedScore.Selection B X)
  (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (positions blocks n cur : ℕ)
  (mem : Memory w)

variable (stored : CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem)
  (v : Site X)
  (j : Fin (order X (SelectedFinish.chosen B X sel) v).length)
  (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (owner : p 0 = ((siteIndex X v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (index : p 1 = (j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
/-- The typed motif component of a resident directory entry. -/
def rowMotif {a g : ℕ} (Y : State a (packingLaneBits a g)) (layout : Bool) (v : MapResidentRows.Site Y)
    (j : Fin (MapResidentRows.order Y layout v).length) : Y.packingData.Motif :=
  (MapResidentRows.entry Y layout v j).1

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSiteArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A selected resident's physical operand banks and typed local arguments -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows
open scoped Classical Fin.CommRing
noncomputable section

def external {D : Type} (read : D × Bits.Word → Bits.Word) (q : Buffers D × Bits.Word) :=
  read (q.1.1.1.1,q.2)

theorem external_poly {D : Type} [Codec D] {read : D × Bits.Word → Bits.Word} (hr : Poly read) : Poly (external read) :=
  (show Poly (fun q : Buffers D × Bits.Word => (q.1.1.1.1,q.2)) by fun_prop).compose hr

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

variable {B i} {g : ℕ} (z : SiteArguments B i g)

def SiteArguments.buffers {D : Type} (ctx : D) (w : ℕ) : Buffers D :=
  let h := ShrinkHiddenSlots.rows z.state (SelectedFinish.chosen B z.state z.choice)
    (ShrinkPreparedCall.width B.shrink z.state z.choice) z.owner z.hidden
  (((ctx,NamedPackets.placedBank z.state _ z.owner z.children z.old w),
    packed (z.state.shrinkNext B.shrink (S.shrink i) z.choice) z.owner z.parent),
    h.map (fun r => wordBits (r.1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),h.map Prod.snd)

/-- Address parameters of the retained level and the native memory containing its records. -/
structure Level (w : ℕ) where
  base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w
  positions : ℕ
  blocks : ℕ
  n : ℕ
  cur : ℕ
  memory : Memory w

variable {w : ℕ} (d : Level w)

def Level.head (B : S.Templates) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w :=
  ((levelStart (BlockProgram.layout B d.base.val d.positions d.blocks) d.cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)

/-- Native payload and size bounds used uniformly over the entire resident row. -/
structure SiteArguments.Ready : Prop where
  data : CompiledResident.ShrinkPayload B d.base d.positions d.blocks d.n d.cur i z.state z.choice d.memory
  positions : z.state.positions ≤ d.n
  degree : 2^(a i) ≤ d.n
  nextDegree : 2^(b i) ≤ d.n
  width : z.state.maxWireWidth ≤ d.n
  nextWidth : (z.state.shrinkNext B.shrink (S.shrink i) z.choice).maxWireWidth ≤ d.n
  factor : fieldFactor B.shrink * (z.state.maxWireWidth+1) ≤ d.n*d.n
  positive : 1 ≤ d.n
  room : 2*d.n*d.n*d.n < 2^w

theorem SiteArguments.space (h : z.Ready d) :
    (siteOrder z.state).length ≤ 2^w ∧ 2*d.n*d.n < 2^w ∧
    (siteOrder z.state).length * (2*d.n*d.n) ≤ 2^w ∧ z.state.maxWireWidth ≤ d.n*d.n ∧ d.n*d.n < 2^w := by
  have ord : (siteOrder z.state).length = z.state.positions := by
    change (siteOrder z.state).length = Fintype.card z.state.network.Site
    simpa only [Fintype.card_fin] using Fintype.card_congr (siteOrder z.state).entries
  have sq := Nat.le_mul_of_pos_right d.n h.positive
  have twice : d.n*d.n ≤ 2*d.n*d.n := by rw [Nat.mul_assoc]; omega
  have cube := Nat.le_mul_of_pos_right (2*d.n*d.n) h.positive
  have sf := cube.trans_lt h.room
  rw [ord]
  exact ⟨h.positions.trans (sq.trans (twice.trans sf.le)),sf,
    ((Nat.mul_le_mul_right _ h.positions).trans_eq (Nat.mul_comm ..)).trans h.room.le,
    h.width.trans sq,twice.trans_lt sf⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SupplyCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The incident supply coordinates of a selected resident map -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication VPVNP Compression Compression.ShrinkMotif NetworkKernel PairSimulation
open LocalHistory MapResidentRows MotifEntry NodeArguments
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkPartyNative (movedHalf)
open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_absorbed)
open scoped Classical
noncomputable section

theorem packed_atSite {a g : ℕ} (X : State a g) {u v : X.network.Site} (h : u = v)
    (z : X.network.Half u) : packed X v (atSite h z) = packed X u z := by cases h; rfl

theorem bits_eq {n : ℕ} (x : Fin (2^n)) : inputBits x = RAMSerialization.wordBits n x := by
  funext i
  exact LiveHeader.testBit_wordBits _ _

variable {a b g pad : ℕ} (X : State a (packingLaneBits a g)) (layout : Bool) (subdiv : Fin 4 → ℕ)
    (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
    {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2^a)))}
    (I : X.packingData.ShrinkIndex layout subdiv next (2^b) pad) (pos : ∀ t, 0 < subdiv t)
    (m : X.packingData.Motif) (j : Fin 6)
local notation "P" => X.packingData
local notation "width" => (fun m t => widths m (layout,t))
local notation "Y" => X.shrinkOutputState layout subdiv width I

set_option maxHeartbeats 1300000 in
/-- The layout selects the parent packet or common hidden field independently
at each end. These are the six-party matrix's original binary coordinates. -/
theorem supply_coordinates (v : Site X) (loc : (P).shrinkPartySite layout m j = v)
    (h : Placed ((P).shrinkInternalOwner layout) (internalLabel widths layout) v)
    (z : (Y).network.Half v) (bits : Bool → (Bool × Fin 4) → Bits.Word)
    (shared : ∀ dir t (hit : j = ShrinkHiddenSlots.party layout t dir),
      let own := (loc.symm.trans (congrArg ((P).shrinkPartySite layout m) hit)).trans
        (ShrinkHiddenSlots.party_owner X layout m t dir)
      bits dir (!layout,t) = List.ofFn (RAMSerialization.wordBits _ (h (m,t) own)))
    (surviving : ∀ dir t (hit : j = ShrinkSurvivingOperands.party layout t dir),
      let own := (loc.symm.trans (congrArg ((P).shrinkPartySite layout m) hit)).trans
        (ShrinkSurvivingOperands.party_site X layout m t dir)
      bits dir (layout,t) = List.ofFn (ShrinkSurvivingOperands.operand X layout subdiv width I pos m t dir (atSite own z))) :
    let arg := (P).shrinkLocalSupplyArg layout subdiv widths I pos m j (loc.symm ▸ h) (loc.symm ▸ z)
    (∀ e (hit : j = supply.src e), bits false e = List.ofFn (inputBits (arg.1 e hit))) ∧
    (∀ e (hit : j = supply.dst e), bits true e = List.ofFn (inputBits (arg.2 e hit))) := by
  subst v
  constructor
  · rintro ⟨l,t⟩ hit
    subst j
    by_cases active : l = layout
    · subst l
      have live := surviving false t rfl
      have word := ShrinkSurvivingOperands.mapColumn_bits X layout subdiv I pos m t widths false h z
      exact live.trans (congrArg List.ofFn (word.symm.trans (bits_eq _).symm))
    · obtain rfl := Bool.eq_not_of_ne active
      simp only [PackingData.shrinkLocalSupplyArg,readSupplyEnd,layoutCases_absorbed,bits_eq]
      exact shared false t rfl
  · rintro ⟨l,t⟩ hit
    subst j
    by_cases active : l = layout
    · subst l
      have live := surviving true t rfl
      have word := ShrinkSurvivingOperands.mapColumn_bits X layout subdiv I pos m t widths true h z
      exact live.trans (congrArg List.ofFn (word.symm.trans (bits_eq _).symm))
    · obtain rfl := Bool.eq_not_of_ne active
      simp only [PackingData.shrinkLocalSupplyArg,readSupplyEnd,layoutCases_absorbed,bits_eq]
      exact shared true t rfl

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four physical banks in an original switch's half-wire packet -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (ha : 2 ≤ 2^a)
variable (v : site m g)
variable (h : (state stages a g l).network.Half v)

/-- The source packet has two independent outgoing banks and two independent incoming banks. -/
def bank (dir port : Bool) (i : Fin (2^l)) : Bool :=
  NodeArguments.fieldBits (state stages a g l) v h dir (selected ha port) (i.cast (usedWidth (l:=l) stages ha v dir port).symm)

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisit
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tape visitor for the three chronological witness roles -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

/-- Read child packets before invoking the stage-specific kernel on the remaining suffix. -/
def passVisit (children : HistorySite × Bits.Word → Option ChildResult) (kernel : Kernel) (q : NodeQuery) :=
  (children (q.1.1,q.2)).bind fun a => atNode kernel (q,a)

/-- Layer zero queries the encoded formula. A successor layer reads the previous
pass and selects its kernel by the pass index modulo the schedule period. -/
def visitor {stages : ℕ} (K : ℕ) (children : HistorySite × Bits.Word → Option ChildResult)
    (shrinking : Fin stages → Kernel) (refresh : RefreshQuery → Option (List Tally)) : Visit VisitContext := fun q =>
  bif q.1.2.1.1.isEmpty then leaf K q else
    passVisit children (fun x => dispatch shrinking (refreshKernel refresh) (x.1.1.1.2,x)) (earlier q)

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshDiagonal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two bit-string comparisons in a refresh entry -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM CompressorRecords PhaseRecipe Compression Compression.Refresh
open Compression.DegreeRefresh PortRefresh OperandInputs NewSlots StackInterpreter TerminalWords
open PairSimulation NodeArguments RefreshMapOperands NetworkKernel
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (eval : Expr → Query A → Bits.Word) (ep : ∀ e, Poly (eval e))

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

def diagonalExpr := DiagonalFrame.fields (2^S.portExponent) (refreshSlots S.degree_bounds.2 (Sum.inl 0))
  (input (RefreshBlockPlan.shape B))

def guard (x : Query A) :=
  compareSpan eval (diagonalExpr B 0) (diagonalExpr B 1) (diagonalExpr B 2) x &&
  compareSpan eval (diagonalExpr B 3) (diagonalExpr B 4) (diagonalExpr B 5) x

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end


