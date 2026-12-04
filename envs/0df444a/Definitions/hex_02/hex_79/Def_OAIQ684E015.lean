-- Prove2me | Definitions.hex_02.hex_79.Def_OAIQ684E015
-- name    : OAIQ684E015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:36:25.062504+00:00
-- url     : https://prove2.me/theorems/02797e91-5b9f-56ba-8a6a-e2705d0340b6
-- title:
--   Definitions bundle OAIQ684E015 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 7 declarations of OpenAI's Lean: 2 definitions and 5 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.liftShrink`, `OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands.nativeFill`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: [`MultitapeWeakETH_HistoryShrink`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/HistoryShrink.lean), [`MultitapeWeakETH_HistoryShrinkReader`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/HistoryShrinkReader.lean), [`VPVNP_CompressorShrinkScheduledRetention`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkScheduledRetention.lean), [`VPVNP_CompressorSourceOnline`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorSourceOnline.lean), [`VPVNP_PairShrinkHiddenParser`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairShrinkHiddenParser.lean), [`VPVNP_PairShrinkSurvivingOperands`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairShrinkSurvivingOperands.lean).
--
--   **Imports.** It imports the bundle `OAIQ684E035` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E018`, `OAIQ684E019`, `OAIQ684E020` and `OAIQ684E036`; the statements `OAI.Computability.MultitapeWeakETH.NativeGrid.refresh_level_spec`, `OAI.Computability.VPVNP.CompressorRecords.RefreshBefore.run`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.build_split`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.groupCost_append`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.groupCost_split_selector`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.finish_after_sweep_at` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.refresh_level_spec`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.groupCost_append` and `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.groupCost_split_selector`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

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
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_b3.hex_e4.Def_OAIQ684E035

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting a physical source scan into the online block program

A visit identifies an occurrence of an actual finite worker, its operand
bank, initial and final cursors, and the complete branch tape. The launch
certificate reads those operands from the online recipe. The source trace
then replays on the prepared RAM. The scheduler's ordinal advances once
and the shared data for the next worker agrees with the raw source memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner SourceTransport DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable (A : Script) (L : Layout) (base : Word w)
local notation "ports" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)

theorem control_below (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (i : Fin A.size) (x : ℕ) (hx : OrdinalRun.ControlCell (A.catalog i).params ports x) : x < H := by
  obtain ⟨_,ho,ht,hfr⟩ := port_bounds A L base hg hb fit
  have hpre : L.base + 9 ≤ H := by
    change _ ≤ levelsBase L + 0*levelWords L
    simp only [Nat.zero_mul,Nat.add_zero,levelsBase,directoryBase,plannerTag,frameBase]
    omega
  rcases hx with rfl|rfl|rfl|⟨j,rfl⟩
  · omega
  · omega
  · change (base+8).val < _
    rw [Fin.val_add,hb]
    exact (Nat.mod_le _ _).trans_lt (by have hv : (8 : Word w).val ≤ 8 := Nat.mod_le _ _; omega)
  · let j' : Fin (arity A.catalog+1) := j.castLE (Nat.succ_le_succ (params_le_arity _ _))
    exact hfr j'

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Readbacks after the shrinking slot packets and the canonical incidence copy

The six copy workers write at the next level. The current level retains the
old demand and selected terms in table zero, the two slice directories in
tables one and two, the ordered endpoint table in table three and both
resident directories in table five.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs
open ShrinkSlots SlotLevel SourceOnline
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks t : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "blockStart" => Script.levelsPerBlock prog*t
local notation "old" => blockStart+i.val
local notation "nxt" => blockStart+(i.val+1)
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "sh" => levelShape (b := b i) X
local notation "h" => heads sh role (tab 3)
local notation "Y" => X.shrinkNext B.shrink (S.shrink i) sel
local notation "dst" => packedIncidence L w nxt (actualCount sh)
local notation "P" => SourceOnline.Packet prog w

/-- The six copies preserve every address outside the canonical incidence columns. -/
theorem copy_frame (level : Fin (L).levels) (atNext : level.val = nxt) (r : TablesRun w)
    (ps : List P) (fit : finish sh h < 2^w) (room : endAddress L < 2^w)
    (capacity : actualCount sh ≤ slotCapacity L)
    (logs : ps.flatMap SourceWalk.Packet.reports = r.remainder.slots.all ++
      CopyIncidence.reports Y (directory sh h w) dst CopyIncidence.allColumns
        (after r.remainder.postWidths (eventLog r.remainder.slots.all))) :
    ∀ x, (x < incidenceStart L nxt ∨ incidenceStart L nxt+6*actualCount sh ≤ x) →
      post r.remainder.postWidths ps x = r.final x := by
  let mid := after r.remainder.postWidths (eventLog r.remainder.slots.all)
  let copies := CopyIncidence.reports Y (directory sh h w) dst CopyIncidence.allColumns mid
  have counts := next_counts X B.shrink (S.shrink i) sel
  have src := CopyIncidence.shrink_column_bounds Y sh h counts.1 counts.2 fit
  have target := CopyIncidence.packed_column_bounds Y sh L level counts.2 room capacity
  have endRoom := packed_incidence_room L room level capacity
  rw [atNext] at target endRoom
  have write := ((CopyIncidence.reports_run Y (directory sh h w) dst CopyIncidence.allColumns mid).footprint
    (fun c => (src c).2.trans fit.le) (fun c => (target c).2.trans endRoom.le)).2
  intro x outside
  have empty : ¬ CopyIncidence.ColumnCell Y dst x := by
    rintro ⟨c,lo,hi⟩
    have v : ((dst).column c).val = incidenceStart L nxt+c.val*actualCount sh ∧
      ((dst).column c).val+CopyIncidence.rows Y c ≤ incidenceStart L nxt+6*actualCount sh := target c
    omega
  have keep : after mid (eventLog copies) x = r.final x :=
    (SourceTransport.after_outside mid write empty).trans (congrFun (r.remainder.slots.final_eq r.remainder.postWidths).symm x)
  simpa only [post,logs,mid,copies,eventLog,List.flatMap_append,after,List.foldl_append] using keep

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving supply operands in the shrinking kernel

Each surviving wire is gathered from the numbered half-wires of the output
state. At the target this uses the incoming slot of the translated actual
arc. The two endpoints may hold independent half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingOperands

open Compression Compression.PackingData Compression.SurvivingSlots Compression.ShrinkPayload
open LocalHistory NodeArguments

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

/-- Reading a resident packet's specified native slot gives the node's
actual half-field. The private memory may already contain other packets. -/
theorem packet_field {a g w endAddr : ℕ} (X : State a g) (u : X.network.Site)
    (z : X.network.Half u) (arena : Arena) (node : ℕ) (mem : Word w → Word w)
    (fits : (Packet.mk node (packed X u z)).Fits arena w endAddr)
    (stored : (Packet.mk node (packed X u z)).Stored arena (DFS.scratch endAddr mem))
    (dir : Bool) (port : Fin (2 ^ a)) (i : Fin (X.halfWidth u dir port)) :
    mem ((arena.fieldAddress X u node dir port + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w (fieldBits X u z dir port i) := by
  obtain ⟨pre, post, pieces, addr⟩ := packed_member X u z dir port
  have len : pre.length + i.val < (packed X u z).length := by rw [pieces]; simp; omega
  let pos : Fin (packed X u z).length := ⟨pre.length + i.val, len⟩
  have value := stored pos
  let abs := arena.base node + pos.val
  have hfit : abs < 2 ^ w := (Nat.add_lt_add_left pos.isLt _).trans_le fits.2.2
  have above : endAddr ≤ (abs : Word w).val := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hfit]
    exact fits.1.trans (Nat.le_add_right _ _)
  change rawScratch (DFS.scratch endAddr mem) (abs : Word w) = _ at value
  rw [rawScratch, dite_eq_left above] at value
  rw [Arena.fieldAddress, ← addr, Nat.add_assoc]
  refine value.trans ?_
  change PrivateFields.bitValue w ((packed X u z)[pre.length + i.val]) = _
  simp [pieces, i.isLt]

variable {a b g pad : ℕ} (X : State a (packingLaneBits a g))
variable (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)
local notation "Y" => X.shrinkOutputState layout subdiv width I
variable (hpos : ∀ t, 0 < subdiv t) (m : X.packingData.Motif) (t : Fin 4)

open CompressorRecords CompressorRecords.SliceSchedule ShrinkSurvivingFrames
open scoped Fin.CommRing

/-- Memory updates from visiting each actual output slot at this endpoint. -/
noncomputable def nativeFill {w : ℕ} (dir : Bool) (z : (Y).network.Half (site X layout m t dir))
    (dst : ℕ) (mem : Word w → Word w) : Word w → Word w :=
  (List.finRange (subdiv t)).foldl (fun prev j ↦
    PrivateFields.storeBits (dst + start (width m t) (subdiv t) j)
      (List.ofFn (fieldBits (Y) _ z dir (slot X layout subdiv width I m t dir j))) prev) mem

open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_active)

end PairSimulation.ShrinkSurvivingOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenParser
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The private hidden rows consumed by the selected shrinking kernel

At each site the hidden rows occur in the order of the native directory.
Their concatenated bit fields are the entire branch string consumed by the
kernel. The subsequent resident matrix checks contribute no choice bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open Compression Compression.ShrinkMotif CompressorRecords ShrinkHistoryRows LocalHistory NetworkKernel
open scoped Classical

variable {a g : ℕ} (X : State a (packingLaneBits a g))

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

variable {K R : Type*} [Field K] [CommRing R] {S : BlockSchedule K}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)

set_option maxHeartbeats 4000000 in
/-- Exact word-for-word agreement with the kernel of the scheduled pass. -/
theorem kernel_encode {g : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
    (s : X.ShrinkSelection B.shrink) (v old new)
    (x : (B.shrinkPassWitnesses f hf i rfl X s v old new).Choice) :
    let layout := X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s
    let widths := fun m => X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth B.shrink m (s m)
    ((shrinkPassReaders B f hf i rfl X).kernel s v old new).encode x =
      ((rows X layout widths v x.1).map Prod.snd).flatten := by
  intro layout widths
  let owner := X.packingData.shrinkInternalOwner layout
  let o := residents (hiddenOrder X) owner v
  change (fiber owner v o (fun e => ChoiceReader.bounded (widths e.1 (!layout,e.2)) _ le_rfl)).encode x.1 ++ _ = _
  apply skip_empty
  · exact fiber_rows X layout widths v x.1
  · erw [Order.reader_length]
    simp only [motifEntryReader, listedEntryReader_length, Finset.sum_const_zero]

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running selected shrinking sites against chronological descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression BurstRAM CompressorRecords DescriptorSpace
open PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel DyadicBudget ShrinkBlockInputs ShrinkMap ShrinkRole Filter
open scoped Classical Fin.CommRing
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

def liftShrink (q : ShrinkHidden.Query LogQuery × ((NamedPackets.Bank × Bits.Word) × NamedPackets.Bank)) :
    ShrinkHidden.Query (Buffers LogQuery) :=
  ((((((q.1.1.1.1,q.2.1.1),q.2.1.2),q.2.2),q.1.1.1.2),q.1.1.2),q.1.2)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryShrinkReader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Private shrinking-kernel choices on the native chronological history -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif PairSimulation LocalHistory
open NetworkKernel CompressorRecords DescriptorSpace TraversalRows TraversalRoles DyadicBudget ShrinkBlockInputs ShrinkMap MotifConversion
open scoped Classical Fin.CommRing
noncomputable section

theorem readChoices {H X : Type} (secret : X → H) (word : H → Bits.Word)
    (names : X → List Tally) (keys fields : H → List Bits.Word)
    (hidden : HistorySite × Bits.Word → ShrinkHidden.Parsed) (kernel : ShrinkQuery → Option (List Tally))
    (point : HistorySite) (args : NamedPackets.Bank × Bits.Word) (bits tail : Bits.Word) (labels : List Tally)
    (decode : ∀ ids vs, hidden (point,bits) = (ids,some (vs,tail)) ↔
      ∃ h, ids = keys h ∧ vs = fields h ∧ bits = word h ++ tail)
    (check : ∀ h, kernel (point,args,keys h,fields h) = some labels ↔
      ∃ x, secret x = h ∧ labels = names x) :
    readKernel hidden kernel ((point,args),bits) = some (labels,tail) ↔
      ∃ x, bits = word (secret x) ++ tail ∧ labels = names x := by
  rw [readKernel_iff]
  constructor
  · rintro ⟨ids,vs,found,ran⟩
    obtain ⟨h,rfl,rfl,suffix⟩ := (decode ids vs).mp found
    obtain ⟨x,same,emitted⟩ := (check h).mp ran
    exact ⟨x,same.symm ▸ suffix,emitted⟩
  · rintro ⟨x,suffix,emitted⟩
    exact ⟨_,_,(decode _ _).mpr ⟨_,rfl,rfl,suffix⟩,(check _).mpr ⟨_,rfl,emitted⟩⟩

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

set_option allowUnsafeReducibility true in
attribute [local reducible] PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] ShrinkEnergy.chosenLayout

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


