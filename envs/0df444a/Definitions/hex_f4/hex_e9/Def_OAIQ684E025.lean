-- Prove2me | Definitions.hex_f4.hex_e9.Def_OAIQ684E025
-- name    : OAIQ684E025
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T20:04:12.321249+00:00
-- url     : https://prove2.me/theorems/f4e93e42-dcd7-5173-91d6-ec9bc54138f7
-- title:
--   Definitions bundle OAIQ684E025 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 5 declarations of OpenAI's Lean: 2 definitions and 3 theorems. The definitions and types are `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish.selectedEmission`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.Result.selectedEmission`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: [`MultitapeWeakETH_ShrinkSupplyInputs`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkSupplyInputs.lean), [`MultitapeWeakETH_ShrinkSupplyTape`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkSupplyTape.lean), [`VPVNP_CompressorShrinkFinishedResident`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkFinishedResident.lean), [`VPVNP_CompressorShrinkSelectedEmission`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkSelectedEmission.lean).
--
--   **Imports.** It imports the bundles `OAIQ684E021`, `OAIQ684E022` and `OAIQ684E023` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E027`; the proof of `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish.advance`.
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
import Definitions.hex_bd.hex_93.Def_OAIQ684E021
import Definitions.hex_e8.hex_7d.Def_OAIQ684E022
import Definitions.hex_c1.hex_a2.Def_OAIQ684E023

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedEmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shrinking directory produced by the selected native term and placement passes -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM Compression DescriptorSpace BlockPlanner SourceOnline BlockHeaderRun
open SelectedDirectoryHistory PairSimulation.TraversalRows
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {i : Fin S.steps} {w g : ℕ}
variable {X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)}
variable {sel : SelectedScore.Selection B X} {tape : List Bool}
variable {workspace : Word w} {positions blocks t cap n : ℕ} {m : Memory w}
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B workspace.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => first + i.val
local notation "head" => levelStart L cur
local notation "nxt" => levelStart L (cur + 1)
local notation "start" => tableBase L cur (0 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog scr)) workspace
local notation "v" => shrinkLevel B f hf i X sel tape
variable {ms ps : List (Packet (BlockProgram.script B) w)}
variable (r : Result (g := g) B workspace positions blocks t cap i X m ms ps)

/-- The actual selected placement and preimage collection supply both the
ordered child lists and the five operands installed in the header. Between
the collector and the tail the other kernels retain its occupied table. -/
def Result.selectedEmission (T : IncidenceDirectory w) {selectors : Word w} {p₀ : Fin 14 → Word w}
    {source : Memory w} {p : SelectedStage.Passes w} {q : SelectedFinish.Passes w}
    (built : SelectedFinish.Built B X term 10 selectors p₀ sel source p q)
    (slotRoom : SelectedFinish.stop X term 10 ≤ nxt) (nxtFit : nxt < 2 ^ w)
    (termFit : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (keep : ∀ x, start ≤ x → x < SelectedFinish.stop X term 10 → m x = q.final (p.final source) x)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w))
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (length : m (levelStart L 0 + 29) = (n : Word w)) : Emission L cur v m (post m ps) := by
  let finish := SelectedFinish.stop X term 10
  have room : finish < 2 ^ w := slotRoom.trans_lt nxtFit
  let d := selectedShrinkDirectory B f hf i X term 10 selectors
    p₀ sel source p q tape built room.le
  let shr := SelectedFinish.shr X term 10 p₀ source p
  have bank : d.pub = SelectedFinish.params X term 10 shr := by
    simp only [d, selectedShrinkDirectory, SelectedFinish.Built.selectedDirectory,
      ShrinkPreimages.selectedDirectory]
    simp only [and_rec]
    rfl
  have termLo : start ≤ (term).val := by
    obtain ⟨a, b, c, d'⟩ := ShrinkInput.range_bounds X start
    have bound := a.trans (b.trans (c.trans d'))
    unfold ShrinkInput.termEnd at termFit
    change start ≤ (ShrinkInput.stop X start + 2 * _ )%(2 ^ w)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have headLo : head + 54 ≤ start := by
    change head + 54 ≤ head + 66 + 6 * slotCapacity L + 0 * tableWords L
    omega
  have dirLo : start ≤ (d.pub 1).val := by
    rw [bank]
    change start ≤ (SelectedArena.placementWord X term 10 0).val
    have fits : SelectedArena.Fits X term (10 : Word w) := by
      change SelectedArena.endAddr X term 10 < 2 ^ w
      change SelectedArena.endAddr X term 10 + ShrinkPreimages.newCount X
        + ShrinkPreimages.oldCount X
         < 2 ^ w at room
      omega
    rw [SelectedArena.column_value X term 10 fits]
    unfold SelectedArena.placementBase SelectedArena.origin
    omega
  let live := d.transport (m' := m) (fun x hx =>
    (keep x (dirLo.trans (Directory.cells_interval d hx).1) (Directory.cells_interval d hx).2).symm)
  let widened : LevelDirectory v m nxt := {live with inputEnd := live.inputEnd.trans slotRoom}
  exact r.emission T widened shr bank (headLo.trans dirLo) header pitch termFit rows length

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkFinishedResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete retained state of a scheduled shrinking pass

The selected geometry produces the ordered preimages. The next four groups
retain that table and install the successor incidence. The final three
publications record the placement operands and the parser data of this
selected occurrence in the same memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ShrinkScheduledFinish

open BurstRAM Compression DescriptorSpace BlockPlanner SourceOnline BlockHeaderRun
open ShrinkBlockInputs SelectedDirectoryHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles
open PairSimulation.LocalHistory PairSimulation SelectedPayloadHistory
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {i : Fin S.steps} {w g : ℕ}
variable {X : State (a i) (packingLaneBits (a i) g)} {sel : SelectedScore.Selection B X}
variable {bits : List Bool}
variable {base : Word w} {positions blocks round fuel cap n : ℕ}
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "fst" => Script.levelsPerBlock scr * round
local notation "cur" => fst + i.val
local notation "head" => levelStart L cur
local notation "nextHead" => levelStart L (cur + 1)
local notation "tab" => (fun j : Fin 6 => tableBase L cur j)
local notation "T" => packedIncidence L w cur (DemandRAM.oldCount X)
local notation "v" => shrinkLevel B f hf i X sel bits

variable {raw : Memory w}
variable {p : ShrinkBranch.Prefix X
  (packedIncidence (BlockProgram.layout B base.val positions blocks) w
    ((S.steps + 1) * round + i.val) (DemandRAM.oldCount X))
  (tableBase (BlockProgram.layout B base.val positions blocks)
    ((S.steps + 1) * round + i.val) (0 : Fin 6)) fuel raw}
variable (branch : ShrinkBranch.Selected B X
  (packedIncidence (BlockProgram.layout B base.val positions blocks) w
    ((S.steps + 1) * round + i.val) (DemandRAM.oldCount X))
  (tableBase (BlockProgram.layout B base.val positions blocks)
    ((S.steps + 1) * round + i.val) (0 : Fin 6))
  10 (B.shrink.selectorBits : Word w) fuel raw p sel)
variable {ps₅ ps₆ ps₇ ps₈ metadata tail : List (Packet (BlockProgram.script B) w)}
variable {r : ShrinkOutput.TablesRun w}
variable (z : Finish B i X sel base positions blocks round cap
  branch.beforeOutput ps₅ ps₆ ps₇ ps₈ metadata tail r)
variable (live : round < blocks) (size : X.positions ≤ positions)
  (fit : endAddress (BlockProgram.layout B base.val positions blocks) < 2 ^ w)
local notation "mid" => post branch.beforeOutput (((ps₅ ++ ps₆) ++ ps₇) ++ ps₈)
local notation "out" => post mid tail

include z live size fit in
theorem Finish.before_tail (x : ℕ)
    (safe : (x < tab 1 ∧ (x < head + 30 ∨ head + 36 ≤ x)) ∨
      (nextHead ≤ x ∧ x < incidenceStart L (cur + 1))) : mid x = branch.beforeOutput x := by
  have bnd := ShrinkResidentSources.bounds B i X base positions blocks round live size fit
  have beforeNext : tab 1 ≤ nextHead := (Nat.le_add_right ..).trans
    (tableEnd_le_nextLevel L cur (1 : Fin 6))
  have beforeFive : tab 1 ≤ tab 5 := (Nat.le_add_right ..).trans
    (tableEnd_le_tableBase L cur (show (1 : Fin 6) < 5 by decide))
  have headerBefore : head + 66 ≤ nextHead := by
    have h : head + 66 ≤ tab 1 := by
      change head + 66 ≤ head + 66 + 6 * slotCapacity L + 1 * tableWords L
      omega
    exact h.trans beforeNext
  rcases safe with ⟨hi, h⟩|⟨lo, hi⟩
  · apply (z.output.frame live size fit x (.inl hi)
    (.inl ((hi.trans_le beforeNext).trans_le (Nat.le_add_right ..)))).trans
    apply z.output.residents.preserved
    rintro (d|d)
    · exact (hi.trans_le beforeFive).not_ge d.1
    · change head + 30 ≤ x ∧ x < head + 36 at d
      omega
  · apply (z.output.frame live size fit x (.inr (bnd.slotEnd.trans lo)) (.inl hi)).trans
    apply z.output.residents.preserved
    rintro (d|d)
    · exact (d.2.trans_le bnd.residentEnd).not_ge lo
    · change head + 30 ≤ x ∧ x < head + 36 at d
      omega

include z live size fit in
/-- Actual preimage collection, physical slot frame and metadata reports
give the directory in the final memory, including its successor's DFS base. -/
def Finish.selectedEmission (length : mid (levelStart L 0 + 29) = (n : Word w)) :
    Emission L cur v mid out := by
  have bnd := ShrinkResidentSources.bounds B i X base positions blocks round live size fit
  have ins := z.output.tail_inputs live size fit
  have nextFit := (levelStart_mono L bnd.nextLive.le).trans_lt fit
  have beforeNext : tab 1 ≤ nextHead := (Nat.le_add_right ..).trans
    (tableEnd_le_nextLevel L cur (1 : Fin 6))
  have headerBefore : head + 66 ≤ tab 0 := by
    change head + 66 ≤ head + 66 + 6 * slotCapacity L + 0 * tableWords L
    omega
  apply z.published.selectedEmission T branch.postTerm.geometry
    (bnd.selectedBefore.trans beforeNext)
    nextFit bnd.termRoom _ ins.header ins.pitch ins.rows length
  intro x lo hi
  change tab 0 ≤ x at lo
  exact z.before_tail branch live size fit x
    (.inl ⟨hi.trans_le bnd.selectedBefore, .inr (by omega)⟩)

end CompressorRecords.ShrinkScheduledFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSupplyTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering a surviving supply word from a selected parent packet -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace ShrinkBlockInputs MapResidentRows ShrinkSlots ShrinkSliceSweep
open ShrinkSurvivingOperands
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open scoped Classical Fin.CommRing
noncomputable section

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read) (packet : D → Bits.Word) (hp : Poly packet)
local notation "Q" => ShrinkHidden.Indexed D
local notation "profile" => subdivisions (2^(a i)) (Shrink.colors (a i)) (2^(b i))

include hr hp in
set_option maxHeartbeats 1600000 in
/-- The reverse copies reassemble exactly the incident endpoint of the surviving
supply. Incoming and outgoing calls read their respective native half-slots. -/
theorem surviving_program (dir : Bool) (t : Fin 4) :
    ∃ run : Q × Tally → Bits.Word, Poly run ∧ ∀ {g w : ℕ} (ctx : D)
      (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
      (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (positions blocks n cur cap : ℕ) (mem : Memory w)
      (v : Site X) (j : Fin (order X (SelectedFinish.chosen B X sel) v).length),
      let side := SelectedFinish.chosen B X sel
      let m := rowMotif X side v j
      let L := BlockProgram.layout B base.val positions blocks
      let q : Q := (ShrinkHidden.query ctx ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap (siteIndex X v).val,tally j.val)
      let Y := X.shrinkNext B.shrink (S.shrink i) sel
      let u := ShrinkSurvivingOperands.site X side m t dir
      let width := branchWidth X B.shrink sel
      ∀ z : Y.network.Half u,
      (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (mem p.val)) →
      CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem →
      packet ctx = packed Y u z → (packed Y u z).length ≤ 2*n*n → (packed Y u z).length ≤ 2^w →
      width m t ≤ 2^w →
      run (q,tally (width m t)) = List.ofFn (operand X side profile width (X.shrinkStateIndex (S.shrink i) side)
        (S.shrink i).count_pos m t dir z) := by
  choose eval ep ev using ShrinkHidden.expression read hr
  let cell (q : Q × Bits.Word) := OperandSpan.cell (packet q.1.1.1.1.1,q.2)
  have cp : Poly cell := (((show Poly (fun q : Q × Bits.Word => q.1.1.1.1.1) by fun_prop).compose hp).pair
    Easy.snd.poly).compose OperandSpan.cell_poly
  let prior : Q × Bits.Word → Bool := fun _ => false
  let setups (l : Fin (profile t)) := (supplyHeader (a i)).setup (2^(b i)) profile t dir l
  let col := SliceLookup.column eval cell prior setups (List.finRange (profile t))
  have cc : Poly col := SliceLookup.column_poly eval ep cell prior cp (Code.Poly.const false) setups _
  let run (x : Q × Tally) := NamedPackets.range col ((x.1,eval (.lit 0) x.1),x.2)
  have cost : Poly run := (((Easy.fst.poly.pair (Easy.fst.poly.compose (ep (.lit 0)))).pair Easy.snd.poly)).compose
    (NamedPackets.range_poly col cc)
  refine ⟨run,cost,?_⟩
  intro g w ctx X sel base positions blocks n cur cap mem v j side m L q Y u width z rd data pk plen words endFit
  let head := ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  let p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := publicWords (siteIndex X v).val j.val
  let arena : Arena := ⟨0,2*n*n⟩
  let slots := X.shrinkStateIndex (S.shrink i) side
  let term := ShrinkInput.termHead (w:=w) X (tableBase L cur (0 : Fin 6))
  let alloc := selectedAllocation B.shrink X sel term 10 (tableBase L cur (2 : Fin 6)) profile
  let bank := alloc.row (ShrinkMotifOrder.stateNumber X m,t)
  let rows := ShrinkSurvivingColumn.row X side profile width slots m t dir z arena 0 0 bank
  have one (e : PhaseRecipe.Expr) := ev e ctx head cap (siteIndex X v).val j.val mem rd
  have stored := OperandSpan.packet_at_zero (w:=w) (packed Y u z) (2*n*n) plen words
  have record (l) : (rows l).Recorded (setups l) p head mem :=
    supply_recorded B i X sel base positions blocks n cur mem data v j p rfl rfl t dir l z
  have priv : SliceLookup.physical (w:=w) q cell = OperandSpan.memory (packed Y u z) := by
    funext addr
    change PrivateFields.bitValue w (OperandSpan.cell (packet ctx,wordBits addr)) = _
    rw [pk]
    rfl
  have reads (l) : (rows l).reads (SliceLookup.physical (w:=w) q cell) := by
    rw [priv]
    exact ShrinkSurvivingColumn.reads X side profile width slots m t dir z arena 0 0 bank
      _ stored.1 stored.2 l
  have room (l) (_ : 0 < (rows l).bits.length) :
      (rows l).destination + (rows l).targetOffset + (rows l).bits.length ≤ 2^w := by
    change 0 + ShrinkSurvivingFrames.start (width m t) (profile t) l + (rows l).bits.length ≤ _
    rw [Nat.zero_add,ShrinkSurvivingColumn.row_length X side profile width slots m t dir z arena 0 0 bank
      (S.shrink i).count_pos l]
    exact (ShrinkSurvivingFrames.end_le (width m t) (profile t) ((S.shrink i).count_pos t) l).trans endFit
  have image := SliceLookup.column_eq eval cell prior q p head mem one setups rows (List.finRange _) record reads room
  have write := ShrinkSurvivingColumn.writes_operand X side profile width slots m t dir z arena 0 0 bank
    (S.shrink i).count_pos (SliceLookup.physical (w:=w) q prior)
  have wide : 0 < w := by
    by_contra! h
    have bound := data.words.oldRoom
    simp [Nat.eq_zero_of_le_zero h] at bound
  change NamedPackets.range col ((q,eval (.lit 0) q),tally _) = _
  rw [one (.lit 0)]
  apply NamedPackets.range_eq col wide q 0
  intro l
  have fit : 0 + (List.ofFn (operand X side profile width slots (S.shrink i).count_pos m t dir z)).length ≤ 2^w := by
    simpa only [List.length_ofFn,Nat.zero_add] using endFit
  have bit := PrivateFields.storeBits_read 0 _ (SliceLookup.physical (w:=w) q prior) fit
    (Fin.cast List.length_ofFn.symm l)
  have result := (congrFun (image.trans write) _).trans bit
  simp only [List.getElem_ofFn,Fin.val_cast] at result
  exact result

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSupplyInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # All incident supply bits of a selected shrinking map on tape -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows MotifConversion
open NearSquareRoot.InterchangeAffineMask
open _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask (eq_poly)
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness (layout)
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness (supplyWidth)
open scoped Classical Fin.CommRing
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read)
local notation "layoutOf(" z ")" => SelectedFinish.chosen B (SiteArguments.state z) (SiteArguments.choice z)
local notation "Q" => ShrinkHidden.Indexed (Buffers D)

include hr in
set_option maxHeartbeats 2000000 in
theorem supply_programs :
    ∃ get : Bool × (Bool × Fin 4) → Q × Tally → Bits.Word, (∀ e, Poly (get e)) ∧ ∀ {g w : ℕ} (ctx : D)
      (z : SiteArguments B i g) (d : Level w) (j : z.Row),
      let arg := z.input j
      let q := z.query d ctx j
      z.Ready d → (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (d.memory p.val)) →
      (∀ e (h : arg.party=supply.src e), get (false,e) (q,tally (supplyWidths B.shrink arg.demand arg.payload e)) =
        List.ofFn (MotifEntry.inputBits (arg.supplyBits.1 e h))) ∧
      (∀ e (h : arg.party=supply.dst e), get (true,e) (q,tally (supplyWidths B.shrink arg.demand arg.payload e)) =
        List.ofFn (MotifEntry.inputBits (arg.supplyBits.2 e h))) := by
  let packet (ctx : Buffers D) := ctx.1.2
  let bank (ctx : Buffers D) := ctx.2
  have pp : Poly packet := by unfold packet; fun_prop
  have bp : Poly bank := Easy.snd.poly
  choose live lc lr using surviving_program B i (external read) (external_poly hr) packet pp
  choose shared sc sr using shared_program B i (external read) (external_poly hr) bank bp
  obtain ⟨sideWord,wc,wr⟩ := ShrinkHidden.expression (external read) (external_poly hr) (.header 38)
  let test (l : Bool) (q : Q) := eqWord (sideWord q,Carry.born l.toNat)
  have tc (l : Bool) : Poly (test l) := (wc.pair (Code.Poly.const _)).compose eq_poly
  let get (s : Bool × (Bool × Fin 4)) (u : Q × Tally) :=
    bif test s.2.1 u.1 then live s.1 s.2.2 u else shared s.2.2 u.1
  refine ⟨get,fun s => Poly.choose (Easy.fst.poly.compose (tc s.2.1)) (lc s.1 s.2.2) (Easy.fst.poly.compose (sc s.2.2)),?_⟩
  intro g w ctx z d j arg q ready rd
  let native := (order z.state (layoutOf(z)) z.owner).entries j
  let m := native.val.1
  let widths := ShrinkPreparedCall.width B.shrink z.state z.choice
  let profile := subdivisions (2^(a i)) (Shrink.colors (a i)) (2^(b i))
  let bits dir e := get (dir,e) (q,tally (widths m e))
  have raw := wr (z.buffers ctx w) (d.head B) (d.n*d.n) (siteIndex z.state z.owner).val j.val d.memory rd
  have flag : Bits.value (sideWord q) = (layoutOf(z)).toNat := by
    change Bits.value (sideWord (ShrinkHidden.query (z.buffers ctx w) (d.head B) (d.n*d.n) (siteIndex z.state z.owner).val,tally j.val)) = (layoutOf(z)).toNat
    rw [raw,value_native]
    have word : Expr.eval (publicWords (siteIndex z.state z.owner).val j.val) (d.head B) d.memory (.header 38) =
        ((layoutOf(z)).toNat : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := ready.data.words.level.layout
    rw [word,Fin.val_cast_of_lt (by have := ready.data.words.oldRoom; have := Bool.toNat_le (layoutOf(z)); omega)]
  have yes : test (layoutOf(z)) q = true := (eqWord_true ..).mpr (flag.trans (Carry.birthValue _).symm)
  have no : test (!(layoutOf(z))) q = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have clash := (eqWord_true ..).mp hh
    rw [flag,Carry.birthValue] at clash
    have distinct (b : Bool) : b.toNat ≠ (!b).toNat := by cases b <;> decide
    exact distinct (layoutOf(z)) clash
  have useShared (dir : Bool) (t : Fin 4) : bits dir (!(layoutOf(z)),t) = shared t q := by
    change (bif test (!(layoutOf(z))) q then _ else shared t q) = _
    rw [no]
    rfl
  have useParent (dir : Bool) (t : Fin 4) :
      bits dir ((layoutOf(z)),t) = live dir t (q,tally (widths m ((layoutOf(z)),t))) := by
    change (bif test (layoutOf(z)) q then live dir t _ else _) = _
    rw [yes]
    rfl
  have widthFit (t : Fin 4) : widths m ((layoutOf(z)),t) ≤ 2^w := by
    have bound := z.state.packingData.shrinkTerm_bounds (State.two_le_packingColors _) (Nat.two_pow_pos _)
      z.state.shrinkNumber z.state.packingWidth (fun _ => z.state.width_le_maxWireWidth _) B.shrink m (z.choice m)
    exact ((bound.2 ((layoutOf(z)),t)).2.trans ready.factor).trans (z.space d ready).2.2.2.2.le
  let idx := z.state.shrinkStateIndex (S.shrink i) (layoutOf(z))
  have co := supply_coordinates (a:=a i) (b:=b i) (g:=g) z.state (layoutOf(z)) profile widths idx (S.shrink i).count_pos
  have atRow := co native.val.1 native.val.2 z.owner native.property.symm
  have atHidden := atRow z.hidden
  dsimp (config := {zeta := false}) only [profile,widths,ShrinkPreparedCall.width,SelectedFinish.chosen,
    PackingData.shrinkTermLayout,PackingData.termWidths,idx] at atHidden
  have coords := atHidden z.parent bits
  specialize coords ?_ ?_
  · intro dir t hit own
    have ans := sr t (z.buffers ctx w) z.state z.choice d.base d.positions d.blocks d.n d.cur (d.n*d.n) d.memory z.owner j
      widths z.hidden own rd ready.data rfl
    have branch := useShared dir t
    dsimp only [q,SiteArguments.query,Level.head,m,native,rowMotif,MapResidentRows.entry,
      SelectedFinish.chosen,PackingData.shrinkTermLayout,widths,ShrinkPreparedCall.width] at branch ans ⊢
    have result := branch.trans ans
    exact result
  · intro dir t hit own
    let Y := z.state.shrinkNext B.shrink (S.shrink i) z.choice
    let u := ShrinkSurvivingOperands.site z.state (layoutOf(z)) m t dir
    let parent : Y.network.Half u := atSite own z.parent
    have bound := (packed_length_le Y u parent).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ready.nextDegree) ready.nextWidth)
    have fit := widthFit t
    dsimp only [widths,m,native,ShrinkPreparedCall.width] at fit
    have liveAt := lr dir t (z.buffers ctx w) z.state z.choice d.base d.positions d.blocks d.n d.cur (d.n*d.n) d.memory z.owner j
      parent rd ready.data (packed_atSite Y own z.parent).symm bound (bound.trans (z.space d ready).2.1.le)
    dsimp only [rowMotif,MapResidentRows.entry,ShrinkSlots.branchWidth] at liveAt
    have ans := liveAt fit
    have branch := useParent dir t
    dsimp only [q,SiteArguments.query,Level.head,m,native,rowMotif,MapResidentRows.entry,
      SelectedFinish.chosen,PackingData.shrinkTermLayout,widths,ShrinkPreparedCall.width,idx,profile,parent,u,Y] at branch ans ⊢
    have result := branch.trans ans
    exact result

  dsimp +instances only [arg,SiteArguments.input,ShrinkRole.MapWitness.input,bits,native,profile,widths,m,
    idx,ShrinkRole.MapWitness.rowEquiv,Equiv.trans_apply,Equiv.subtypeEquivRight_apply,
    a,MapResidentRows.Site,SelectedFinish.chosen,layout,ShrinkRole.MapWitness.instDecidableEqBase,Classical.decEq] at coords ⊢
  delta b Shrink.colors ShrinkPreparedCall.width supplyWidth MotifSelector.Word PackingData.shrinkSupplyWidths at coords ⊢
  delta a MapResidentRows.Site SelectedFinish.chosen layout ShrinkRole.MapWitness.instDecidableEqBase
    Classical.decEq Shrink.J PackingData.shrinkTermLayout at coords ⊢
  exact coords

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end


