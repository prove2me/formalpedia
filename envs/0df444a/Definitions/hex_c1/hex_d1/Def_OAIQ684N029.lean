-- Prove2me | Definitions.hex_c1.hex_d1.Def_OAIQ684N029
-- name    : OAIQ684N029
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:59:20.104076+00:00
-- url     : https://prove2.me/theorems/c1d14e8b-7bd6-515f-9dc7-07bf68bdb1bb
-- title:
--   Definitions bundle OAIQ684N029 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 7 declarations of OpenAI's Lean: 1 definition and 6 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.crtProcedure`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: [`NearSquareRoot_CRTPositionCommandTotal`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/CRTPositionCommandTotal.lean), [`NearSquareRoot_CRTPositionRouterTotal`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/CRTPositionRouterTotal.lean), [`NearSquareRoot_FixedCandidateCRTBatchEffectiveNamed`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/FixedCandidateCRTBatchEffectiveNamed.lean), [`NearSquareRoot_SelectedCRTProcedure`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/SelectedCRTProcedure.lean), [`NearSquareRoot_SynchronizedPermutationConjugateCompiled`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/SynchronizedPermutationConjugateCompiled.lean).
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N027` and `OAIQ684N028` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684N058`; the statements `OAI_Computability_NearSquareRoot_FixedCandidate_effective_largeTask_atArena`, `OAI_Computability_NearSquareRoot_FixedCandidate_uniformMultiplicationSpec_of_row_guesses` and `OAI_Computability_NearSquareRoot_FixedLayer_effectiveDiagonal`; the proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_permutationProcedure`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_effective_largeTask_atArena`, `OAI_Computability_NearSquareRoot_FixedCandidate_uniformMultiplicationSpec_of_row_guesses`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveDiagonal` and `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_95.hex_f7.Def_OAIQ684N027
import Definitions.hex_b6.hex_78.Def_OAIQ684N028

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCommandTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of every candidate position permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom PositionRows
noncomputable section

theorem position_raw_from_cutoff {core : Cmd} (group : RowCommand.RawGroupedRuns core)
    (K a b : ℕ) (cut : ∀ k, K < k → payloadBits a k+payloadBits b k ≤ k/2-2)
    {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
    (pos : ∀ i, 0 < (u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead) :
    SomeTime (positionCmd K a b core) (fun i => .fork (send (Reflections.table (p i)))
      (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  let data := cloth (fun i => line 2 (k i)) u f
  let out := cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))
  apply cutoff_raw K k p data out
  · exact large_raw_runs group a b (fun i : {i // K<k i} => k i.1) (fun i => u i.1)
      (fun i => pos i.1) (fun i => p i.1) (fun i => f i.1) (fun i => cut _ i.2)
  · let run := small_cloth_runs K (fun i : {i // k i ≤ K} => k i.1) (fun i => (u i.1).count)
      (fun i => u i.1) (fun i => p i.1) (fun i => f i.1) (fun i => i.2) (fun i => pos i.1)
      (fun _ => le_rfl)
    exact ⟨_,run.withoutSpace⟩

/-- The primitive-recursive cutoff makes every guessed pair of reserve
degrees geometrically valid. Only the fast clock depends on those degrees. -/
theorem position_raw_runs {core : Cmd} (group : RowCommand.RawGroupedRuns core) (a b : ℕ)
    {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
    (pos : ∀ i, 0 < (u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead) :
    ∃ t, EffectiveTask.Runs (positionCmd (FixedCandidate.boxCutoff a b) a b core) t
      (fun i => .fork (send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) :=
  position_raw_from_cutoff group _ a b (fun _ h => FixedCandidate.position_reserves_of_cutoff h.le)
    k u pos p f

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRouterTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Termination and correctness of every generated router -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom

/-- The same command whose time and space are controlled by `routeCmd_runs`
returns the correct permutation for every pair of guessed reserve degrees. -/
theorem routeCmd_total {ρ : ℝ} {rect : Cmd} (positive : 0 ≤ ρ)
    (ready : Effective.rectContract rect ρ) (a b : ℕ) {I : Type} (k : I → ℕ)
    {U : I → Type} (u : (i : I) → Series (U i)) (pos : ∀ i, 0 < (u i).count)
    (p : (i : I) → Equiv.Perm (Fin (k i))) (f : (i:I) → Block 2 (k i) → U i → Bead) :
    ∃ t, EffectiveTask.Runs (routeCmd a b rect) t
      (together (fun i => send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) :=
  PositionCmd.position_raw_runs (PositionRows.RowCommand.rawGroupedTable positive
    (opcodeCmd_runs positive ready)) a b k u pos p f

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationConjugateCompiled
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single arithmetic batch command with both total and fast executions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout

open IntegerMultiplication Code Adic Strip Packed Loom Dims Staff Space EffectiveBoundedTask PositionProgram
open Controlled.Effective (Template)
open PhysicalWalsh.AgendaOps (conform)

noncomputable section

/-- The two placement calls and the flat-mask template share the supplied rectangular
interchanger. The very same command works for every pair of reserve guesses. For
sufficient guesses and an adequate suffix and prefix it runs at the stated position
and switch rates using space linear in the true array volume. -/
theorem compiledNaturalBatch {X : Type} {r : Regime X} (A G i B : X → ℕ)
    (hA : Realizes r A) (hB : Realizes r B)
    (hc : Realizes r (extent (fun x => G x-1) (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (G x-1) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (G x-1) 0+1)*(32*i x) ≤ 2^width (G x-1) 0)
    (π : (x : X) → Equiv.Perm (Fin (maskWidth (A x) (i x) (G x) (B x))))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (selectors : (fixedRowRegime r A hA).Has fun z => List.ofFn (ctrl z.1 z.2))
    (forward : r.Has fun x => Reflections.table (π x)) (backward : r.Has fun x => Reflections.table (π x).symm)
    {U : X → Type} (u : (x : X) → Series (U x)) (positive : ∀ x, 0 < (u x).count)
    (f : (x : X) → Block 2 (maskWidth (A x) (i x) (G x) (B x)) → U x → Bead)
    (ripe : r.ripe fun x => ((2^maskWidth (A x) (i x) (G x) (B x)*(u x).count : ℕ) : ℝ)) :
    let h := extent (fun x => G x-1) (fun _ => 0) i
    let k x := maskWidth (A x) (i x) (G x) (B x)
    let V x := 2^(k x)*(u x).count
    let src := together r.header (cloth (fun x => line 2 (k x)) u f)
    let dst := cloth (fun x => line 2 (k x)) u (fun x z => f x (naturalStage (π x) (ctrl x) z))
    ∃ (pre post : Cmd) (mid : Template), ∀ c ρ, 0 ≤ ρ → Controlled.Effective.rectContract c ρ →
      (∀ a b, ∃ T S : X → ℕ, Runs (Controlled.Effective.BatchCmd.compile pre post mid a b c) T S src dst) ∧
      ∃ d : ℕ, ∀ a b, d ≤ a → d ≤ b → ⌈ρ⌉₊+2 ≤ b →
        ∀ {Y : Type} (pick : Y → X) (Q factor : Y → ℕ),
          (∀ y, r.scale (pick y) ≤ Q y) → (∀ y, payloadBits d (Q y) ≤ B (pick y)) →
          (∀ y, 2*Spindle.modes h (τ := ρ) (pick y) ≤ factor y) →
          (∀ y, factor y ≤ 2^(A (pick y))) →
          Runs (Controlled.Effective.BatchCmd.compile pre post mid a b c) (fun y => V (pick y)*(positionFactor ρ (k (pick y))+factor y+1))
            (V ∘ pick) (src ∘ pick) (dst ∘ pick) := by
  intro h k V src dst
  let first x (z : Block 2 (k x)) := f x ((permuteNative (π x)).symm z)
  let second x (z : Block 2 (k x)) := first x (flatMask (H := G x-1) (A x) 0 (B x) (ctrl x) z)
  let natural x (z : Block 2 (k x)) := f x (naturalStage (π x) (ctrl x) z)
  have placed : (fun x z => f x (flatBitPullback (π x).symm z)) = first := by
    funext x z
    rw [← nativeUnplace]
  have undone : (fun x z => second x (flatBitPullback (π x) z)) = natural := by
    funext x z
    rw [← nativePullback]
    rfl
  obtain ⟨pre,hpre⟩ := boundedOfCarries (backward.cooked ripe)
  obtain ⟨post,hpost⟩ := boundedOfCarries (forward.cooked ripe)
  have preRun : Runs pre V V r.header (fun x => send (Reflections.table (π x).symm)) := hpre
  have postRun : Runs post V V r.header (fun x => send (Reflections.table (π x))) := hpost
  obtain ⟨mid,law⟩ := Controlled.Effective.nativePreparedMaskTemplate A (fun x => G x-1) i B
    (fun x => (u x).count) hA hB u ctrl hc shape sparse selectors positive (fun _ => le_rfl) first
  refine ⟨pre,post,mid,fun rect ρ hρ contract => ?_⟩
  obtain ⟨raw,dMask,fast⟩ := law rect ρ hρ contract
  obtain ⟨dRoute,route⟩ := routeCmd_runs hρ contract
  constructor
  · intro a b
    obtain ⟨ta,ra⟩ := routeCmd_total hρ contract a b k u positive (fun x => (π x).symm) f
    obtain ⟨tb,rb⟩ := routeCmd_total hρ contract a b k u positive π second
    rw [placed] at ra
    rw [undone] at rb
    exact Controlled.Effective.BatchCmd.runsSome ⟨V,V,preRun⟩ ⟨V,V,postRun⟩
      ⟨_,_,Runs.of_time ra⟩ raw ⟨_,_,Runs.of_time rb⟩
  · refine ⟨max dRoute dMask,?_⟩
    intro a b ha hb hbρ Y pick Q factor scale low rate high
    have left := route a b ((le_max_left ..).trans ha) ((le_max_left ..).trans hb) hbρ k u positive
      (fun x => (π x).symm) f
    have right := route a b ((le_max_left ..).trans ha) ((le_max_left ..).trans hb) hbρ k u positive π second
    unfold PositionCmd.PositionRuns at left right
    rw [placed] at left
    rw [undone] at right
    have lowMask (y : Y) : payloadBits dMask (Q y) ≤ B (pick y) :=
      (Nat.mul_le_mul_right _ (le_max_right dRoute dMask)).trans (low y)
    have masked := fast pick Q factor scale lowMask rate high
    let T y := V (pick y)*(positionFactor ρ (k (pick y))+factor y+1)
    have stepPos (y) : V (pick y)*(positionFactor ρ (k (pick y))+1) ≤ T y :=
      Nat.mul_le_mul_left _ (by omega)
    have stepMask (y) : V (pick y)*(factor y+1) ≤ T y :=
      Nat.mul_le_mul_left _ (by omega)
    have fits y : V (pick y) ≤ T y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    obtain ⟨K,head⟩ := (Regime.self.cooked ripe).small
    apply Controlled.Effective.BatchCmd.run (t := T) (s := V ∘ pick) K _
      ((preRun.on pick).mono fits (fun _ => le_rfl)) ((postRun.on pick).mono fits (fun _ => le_rfl))
      ((left.on pick).mono stepPos (fun _ => le_rfl)) (masked.mono stepMask (fun _ => le_rfl))
      ((right.on pick).mono stepPos (fun _ => le_rfl))
    intro y
    have cap := head (pick y)
    change ((r.header (pick y)).count : ℝ) ≤ (K : ℝ) * (V (pick y) : ℝ) at cap
    exact (show (r.header (pick y)).count ≤ K*V (pick y) by exact_mod_cast cap).trans
      (Nat.mul_le_mul_left _ ((fits y).trans (Nat.le_succ _)))

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchEffectiveNamed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named CRT batch command on arbitrary position-reserve guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel
open IntegerMultiplication Code Adic Strip Loom
open Controlled Controlled.PermutationLayout EffectiveBoundedTask CommonRegisters GeneratorSyntax

noncomputable section

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

/-- Compile the CRT seed and physical array against an actual rectangle file.
All guesses execute the same scatter. A sufficient pair of position reserves
and sufficient room in the physical low word give the quantitative bound. -/
theorem named (sizeBound : Dom (fun x => (p x).k) (fun x => size (p x).seed))
    (pos : ∀ x, 0 < (u x).count) :
    ∃ (pre post : Cmd) (mid : Controlled.Effective.Template), ∀ c ρ, 0 ≤ ρ →
      Controlled.Effective.rectContract c ρ →
      (∀ a b, ∃ T S : X → ℕ, Runs (Controlled.Effective.BatchCmd.compile pre post mid a b c)
        T S (input p u f) (result p u f)) ∧
      ∃ d : ℕ, ∀ a b, d ≤ a → d ≤ b → ⌈ρ⌉₊+2 ≤ b → ∀ {Y : Type} (pick : Y → X),
        (∀ y, payloadBits d (p (pick y)).k ≤ (p (pick y)).low) →
        (∀ y, SynchronizedPermutationBudget.rowFactor (p (pick y)).k ρ ≤ 2^(p (pick y)).A) →
        Runs (Controlled.Effective.BatchCmd.compile pre post mid a b c)
          (fun y => CRTBudget.batchClock ρ (p (pick y)).k (volume p u (pick y))) (volume p u ∘ pick)
          (input p u f ∘ pick) (result p u f ∘ pick) := by
  let r := seedRegime p sizeBound
  have hs : r.Has (fun x => (p x).seed) := Regime.self
  obtain ⟨hA,hB,hC,shape,mask⟩ := seedReads p sizeBound
  have tables := relocationTables (r := r) (fun x => (p x).placement)
    (CRTTable.Native.prepare ∘ fun x => (p x).seed) (CRTTable.Native.prepare_has hs) _ Easy.fst
    (fun x => congrArg Prod.fst (p x).prepare_eq)
  have ripe : r.ripe (fun x => (volume p u x : ℝ)) :=
    ReserveStage.ripeOfWidth (r := r) (k := fun x => (p x).k) (fun _ => le_rfl)
      (fun x => Nat.le_mul_of_pos_right _ (pos x))
  obtain ⟨pre,post,mid,run⟩ := compiledNaturalBatch (r := r) (fun x => (p x).A) (fun x => (p x).G)
    (fun x => (p x).b) (fun x => (p x).low) hA hB hC shape (fun x => (p x).sparse)
    (fun x => (p x).placement) (fun x => (p x).controller) mask tables.1 tables.2 u pos (data p f) ripe
  have dst : file p u (fun x a => data p f x (naturalStage (p x).placement (p x).controller a)) =
      result p u f := by
    have eq : (fun x a => data p f x (naturalStage (p x).placement (p x).controller a)) =
        (fun x a => Benes.scatter (p x).action (f x) ((p x).view a)) := by
      funext x a v
      exact congrFun ((p x).scatter (f x) a) v
    exact congrArg (file p u) eq
  refine ⟨pre,post,mid,?_⟩
  intro c ρ hρ rect
  obtain ⟨total,d,fast⟩ := run c ρ hρ rect
  refine ⟨fun a b => ?_,d,?_⟩
  · obtain ⟨T,S,exec⟩ := total a b
    exact ⟨T,S,dst ▸ exec⟩
  · intro a b ha hb hv Y pick room high
    let factor y := SynchronizedPermutationBudget.rowFactor (p (pick y)).k ρ
    have rate y : 2*Spindle.modes (Packed.extent (fun x => (p x).G-1) (fun _ => 0)
        (fun x => (p x).b)) (τ := ρ) (pick y) ≤ factor y := by
      have fit := (p (pick y)).fit
      have h := SynchronizedPermutationBudget.row_rate (ρ := ρ)
        (show ((p (pick y)).b+1)*(p (pick y)).G ≤ (p (pick y)).k by unfold Batch.k; omega) hρ
      have posG := (p (pick y)).positive
      simpa only [Spindle.modes,Packed.extent,Packed.cap,Packed.width,Nat.add_zero,
        Nat.sub_add_cancel posG,Nat.cast_add,Nat.cast_one] using h
    have measured := fast a b ha hb hv pick (fun y => (p (pick y)).k) factor (fun _ => le_rfl) room rate high
    rw [← dst]
    apply measured.mono _ (fun _ => le_rfl)
    intro y
    unfold CRTBudget.batchClock
    apply Nat.mul_le_mul_left
    dsimp only [factor,Batch.k]
    omega

/-- Choose the needed degree for each certified rectangle before choosing the
candidate's numeric guesses. The width-only clock and arena price the same
effective file on every input, including inputs of unsuccessful guesses. -/
theorem compiledProfile (sizeBound : Dom (fun x => (p x).k) (fun x => size (p x).seed))
    (pos : ∀ x, 0 < (u x).count) {J : Type} [Primcodable J]
    (c : J → Cmd) (R : ℕ) (emit : GeneratorSyntax.Effective ltr c) (registers : ∀ j, Within R (c j))
    (θ : J → ℝ) (positive : ∀ j, 0 ≤ θ j) (rect : ∀ j, Controlled.Effective.rectContract (c j) (θ j)) :
    ∃ need : J → ℕ, ∀ {P : Type} [Primcodable P] {Y : P → Type} (pick : ∀ z, Y z → X)
      (index : P → J) (a b D : P → ℕ), Computable index → Computable a → Computable b →
      ∀ (w : ∀ z, Y z → ℕ) (kAt VAt : ℕ → ℕ) (cut : P → ℕ) (good : P → Prop),
      (∀ z y, (p (pick z y)).k = kAt (w z y)) →
      (∀ z y, volume p u (pick z y) ≤ VAt (w z y)) →
      (∃ C : ℕ, ∀ z y, VAt (w z y) ≤ C*(w z y+1)) →
      (∀ z, good z → need (index z) ≤ a z ∧ need (index z) ≤ b z ∧
        ⌈θ (index z)⌉₊+2 ≤ b z ∧ need (index z) ≤ D z) →
      (∀ z, good z → ∀ y, cut z ≤ w z y → payloadBits (D z) (p (pick z y)).k ≤ (p (pick z y)).low) →
      (∀ z, good z → ∀ y, cut z ≤ w z y →
        SynchronizedPermutationBudget.rowFactor (p (pick z y)).k (θ (index z)) ≤ 2^(p (pick z y)).A) →
      ∃ arena clock : P → ℕ → ℕ,
        Family (fun z y => clock z (w z y)) (fun z y => arena z (w z y))
          (fun z => input p u f ∘ pick z) (fun z => result p u f ∘ pick z) ∧
        (∀ z n, n ≤ arena z n ∧ arena z n ≤ clock z n) ∧
        ∀ z, good z → ∀ n ≥ cut z, arena z n = n ∧
          clock z n = max n (CRTBudget.batchClock (θ (index z)) (kAt n) (VAt n)) := by
  obtain ⟨pre,post,mid,program⟩ := named p u f sizeBound pos
  have run j := program (c j) (θ j) (positive j) (rect j)
  choose need sharp using fun j => (run j).2
  refine ⟨need,?_⟩
  intro P inst Y pick index a b D ei ea eb w kAt VAt cut good width support compact admissible low high
  obtain ⟨C,cap⟩ := compact
  let cmd z := Controlled.Effective.BatchCmd.compile pre post mid (a z) (b z) (c (index z))
  obtain ⟨B,hB,sites⟩ := Controlled.Effective.BatchCmd.within pre post mid R
  let all (s : Sigma Y) := pick s.1 s.2
  obtain ⟨K,key⟩ := seed_tables_le_width (p ∘ all) (width := fun s => w s.1 s.2)
    (sizeBound.map all) (fun s => pos (all s)) ⟨C,fun s => (support s.1 s.2).trans (cap s.1 s.2)⟩
  refine total_width_budgets good cut w (fun z => input p u f ∘ pick z) (fun z => result p u f ∘ pick z)
    (fun _ n => (K+5*C+1)*(n+1)) (fun _ n => 5*C*(n+1))
    (fun z n => CRTBudget.batchClock (θ (index z)) (kAt n) (VAt n)) ?_ ?_ cmd B (Controlled.Effective.BatchCmd.effective pre post mid ea eb (emit.comp ei)) hB
    (fun z => sites (a z) (b z) _ (registers _)) ?_ ?_
  · intro z y
    have kh := key ⟨z,y⟩ (p (pick z y)).placement
    change size (p (pick z y)).seed + _ + _ ≤ K*(w z y+1) at kh
    have h := (batchArrayCaps p u pos f (pick z y)).1.trans
      (Nat.mul_le_mul_left 5 ((support z y).trans (cap z y)))
    change size (p (pick z y)).seed + (array p u f (pick z y)).count + 1 ≤ _
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  · intro z y
    have h := (batchArrayCaps p u pos f (pick z y)).2.trans
      (Nat.mul_le_mul_left 5 ((support z y).trans (cap z y)))
    change (result p u f (pick z y)).count ≤ 5*C*(w z y+1)
    simpa only [Nat.mul_assoc] using h
  · intro z y
    obtain ⟨T,S,total⟩ := (run (index z)).1 (a z) (b z)
    obtain ⟨A,exec⟩ := total.withoutSpace
    exact ⟨A*(T (pick z y)+1),exec (pick z y)⟩
  · intro z hz
    let pull (y : {y : Y z // cut z ≤ w z y}) := pick z y.val
    obtain ⟨ha,hb,hr,he⟩ := admissible z hz
    have priced := sharp (index z) (a z) (b z) ha hb hr pull
      (fun y => (Nat.mul_le_mul_right _ he).trans (low z hz y.val y.property))
      (fun y => high z hz y.val y.property)
    apply priced.bound 1 (C+1)
    · intro y
      simp only [Nat.one_mul]
      apply Nat.succ_le_succ
      change CRTBudget.batchClock _ (p (pick z y.val)).k (volume p u (pick z y.val)) ≤ _
      rw [width z y.val]
      exact Nat.mul_le_mul_right _ (support z y.val)
    · intro y
      have h := (support z y.val).trans (cap z y.val)
      change volume p u (pick z y.val)+1 ≤ (C+1)*(w z y.val+1)
      rw [Nat.succ_mul]
      omega

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedCRTProcedure
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two effective CRT procedures for the joint multiplication selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code Space DigitPacking FixedPoint Controlled CRTStream

noncomputable section

set_option maxHeartbeats 2800000 in
/-- A finite native interchange family supplies the fixed-alphabet source files for
both CRT directions. Every reserve guess computes the same exact padded permutation.
For each exponent index the eventually sufficient guesses have the required clock and space. -/
noncomputable def crtProcedure (F : InterchangeROMFamily.NativeFamily) (degree : ℕ) (pos : 0 < degree) (inv : Bool) :
    Procedure degree (.crt inv) := Classical.choice <| by
  let files := selectedFiles F
  let rho (p : Guess) := Generator.midExponent (exponent p)
  let h₀ (p : Guess) : 0 ≤ rho p := mid_pos _
  let h₁ (p : Guess) : rho p ≤ 1 := mid_le_one _
  let X := Sigma (Joint.Job degree inv)
  let z (x : X) := Joint.site degree pos rho h₀ h₁ inv x.1 x.2
  let native (x : X) := (z x).actual
  let u (x : X) := (z x).u
  let f (x : X) := (z x).f
  have small : Dom (fun x => (native x).k) (fun x => size (native x).seed) :=
    Joint.siteSizeDom degree pos rho h₀ h₁ inv
  obtain ⟨need,profile⟩ := CRTKernel.compiledProfile native u f small
    (fun x => by simp [u,Site.u,Site.filmWidth]) files.rectangle files.registers files.effective files.within
    Generator.midExponent mid_pos files.contract
  let pick (p : Guess) (y : Joint.Job degree inv p) : X := ⟨p,y⟩
  let width p (y : Joint.Job degree inv p) := Joint.N degree p y.1.1
  let cut := inputCut degree
  have kEq p (y : Joint.Job degree inv p) : (native (pick p y)).k = addressBits (width p y) :=
    Site.actual_k _
  have volume p (y : Joint.Job degree inv p) : CRTKernel.volume native u (pick p y) ≤ CRTBudget.volume (width p y) :=
    (Site.volume_eq (z (pick p y))).le
  have V : ∃ C : ℕ, ∀ p y, CRTBudget.volume (width p y) ≤ C*(width p y+1) :=
    ⟨9696,fun p y => (CRTBudget.volume_le_linear ((inputCut_ge_two degree p).trans y.1.1.property)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have low p (_ : Joint.Enough need p) (y : Joint.Job degree inv p) (_ : cut p ≤ width p y) :
      payloadBits (exterior p) (native (pick p y)).k ≤ (native (pick p y)).low := by
    rw [kEq]
    exact (Joint.eligible degree pos rho h₀ h₁ inv p y).payload
  have high p (_ : Joint.Enough need p) (y : Joint.Job degree inv p) (_ : cut p ≤ width p y) :
      SynchronizedPermutationBudget.rowFactor (native (pick p y)).k (Generator.midExponent (exponent p)) ≤
        2^(native (pick p y)).A := by
    rw [kEq]
    exact (Joint.eligible degree pos rho h₀ h₁ inv p y).rows
  obtain ⟨arena,tick,run,_,price⟩ := profile pick exponent positionLow positionHigh exterior
    exponent_pr.to_comp positionLow_pr.to_comp positionHigh_pr.to_comp width addressBits CRTBudget.volume cut
    (Joint.Enough need) kEq volume V (fun _ h => h) low high
  exact ⟨Joint.procedureOfProfile degree pos rho h₀ h₁ inv tick arena run need cut price⟩

end
end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end


