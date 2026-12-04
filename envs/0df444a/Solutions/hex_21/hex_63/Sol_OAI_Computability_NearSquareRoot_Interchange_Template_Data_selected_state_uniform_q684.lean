-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:25.118282+00:00
-- url     : https://prove2.me/submissions/69370548-198e-460c-8d9b-0a9a2e16f683

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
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
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedFits

theorem pass {env : Env} {r : Deck} {cap depth : ℕ} (hc : DeckCap cap r) :
    BoundedFits env .pass r r 1 cap depth := ⟨1, le_rfl, .pass hc⟩

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTailBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching successive full-stream recursive interchanges

A single control loop consumes a forest of physical headers, one per call.
It keeps the remaining headers on register one and hands the only copy of the
current payload to the child. Each header crosses between registers twice
over the entire batch. The right-hand jump reuses the loop's continuation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeBatch

open IntegerMultiplication IntegerMultiplication.Code Space

private theorem run_loop {X : Type*} (header payload reply : X → Tree)
    (time : X → ℕ) (invoke : Cmd) (env : Env) (V H S D : ℕ)
    {x y : Tree} {qs : List X} (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (hsize : (headers header qs).count ≤ H)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (loop invoke :: env) invoke
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + S) D)
    (r : Code.Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits (loop invoke :: env) (loop invoke)
      (pile 1 (headers header qs) (pile 0 x r)) (pile 0 y r)
      ((qs.map time).sum + 60*(headers header qs).count)
      (base + dataSpace V H S) (returnSpace H D) := by
  have hw : V + 100*(H+1) ≤ dataSpace V H S := le_max_left ..
  have hc : H + S ≤ dataSpace V H S := le_max_right ..
  have rd : 100*(H+1) ≤ returnSpace H D := le_max_left ..
  have cd : D+1 ≤ returnSpace H D := le_max_right ..
  induction chain with
  | nil x =>
    have raw := hr.pile 0 x
    have tag := raw.pile 1 (.atom false)
    refine (BoundedFits.bit (c := fun _ => .pass) (b := false)
      (BoundedFits.pass (raw.mono (by omega)))
      (tag.mono (by simp only [Tree.count]; omega)) (by omega)).mono ?_ le_rfl le_rfl
    simp [headers,Tree.count]
  | @cons q qs y rest ih =>
    let tail := headers header qs
    let Γ := loop invoke :: env
    let cap := base + dataSpace V H S
    have ht : (header q).count + tail.count + 1 ≤ H := by
      simpa only [headers, Task.forest_cons, Tree.count, tail] using hsize
    have hv := hx q List.mem_cons_self
    have Htail : (headers header qs).count ≤ H := by change tail.count ≤ H; omega
    have next := ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) hy Htail
      (fun k hk => child k (List.mem_cons_of_mem _ hk))
    have saved := hr.pile 1 tail
    have call := child q List.mem_cons_self _ _ saved
    have call' := call.mono le_rfl (show base + tail.count + S ≤ cap by dsimp [cap]; omega) le_rfl
    have rr := (hr.pile 0 (payload q)).pile 1 tail
    have loaded := rr.pile 1 (header q)
    have shell := (hr.pile 0 (payload q)).pile 1 (.fork (header q) tail)
    have trans : Fits Γ prepare (pile 1 (header q) (pile 1 tail (pile 0 (payload q) r)))
        (pile 0 (.fork (header q) (payload q)) (pile 1 tail r)) (42*(header q).count+3) := by
      have mv := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
        (header q) Γ (pile 1 tail (pile 0 (payload q) r))
      have close := fits_pack (header q) (payload q) (pile 1 tail r) 0 Γ
      rw [pile_comm 0 (payload q) r 1 tail (by decide)] at close
      exact mv.join close
    have prep := BoundedFits.of_fits trans (cap := cap) (depth := 42*(header q).count+3)
      (fun j => by have u := loaded j; dsimp only [cap]; omega) le_rfl
    rw [← pile_comm 0 (reply q) r 1 tail (by decide)] at next
    have ret := next.again0
    have calls := call'.join ret cd
    have body := prep.join calls (by omega)
    refine (BoundedFits.pair (c := fun _ => .pass) body
      (shell.mono (by simp only [Tree.count]; dsimp only [cap]; omega)) (by omega)).mono ?_
      le_rfl le_rfl
    simp only [headers, Task.forest_cons, Tree.count, List.map_cons, List.sum_cons, tail] at *
    omega

/-- A fixed batch command, for an arbitrary runtime-length header list.
The non-child time is linear in the total serialized header length. Peak
space takes a maximum between local processing and the child with its
pending headers. It is independent of the number of preceding calls. -/
theorem run_batch {X : Type*} (header payload reply : X → Tree)
    (time : X → ℕ) (invoke : Cmd) (env : Env) (V S D : ℕ)
    {x y : Tree} {qs : List X} (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (loop invoke :: env) invoke
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + S) D)
    (r : Code.Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (batch invoke) (pile 0 (.fork (headers header qs) x) r) (pile 0 y r)
      ((qs.map time).sum + 110*((headers header qs).count+1))
      (base + dataSpace V (headers header qs).count S)
      (returnSpace (headers header qs).count D) := by
  let h := headers header qs
  have hV : x.count ≤ V := by cases chain with
    | nil => exact hy
    | cons q => exact hx q List.mem_cons_self
  have opened : Fits env openBatch (pile 0 (.fork h x) r) (pile 1 h (pile 0 x r))
      (42*h.count+4) :=
    fits_pair (fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) h env (pile 0 x r))
  have work : V + 100*(h.count+1) ≤ dataSpace V h.count S := le_max_left ..
  have depth : 100*(h.count+1) ≤ returnSpace h.count D := le_max_left ..
  have pre := BoundedFits.of_fits opened (cap := base+dataSpace V h.count S)
    (depth := 42*h.count+4) (fun i => by
      have := hr.pile 0 (.fork h x) i
      simp only [Tree.count] at this
      omega) le_rfl
  have execute := run_loop header payload reply time invoke env V h.count S D
    chain hx hy le_rfl child r base hr
  exact (pre.join execute.tie (by omega)).mono (by dsimp only [h] at *; omega) le_rfl le_rfl

end InterchangeBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestResolve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing recursive calls on the bounded P192 stack machine

One fixed command serves all requests of a recursive family. The step proof
may call its body on lower-height requests with arbitrary parked decks.
The outer tie adds one transition and reuses the body's stack bounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication IntegerMultiplication.Code Space

variable {X : Type*}

open IntegerMultiplication.Loom

theorem le_childPeak (budget : X → ℕ) {y : X} {children : List X}
    (hy : y ∈ children) : budget y ≤ childPeak budget children := by
  induction children with
  | nil => simp at hy
  | cons z rest ih =>
    change budget y ≤ max (budget z) (childPeak budget rest)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

theorem childPeak_le (budget : X → ℕ) (children : List X) (bound : ℕ)
    (h : ∀ y ∈ children, budget y ≤ bound) : childPeak budget children ≤ bound := by
  induction children with
  | nil => exact Nat.zero_le _
  | cons z rest ih =>
    exact max_le (h z List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem z hy))

open InterchangeBatch

/-- A full-stream batch calls the surrounding recursive body from underneath
its private loop. The pending headers and the single continuation are the
only local items charged on top of each child's occupied stacks. -/
theorem run_recursive_batch (header payload reply : X → Tree) (time data depth : X → ℕ)
    (parent : Cmd) (env : Env) (V cap ret : ℕ) {x y : Tree} {qs : List X}
    (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (localCap : V + 100 * ((headers header qs).count + 1) ≤ cap)
    (localRet : 100 * ((headers header qs).count + 1) ≤ ret)
    (childCap : ∀ q ∈ qs, (headers header qs).count + data q ≤ cap)
    (childRet : ∀ q ∈ qs, depth q + 1 ≤ ret)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (parent :: env) parent
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + data q) (depth q))
    (deck : Deck) (base : ℕ) (hc : DeckCap base deck) :
    BoundedFits (parent :: env) (batch (.again 1))
      (pile 0 (.fork (headers header qs) x) deck) (pile 0 y deck)
      (((qs.map time).sum + qs.length) + 110 * ((headers header qs).count + 1))
      (base + cap) ret := by
  let H := (headers header qs).count
  have jump (q : X) (hq : q ∈ qs) (d : Deck) (b : ℕ) (hb : DeckCap b d) :
      BoundedFits (loop (.again 1) :: parent :: env) (.again 1)
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q + 1) (b + childPeak data qs) (childPeak depth qs) := by
    obtain ⟨n, hn, run⟩ := (child q hq d b hb).mono le_rfl
      (Nat.add_le_add_left (le_childPeak data hq) b) (le_childPeak depth hq)
    exact ⟨1 + n, by omega, .again rfl run⟩
  have boundCap : childPeak data qs ≤ cap - H :=
    childPeak_le data qs _ fun q hq => by have := childCap q hq; dsimp only [H]; omega
  have boundRet : childPeak depth qs ≤ ret - 1 :=
    childPeak_le depth qs _ fun q hq => by have := childRet q hq; omega
  have price (l : List X) : (l.map fun q => time q + 1).sum = (l.map time).sum + l.length := by
    induction l with
    | nil => simp
    | cons z rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have run := run_batch header payload reply (fun q => time q + 1) (.again 1) (parent :: env)
    V (childPeak data qs) (childPeak depth qs) chain hx hy jump deck base hc
  apply run.mono (by rw [price])
  · apply Nat.add_le_add_left
    exact max_le localCap (by dsimp only [H] at boundCap; omega)
  · exact max_le localRet (by omega)

open IntegerMultiplication.Strip

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.part_len _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_left _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_right _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking and decoding address opcodes

The natural-number syntax uses a unique spelling for every typed instruction.
Validation restricts both indices, checks unit coefficients against the radix,
and distinguishes the missing coefficient from a span with positive numerator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode

open IntegerMultiplication.Port

variable {b n : ℕ}

theorem decode_encode (t : Lag (Fin n) b) : decode (encode t) (valid_encode t) = t := by
  cases t with
  | width a s => rfl
  | pivot a k => rfl
  | gather a k q =>
    cases q with
    | none => rfl
    | some s => simp [decode, encode, s.top.pos, spanOf, eraseSpot]

theorem encode_injective : Function.Injective (@encode b n) := by
  intro s t he
  have e : (⟨encode s, valid_encode s⟩ : {o : Op // Valid b n o}) =
      ⟨encode t, valid_encode t⟩ := Subtype.ext he
  simpa only [decode_encode] using congrArg (fun o => decode o.1 o.2) e

theorem price_decodeWord (w : Word) (h : admissible b n w = true) :
    ((decodeWord w h).map Lag.prices).sum = price w := by
  rw [← price_encode, encode_decodeWord]


end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling pivot descriptors from finite positional data

All radices, field positions and parent dimensions are inputs of the same
polynomial header program. A finite sequence of pivots changes only the
literal installed ahead of this program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeBatch

variable {I J : Type} [DecidableEq J] {b n : ℕ} [NeZero b]
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ)

/-- For a fixed finite pivot program, the actual header generator, the exact
list of calls, and the stream equalities used by the physical batch command.
Each record in every call is one of the original records. -/
theorem pivot_schedule (good : I → Tree → Prop) (pairs : List (J × J))
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree)
    (hgood : ∀ i k, good i (v i k)) :
    ∃ uses : I → List (Request b),
      (∀ i, (uses i).length = pairs.length) ∧
      (∀ i a, a ∈ uses i → (allowed f (countRows (b:=b) ord P G B f) l i a ∧
        ∀ k, good i (a.contents k)) ∧ inherited b (P i) (G i) (B i) a) ∧
      (∀ i, send (plan (metadata b ord pairs,header (f i) (P i) (G i) (B i))) =
        headers Request.header (uses i)) ∧
      ∀ i, Chain Request.payload (Request.job b).reply (stripe (layoutRows ord P G B f i) (v i))
        (uses i) (stripe (layoutRows ord P G B f i) (v i ∘
          (recreation ord (P i) (G i) (B i) (f i) (pivotOps b pairs)
            (pivotOps_legal ord b pairs)).symm)) := by
  induction pairs generalizing v with
  | nil =>
    refine ⟨fun _ => [], fun _ => rfl, by simp, fun _ => rfl, fun i => .nil _⟩
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    let D i := field b (f i)
    let L i := preamble ord (P i) (G i) (D i) (false,x)
    let M i := silence ord (G i) (D i) (false,x) (true,y)
    let S i := appendix ord (G i) (B i) (D i) (true,y)
    let ax (i : I) := twoStops ord (false,x) (true,y) (Or.inl ⟨rfl,rfl⟩)
      (p:=b) (j:=f i) (P:=P i) (G:=G i) (B:=B i)
    let child (i : I) : Request b := ⟨L i, M i, S i, f i, l i, v i ∘ (ax i).view.cast.symm⟩
    let after (i : I) := v i ∘ (reflect ord (.pivot x y) trivial (P i) (G i) (B i) (f i)).symm
    obtain ⟨rest,card,valid,tags,linked⟩ := ih after (fun i _ => hgood i _)
    refine ⟨fun i => child i :: rest i, fun i => congrArg Nat.succ (card i), ?_,
      ?_, ?_⟩
    · intro i a ha
      rcases List.mem_cons.mp ha with rfl | later
      · refine ⟨⟨⟨rfl, (ax i).view.cost.symm, rfl⟩, fun k => hgood i _⟩, ?_⟩
        intro k hk
        change k ∈ (L i ++ M i) ++ S i at hk
        simp only [L,M,S,preamble_false,silence_false_true,appendix_true,List.mem_append] at hk
        simp only [List.mem_append]
        rcases hk with (((hp | h₁) | h₂ | hg | h₃) | h₄ | hs)
        · exact .inr (.inl (.inl hp))
        · exact .inl (source_radix k _ b _ h₁)
        · exact .inl (source_radix k _ b _ h₂)
        · exact .inr (.inl (.inr hg))
        · exact .inl (source_radix k _ b _ h₃)
        · exact .inl (source_radix k _ b _ h₄)
        · exact .inr (.inr hs)
      · exact valid i a later
    · intro i
      change Tree.fork _ (send (plan (metadata b ord pairs,header (f i) (P i) (G i) (B i)))) =
        Tree.fork (child i).header (headers Request.header (rest i))
      rw [tags i]
      exact congrArg (fun h => Tree.fork (send h) (headers Request.header (rest i)))
        (one_header ord (P i) (G i) (B i) b (f i) x y)
    · intro i
      have pre : Request.payload (child i) = stripe (layoutRows ord P G B f i) (v i) := by
        unfold Request.payload
        rw [(ax i).view.packet]
        exact congrArg (stripe _) (funext fun k => congrArg (v i) ((ax i).view.cast.symm_apply_apply k))
      have post : (Request.job b).reply (child i) = stripe (layoutRows ord P G B f i) (after i) := by
        unfold Request.job
        dsimp only
        rw [(ax i).view.packet]
        rfl
      rw [← pre]
      apply Chain.cons
      rw [post]
      exact linked i

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Per-record budget of a binary address mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims

private theorem room_le (s : Tape) : room s ≤ 2 ^ size (shape s) := by
  induction s with
  | nil => decide
  | cons n s ih =>
    have le (r : ℕ) : r ≤ 2^r := by
      induction r with
      | zero => decide
      | succ r h => rw [pow_succ]; have := Nat.one_le_pow r 2 (by decide); omega
    have sz : n ≤ size (tally n) := by rw [size_tally,tally_length]; omega
    calc
      _ ≤ 2^size (tally n) * 2^size (shape s) :=
        Nat.mul_le_mul ((le n).trans (Nat.pow_le_pow_right (by decide) sz)) ih
      _ ≤ _ := by simp only [shape_cons,size_cons,pow_succ,pow_add]; omega

theorem Geometry.bits_le (g : Geometry) : g.bits ≤ 2*size g.desc + 3 := by
  have h := Nat.clog_le_of_le_pow (room_le g.field)
  change 2*Nat.clog 2 (room g.field)+3 ≤ 2*size (shape g.pre,shape g.field,shape g.post)+3
  simp only [size_prod]
  omega

theorem Comparison.budget_le (z : Comparison) (d : ℕ)
    (h₁ : room z.first.field ^ 2 ≤ z.first.rows.count)
    (h₂ : room z.second.field ^ 2 ≤ z.second.rows.count) :
    z.budget d ≤ (z.first.rows.count+1)*localPrice d (size z.desc) := by
  let V := z.first.rows.count
  let h := size z.desc
  have secondV : z.second.rows.count = V := z.aligned.symm
  have sizes : size z.scalar ≤ h ∧ size z.first.desc ≤ h ∧ size z.second.desc ≤ h := by
    change _ ≤ size (z.scalar,z.first.desc,z.second.desc) ∧
      _ ≤ size (z.scalar,z.first.desc,z.second.desc) ∧ _ ≤ size (z.scalar,z.first.desc,z.second.desc)
    simp only [size_prod]
    omega
  have sq (a : ℕ) (ha : 1 ≤ a) (e : a^2 ≤ V) : (a+1)^2 ≤ 4*V := by
    nlinarith [Nat.mul_self_le_mul_self (show a+1 ≤ 2*a by omega)]
  have bits (g : Geometry) (e : size g.desc ≤ h) : g.bits+2 ≤ 2*h+5 := by
    have := g.bits_le
    omega
  have gb (g : Geometry) (e : size g.desc ≤ h) (v : g.rows.count = V) (s : room g.field^2 ≤ V) :
      g.budget ≤ (V+1)*(3*h+10) := by
    have square := sq _ (wide _ g.fieldSolid) s
    have row := Nat.mul_le_mul_left V (bits g e)
    unfold Geometry.budget
    rw [v]
    nlinarith
  have a := gb z.first sizes.2.1 rfl h₁
  have b := gb z.second sizes.2.2 secondV (secondV ▸ h₂)
  have c : z.heightBound + 1 ≤ 8*(h+8) := by
    unfold heightBound
    have := bits z.first sizes.2.1
    have := bits z.second sizes.2.2
    omega
  have cc := Nat.pow_le_pow_left c d
  have current : (V+1)*(z.heightBound + (z.heightBound+1)^d + 2) ≤
      (V+1)*(8*(h+8) + (8*(h+8))^d + 1) := Nat.mul_le_mul_left _ (by omega)
  have hh : h≤(V+1)*h := Nat.le_mul_of_pos_left _ (by omega)
  change h + z.first.budget + z.second.budget + (V+1)*(z.heightBound + (z.heightBound+1)^d + 2) + 1 ≤ _
  change _ ≤ (V+1)*(40*(h+8)+(8*(h+8))^d)
  nlinarith

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Connecting projected addresses and class masks to the actual layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip IntegerMultiplication.Adic
  IntegerMultiplication.Port IntegerMultiplication.Loom IntegerMultiplication.Strip.Dims
open InterchangeROMAddress (location projection projection_correct header)
open InterchangeAffineMask (inspect)

variable {J : Type} {n b f : ℕ} (ord : J ≃ Fin n) (P G B : Tape)
    (validP : solid P) (validG : solid G) (validB : solid B) (hb : 2 ≤ b)

variable [DecidableEq J] [NeZero b]

omit [NeZero b] in
include validP validG validB hb in
/-- Each addressed field occurs on both wings. The two rank enumerations
therefore cost at most a constant times the enclosing volume. -/
theorem square_fit (i : J) : room (field b f)^2 ≤ (arrays ord (line b f) P G B).count := by
  let d := field b f
  let fieldLine := line b f
  let wing := threads fieldLine ord
  have one : fieldLine.count = room d := Dims.space _
  have hD : solid d := goodField hb
  obtain ⟨slot,_⟩ := monoRay fieldLine ord (Adopt.same _) i
  have low : room d ≤ wing.count := by
    rw [show wing.count = _ from slot.view.cost]
    simp only [Board,Series.count_cart,Dims.space]
    rw [one]
    have hl := wide _ (goodRack d hD (ord i).val)
    have hr := wide _ (goodRack d hD (n-(ord i).val-1))
    exact (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_mul_of_pos_left _ hl)
  have z : wing.count*wing.count ≤ (arrays ord fieldLine P G B).count := by
    simp only [arrays,Loom.Path,Board,Series.count_cart,Dims.space]
    have p := wide _ validP
    have g := wide _ validG
    have q := wide _ validB
    have z₁ := Nat.le_mul_of_pos_right wing.count q
    exact (Nat.mul_le_mul_left wing.count (z₁.trans (Nat.le_mul_of_pos_left _ g))).trans
      (Nat.le_mul_of_pos_left _ p)
  exact (by simpa only [pow_two] using (Nat.mul_le_mul low low).trans z)

omit [NeZero b] in
theorem comparison_budget (x y : Spot J) (h : InterchangeAffineMask.Header Word) (d : ℕ) :
    let c := comparison (f:=f) ord P G B validP validG validB hb x y h
    c.budget d ≤ ((arrays ord (line b f) P G B).count+1)*localPrice d (size c.desc) := by
  let c := comparison (f:=f) ord P G B validP validG validB hb x y h
  have h₁ : (arrays ord (line b f) P G B).count = c.first.rows.count := (oneStop ord x).view.cost
  have h₂ : (arrays ord (line b f) P G B).count = c.second.rows.count := (oneStop ord y).view.cost
  have sq := square_fit (f:=f) ord P G B validP validG validB hb x.2
  exact (c.budget_le d (sq.trans h₁.le) (sq.trans h₂.le)).trans (by rw [h₁])

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressCommand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single pivot descriptor kernel and its recursive command

The literal carrying the radix and the cuts varies with the finite template.
The register cutoff, the descriptor kernel and the exponents in its clock
are common to all templates. Neither the descriptor kernel nor the call loop
duplicates the live payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims NearSquareRoot.InterchangeBatch Space
  CommonRegisters RegisterWitness InterchangeSpace
open Filter

variable {X : Type*}

/-- Child time is charged once per element of the linked schedule. Header
construction contributes no term depending on the number of payload cells. -/
theorem run (core : Cmd) (K d : ℕ)
    (ok : ∀ spec h (stream : Tree) env deck,
      Fits env (prepare core spec) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (plan (spec,h))) stream) deck) (headerTime spec h K d))
    (spec : Spec) (h : Header) (hdr payload reply : X → Tree)
    (time data depth : X → ℕ) (parent : Cmd) (env : Env) (V : ℕ)
    {x y : Tree} {qs : List X} (tags : send (plan (spec,h)) = headers hdr qs)
    (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (child : ∀ q ∈ qs, ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) parent (pile 0 (.fork (hdr q) (payload q)) deck)
        (pile 0 (reply q) deck) (time q) (base + data q) (depth q))
    (deck : Deck) (base : ℕ) (hc : DeckCap base deck) :
    let T := headerTime spec h K d
    let H := (headers hdr qs).count
    let input := Tree.fork (send h) x
    BoundedFits (parent :: env) (command core spec)
      (pile 0 input deck) (pile 0 y deck)
      (T + (((qs.map time).sum + qs.length) + 110 * (H + 1)) + 2)
      (base + max (input.count + T) (dataSpace V H (childPeak data qs)))
      (max (T+1) (returnSpace H (childPeak depth qs))) := by
  let T := headerTime spec h K d
  let H := (headers hdr qs).count
  let input := Tree.fork (send h) x
  let cap := max (input.count + T) (dataSpace V H (childPeak data qs))
  let ret := max (T+1) (returnSpace H (childPeak depth qs))
  have pre := ok spec h x (parent :: env) deck
  rw [tags] at pre
  have ready := BoundedFits.of_fits pre (cap:=base+cap) (depth:=T) (fun j => ?_) le_rfl
  · have calls := run_recursive_batch hdr payload reply time data depth parent env V
      (dataSpace V H (childPeak data qs)) (returnSpace H (childPeak depth qs))
      chain hx hy (le_max_left ..) (le_max_left ..)
      (fun q hq => (Nat.add_le_add_left (le_childPeak data hq) H).trans (le_max_right ..))
      (fun q hq => (Nat.succ_le_succ (le_childPeak depth hq)).trans (le_max_right ..))
      child deck base hc
    exact ready.join (calls.mono le_rfl (Nat.add_le_add_left (le_max_right ..) base)
      (le_max_right ..)) (le_max_left ..)
  · have sz := hc.pile 0 input j
    have lo : input.count + T ≤ cap := le_max_left ..
    change (letters (pile 0 input deck) j).length + T ≤ base + cap
    omega

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNativeRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable masked rows for the two native affine instructions

The masks consumed by the color-routing loop are the output of the physical
binary inspector on two projected field words. A width uses its own field for
both projections. A shear uses the earlier control and the later address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Bits IntegerMultiplication.Carry
  InterchangeAffineMask InterchangeROMColors

variable {X : Type} {s : Series X} {P G S : Tape} {p f : ℕ} [NeZero p]

theorem slotRows_signed (e : Slot s P (line p f) S) (a : Span p) (v : X → Tree) :
    (slotRows e a (signedSource a.neg e v)).target.map Prod.snd = s.tab (v ∘ (e.tune (sweep a f)).symm) := by
  rw [slotRows_target]
  cases neg : a.neg with
  | false => simp only [signedSource,widthAction,neg,Bool.false_eq_true,ite_false, if_false]
  | true =>
    congr 1
    funext x
    simp only [signedSource,neg,ite_true, if_true,widthAction,Function.comp_apply]
    change v (e.alter (e.alter x _) (mirror.symm (e.read (e.alter x _)))) = _
    rw [e.fetch,e.later,Equiv.symm_trans_apply,restored (mirror.symm _),Equiv.apply_symm_apply]
    rfl

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineEstimate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pricing an affine mask bank on a native interchange stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic InterchangeROMAddress InterchangeAffineMask InterchangeROMColors

theorem forest_member_count {T : Type} (f : T → Tree) (s : List T) (a : T) (h : a ∈ s) :
    (f a).count ≤ (Task.forest f s).count := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x s ih =>
    rw [Task.forest_cons,Tree.count]
    rcases List.mem_cons.mp h with rfl | hx
    · omega
    · have := ih hx
      omega

private theorem sum_price {T : Type} (s : List T) (p : T → ℕ) (m : ℕ) (h : ∀ t ∈ s, p t ≤ m) :
    costSum p s ≤ s.length*m := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [costSum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Each comparison can use the total serialized descriptor length as its
polynomial argument. The stream itself is traversed linearly per class. -/
theorem bank_price_bound {D : Type} {mask : D → Tree} (desc : D → Tree) (cost : D → ℕ)
    (bank : BankInput D mask) (comparisonCost : ℕ)
    (pair : ∀ k ∈ bank.rows.colors, cost (bank.faces k).1 ≤ comparisonCost ∧
      cost (bank.faces k).2 ≤ comparisonCost) :
    BankInput.total desc cost bank ≤
      (bank.rows.colors.length+1) * (headerCount desc bank + 2*comparisonCost +
        size (bank.rows.source.map Prod.snd) + size (bank.rows.target.map Prod.snd) + 1) := by
  let H := headerCount desc bank
  have entries : ∀ v ∈ bank.configs, pairPrice desc cost v ≤ H + 2*comparisonCost := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show v ∈ bank.rows.colors.map bank.faces from hv)
    have ⟨l,r⟩ := pair k hk
    have tag := forest_member_count (pairDesc desc) bank.configs (bank.faces k) hv
    change (desc (bank.faces k).1).count + (desc (bank.faces k).2).count + 1 ≤ H at tag
    unfold pairPrice
    omega
  have total := sum_price _ _ _ entries
  have length : bank.configs.length = bank.rows.colors.length := List.length_map _
  rw [length] at total
  change costSum _ _ + H + ((bank.rows.colors.length+1) * (_+_+1)) ≤ _
  let V := size (bank.rows.source.map Prod.snd) + size (bank.rows.target.map Prod.snd) + 1
  change costSum _ _ + H + (bank.rows.colors.length+1)*V ≤
    (bank.rows.colors.length+1) *
      (H+2*comparisonCost+size (bank.rows.source.map Prod.snd)+size (bank.rows.target.map Prod.snd)+1)
  rw [show H+2*comparisonCost+size (bank.rows.source.map Prod.snd)+
    size (bank.rows.target.map Prod.snd)+1 = H+2*comparisonCost+V by dsimp only [V]; omega]
  rw [Nat.mul_add (bank.rows.colors.length+1) (H+2*comparisonCost) V,Nat.succ_mul bank.rows.colors.length (H+2*comparisonCost)]
  omega

private theorem monotone_price (d : ℕ) : Monotone (localPrice d) := by
  intro a b h
  unfold localPrice
  gcongr

variable {J : Type} [DecidableEq J] {n b f : ℕ}
    (ord : J ≃ Fin n) (P G S : Tape) (hp : solid P) (hg : solid G) (hs : solid S) (hb : 2 ≤ b)

/-- Uniform native bound for the complete comparison and payload-routing
command, expressed in the descriptor forest physically supplied to the bank. -/
theorem native_price (x y : Spot J) (A B : Row ℕ) (d : ℕ)
    (bank : BankInput Comparison Comparison.result)
    (describes : ∀ k ∈ bank.rows.colors,
      bank.faces k = nativeFaces (f:=f) ord P G S hp hg hs hb x y A B k) :
    let N := (arrays ord (line b f) P G S).count
    let H := headerCount Affine.tag bank
    BankInput.total Affine.tag (Comparison.budget d) bank ≤
      (bank.rows.colors.length+1) * (H + 2*((N+1)*localPrice d H) +
        size (bank.rows.source.map Prod.snd) + size (bank.rows.target.map Prod.snd) + 1) := by
  apply bank_price_bound
  intro k hk
  have mem : bank.faces k ∈ bank.configs := List.mem_map_of_mem (f:=bank.faces) hk
  have bound := forest_member_count (pairDesc Affine.tag) bank.configs (bank.faces k) mem
  let N := (arrays ord (line b f) P G S).count
  let H := headerCount Affine.tag bank
  change size (bank.faces k).1.desc + size (bank.faces k).2.desc + 1 ≤ H at bound
  have face {z : Comparison} (sizeCap : size z.desc ≤ H)
      (price : z.budget d ≤ (N+1)*localPrice d (size z.desc)) :
      z.budget d ≤ (N+1)*localPrice d H :=
    price.trans (Nat.mul_le_mul_left _ (monotone_price d sizeCap))
  obtain before := comparison_budget (f:=f) ord P G S hp hg hs hb x y (literal (b^f) A B k) d
  obtain after_ := comparison_budget (f:=f) ord P G S hp hg hs hb x y (literal (b^f) B A k.swap) d
  rw [describes k hk] at bound ⊢
  exact ⟨face (by omega) before,face (by omega) after_⟩

/-- A field permutation leaves the serialized volume of the entire row
stream unchanged, even when the payload sizes differ at every address. -/
theorem tab_volume_eq {X Y : Type} [Codec Y] (s : Series X) (q : X ≃ X) (v : X → Y) :
    size (s.tab (v ∘ q)) = size (s.tab v) := by
  have perm : (s.explore.map q).Perm s.explore :=
    (List.perm_ext_iff_of_nodup (s.nodup.map q.injective) s.nodup).mpr (fun x =>
      ⟨fun _ => s.complete x,fun _ => List.mem_map.mpr ⟨q.symm x,s.complete _,q.apply_symm_apply x⟩⟩)
  have data := perm.map v
  rw [List.map_map] at data
  change (s.tab (v ∘ q)).Perm (s.tab v) at data
  rw [← costSum_le_length_size,← costSum_le_length_size, data.length_eq]
  exact congrArg (fun n => _+n+1) (data.map size).sum_eq

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirror
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform reversal of one contiguous field in a packed stream

The command accepts three dimension lists and the flat payload. It computes
two sets of cuts, splits first by suffix and then by prefix, reverses each
list of field values, and flattens the result.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom IntegerMultiplication.Adic
  NearSquareRoot.Space

theorem command_fits : ∃ C : ℕ, ∀ (x : Instance) env d base, DeckCap base d →
    BoundedFits env command (pile 0 x.query d) (pile 0 x.answer d)
      (C * (x.work + 1)) (base + C * (x.work + 1)) (C * (x.work + 1)) :=
  mirror_bounded.choose_spec

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirrorNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical field reversal implements the signed affine mirror -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.Space

variable {A : Type} {p f : ℕ} [NeZero p] {P S : Tape} {s : Series A}

omit [NeZero p] in
private theorem flat_rows (w : Pin P × Block p f × Pin S → Tree) :
    (nestedRows P p f S w).flatten.flatten = (Board P (line p f) S).tab w := by
  rw [Series.grouped]
  simp only [Series.grouped (line p f) (layout S)]
  unfold nestedRows Series.tab
  induction (layout P).explore with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,ih]

private theorem reverse_rows (w : Pin P × Block p f × Pin S → Tree) :
    (nestedRows P p f S w).map List.reverse =
      nestedRows P p f S (fun x => w (x.1,mirror x.2.1,x.2.2)) := by
  unfold nestedRows
  rw [Series.map_tab]
  congr 1
  funext z
  exact returning _

omit [NeZero p] in
theorem native_query (e : Slot s P (line p f) S) (hp : 2 ≤ p) (hP : solid P) (hS : solid S)
    (v : A → Tree) :
    (native e hp hP hS v).query =
      Tree.fork (send (shape P,shape (field p f),shape S)) (stripe s v) := by
  change Tree.fork _ (send (nestedRows P p f S (v ∘ e.view.cast.symm)).flatten.flatten) = _
  rw [flat_rows,e.view.route,stripe_eq]
  simp [Function.comp_def,Instance.dims,native]

theorem native_answer (e : Slot s P (line p f) S) (hp : 2 ≤ p) (hP : solid P) (hS : solid S)
    (v : A → Tree) :
    (native e hp hP hS v).answer = stripe s (v ∘ (e.tune mirror).symm) := by
  change send (((nestedRows P p f S (v ∘ e.view.cast.symm)).map List.reverse).flatten.flatten) = _
  rw [reverse_rows,flat_rows,e.view.route,stripe_eq]
  rfl

omit [NeZero p] in
theorem native_cells (e : Slot s P (line p f) S) (hp : 2 ≤ p) (hP : solid P) (hS : solid S)
    (v : A → Tree) : (native e hp hP hS v).cells = s.count := by
  rw [e.view.cost]
  simp only [Instance.cells,native,Board,Series.count_cart,space,line]
  ac_rfl

/-- The same command implements all native negative-width mirrors. It charges
the input header, the one stream of records and one unit per cell. -/
theorem native_command :
    ∃ C : ℕ, ∀ {A : Type} {p f : ℕ} [NeZero p] {P S : Tape} {s : Series A}
      (e : Slot s P (line p f) S) (_ : 2 ≤ p) (_ : solid P) (_ : solid S)
      (v : A → Tree) env d base, DeckCap base d →
      let input := Tree.fork (send (shape P, shape (field p f), shape S)) (stripe s v)
      let cost := C * (input.count + s.count + 1)
      BoundedFits env command (pile 0 input d) (pile 0 (stripe s (v ∘ (e.tune mirror).symm)) d)
        cost (base+cost) cost := by
  obtain ⟨C,h⟩ := command_fits
  refine ⟨C,?_⟩
  intro A p f inst P S s e hp hP hS v env d base hcap
  simpa only [Instance.work,native_cells,native_query,native_answer] using h (native e hp hP hS v) env d base hcap

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirrorCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_left _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_right _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective specialization of a physical native field reversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.Space
  NearSquareRoot.InterchangeROMAddress CommonRegisters RegisterWitness GeneratorSyntax

theorem projector_fits :
    ∃ K d : ℕ, ∀ (place : Location) (h : Header) stream env deck,
      Fits env (selectHeader projector place) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (projection (place,h))) stream) deck) (projectTime K d place h) :=
  exists_projector.choose_spec

/-- The fixed projector and the reversible row segmentation run on the same
input stream, with a single live deck protected beneath both phases. -/
theorem compiled_fits :
    ∃ K d C : ℕ, ∀ {A : Type} {p f : ℕ} [NeZero p] {P S : Tape} {s : Series A}
      (e : Slot s P (line p f) S) (_ : 2 ≤ p) (_ : solid P) (_ : solid S)
      (place : Location) (h : Header)
      (_ : projection (place,h) = (shape P,shape (field p f),shape S))
      (v : A → Tree) env deck base, DeckCap base deck →
      let initial := Tree.fork (send h) (stripe s v)
      let input := Tree.fork (send (shape P,shape (field p f),shape S)) (stripe s v)
      let prep := projectTime K d place h
      let run := C*(input.count+s.count+1)
      BoundedFits env (compiled place) (pile 0 initial deck) (pile 0 (stripe s (v ∘ (e.tune mirror).symm)) deck)
        (prep+run+2) (base+max (initial.count+prep) run) (max (prep+1) run) := by
  obtain ⟨K,d,pre⟩ := projector_fits
  obtain ⟨C,post⟩ := native_command
  refine ⟨K,d,C,?_⟩
  intro A p f inst P S s e hp hP hS place h eq v env deck base hdeck
  let initial := Tree.fork (send h) (stripe s v)
  let input := Tree.fork (send (shape P,shape (field p f),shape S)) (stripe s v)
  let T := projectTime K d place h
  let U := C*(input.count+s.count+1)
  let cap := base+max (initial.count+T) U
  have a := pre place h (stripe s v) env deck
  rw [eq] at a
  have ready : BoundedFits env (selectHeader projector place) (pile 0 initial deck) (pile 0 input deck) T cap T :=
    BoundedFits.of_fits a (fun j => by
      have h := hdeck.pile 0 initial j
      have k : initial.count+T ≤ max (initial.count+T) U := le_max_left ..
      change (letters (pile 0 initial deck) j).length + T ≤ base+max (initial.count+T) U
      omega) le_rfl
  have b := post e hp hP hS v env deck base hdeck
  exact ready.join (b.mono le_rfl (Nat.add_le_add_left (le_max_right ..) base)
    (le_max_right ..)) (le_max_left ..)

private theorem rack_solid (s : Tape) (h : solid s) (k : ℕ) : solid (Loom.Rack s k) := by
  induction k with
  | zero => exact fun _ e => False.elim (List.not_mem_nil e)
  | succ k ih => exact (solid_cat ..).mpr ⟨h,ih⟩

theorem sides_solid {J : Type} {n : ℕ} (ord : J ≃ Fin n) (P G B F : Tape)
    (p : solid P) (g : solid G) (b : solid B) (f : solid F) (slot : Spot J) :
    solid (preamble ord P G F slot) ∧ solid (appendix ord G B F slot) := by
  obtain ⟨s,j⟩ := slot
  cases s <;> simp [leftF,rightF,solid_cat,p,g,b,rack_solid F f]

private theorem field_solid' {p f : ℕ} (h : 2 ≤ p) : solid (field p f) := by
  induction f with
  | zero => exact fun _ e => False.elim (List.not_mem_nil e)
  | succ f ih => exact (solid_cons ..).mpr ⟨h,ih⟩

/-- The two runtime wrappers disappear at a native one-stop projection. -/
theorem compiled_slot :
    ∃ K d C : ℕ, ∀ {J : Type} [DecidableEq J] {n p f : ℕ} [NeZero p]
      (ord : J ≃ Fin n) (slot : Spot J) (P G B : Tape) (_ : solid P) (_ : solid G) (_ : solid B)
      (_ : 2 ≤ p) (v : Keys P G B J (Block p f) → Tree) env deck base, DeckCap base deck →
      let loc := location ord p slot
      let h := header f P G B
      let e := oneStop ord slot (P:=P) (G:=G) (B:=B) (p:=p) (j:=f)
      let rows := arrays ord (line p f) P G B
      let stream := stripe rows v
      let prep := projectTime K d loc h
      let run := C*((Tree.fork (send (projection (loc,h))) stream).count+rows.count+1)
      let original := Tree.fork (send h) stream
      BoundedFits env (compiled loc) (pile 0 original deck)
        (pile 0 (stripe rows (v ∘ (e.tune mirror).symm)) deck)
        (prep+run+2) (base+max (original.count+prep) run) (max (prep+1) run) := by
  obtain ⟨K,d,C,ok⟩ := compiled_fits
  refine ⟨K,d,C,?_⟩
  intro J decid n p f inst ord slot P G B hP hG hB hp v env deck base baseOK
  let eq := projection_correct ord p f P G B slot
  let both := sides_solid ord P G B (field p f) hP hG hB (field_solid' hp) slot
  simpa only [eq] using ok (oneStop ord slot) hp both.1 both.2 _ _ eq v env deck base baseOK

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineStatic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective ROM generation of affine coefficients and carry classes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  GeneratorSyntax InterchangeROMAddress

theorem colors_length (A B : Row ℕ) :
    (colors A B).length=(rowWeight A+1)*(rowWeight B+1) := by
  change (List.range (rowWeight A+1) ×ˢ List.range (rowWeight B+1)).length=_
  simp [List.length_product]

private theorem encoded_size (A : Row ℕ) : size (encoded A) ≤ 2*rowWeight A+5 := by
  simp only [encoded,rowWeight,size_prod,size_word]
  have ha := birthLen A.1
  have hb := birthLen A.2.1
  have hc := birthLen A.2.2
  omega

private theorem catalog_size {α β : Type} [Codec β] (f : α → β) (xs : List α) (C : ℕ)
    (h : ∀ x∈xs, size (f x)+1≤C) : size (xs.map f) ≤ xs.length*C+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e := h x List.mem_cons_self
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,size_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- A cubic numerical majorant for the ROM's complete literal coefficient
and carry catalog, independent of the live row and address width. -/
theorem template_size (A B : Row ℕ) : size (template A B) ≤ 20*(rowWeight A+rowWeight B+1)^3 := by
  let C := 2*(rowWeight A+rowWeight B)+4
  let ids (k : Class ℕ) := (born k.1,born k.2)
  have h := catalog_size ids (colors A B) C (by
    rintro ⟨x,y⟩ hin
    obtain ⟨hx,hy⟩ := List.mem_product.mp hin
    change x∈List.range (rowWeight A+1) at hx
    change y∈List.range (rowWeight B+1) at hy
    have a := List.mem_range.mp hx
    have b := List.mem_range.mp hy
    have u := birthLen x
    have v := birthLen y
    simp only [ids,size_prod,size_word,C]
    omega)
  rw [colors_length] at h
  have u := encoded_size A
  have v := encoded_size B
  change size (encoded A)+size (encoded B)+1+size ((colors A B).map ids)+1 ≤ _
  change _ ≤ (rowWeight A+1)*(rowWeight B+1)*(2*(rowWeight A+rowWeight B)+4)+1 at h
  let W := rowWeight A+rowWeight B+1
  have ha : rowWeight A+1≤W := by dsimp only [W]; omega
  have hb : rowWeight B+1≤W := by dsimp only [W]; omega
  have hc : 2*(rowWeight A+rowWeight B)+4≤4*W := by dsimp only [W]; omega
  have cat := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have normalization : W*W*(4*W)=4*W^3 := by ring
  rw [normalization] at cat
  have wpos : 1≤W := Nat.succ_pos _
  have lift : W≤W^3 := by simpa only [pow_one] using (Nat.pow_le_pow_right wpos (by decide : 1≤3))
  change _ ≤ 20*W^3
  dsimp only [W] at lift ⊢
  dsimp only [W] at cat
  omega

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective affine controls on one native interchange layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

theorem compiled : ∃ K d e : ℕ, ∀ (x : Input InterchangeAffineMask.modulus) env deck base, DeckCap base deck →
    BoundedFits env (compile core x.static) (pile 0 (input x) deck) (pile 0 x.rows.answer deck)
      (time K d e x) (base + (input x).count + time K d e x) (time K d e x) := by
  obtain ⟨K,d,e,h⟩ := (controller InterchangeAffineMask.modulus_poly).choose_spec
  refine ⟨K,d,e,fun x env deck base hc => ?_⟩
  exact BoundedFits.of_fits (h x env deck) (fun i => Nat.add_le_add_right (hc.pile 0 (input x) i) _) le_rfl

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The affine controller's full-stream bound

The catalog length is a template constant. The only live-size term multiplied
by the volume of addresses is polynomial in the compact layout header and the
literal template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom Space AffineAddress

theorem overhead_polynomial (d e : ℕ) : Dom size (overhead d e) := by
  have h : Dom size shapeVolume := (build_poly InterchangeAffineMask.modulus_poly).length
  have a := h.add (Dom.const size 8)
  have b := ((Dom.const size 40).mul a).add (((Dom.const size 8).mul a).pow d)
  have one := Dom.const (size (X:=Template × Header)) 1
  have base := (Dom.base (size (X:=Template × Header))).add one
  exact ((((base.add (base.pow e)).add h).add ((Dom.const size 2).mul b)).add one)

theorem cap_le (K d e : ℕ) :
    ∃ C j, ∀ (N : ℕ) (x : Active), Priced N d x →
      (input x).count + time K d e x ≤ (5*K+3)*work C j N x := by
  obtain ⟨j,C,upper⟩ := overhead_polynomial d e
  refine ⟨C,j,?_⟩
  intro N x priced
  let t := (x.static,x.layout)
  let F := overhead d e t
  let H := shapeVolume t
  let price := localPrice d H
  let V := recordVolume x
  let W := work C j N x
  have fcap : F ≤ C*(size t+1)^j := upper t
  have nf : (N+1)*F ≤ (N+1)*(C*(size t+1)^j) := Nat.mul_le_mul_left _ fcap
  have b1 : V + (N+1)*F ≤ W := by
    change _ ≤ (x.rows.colors.length+1)*(V+(N+1)*(C*(size t+1)^j))
    exact (Nat.add_le_add_left nf _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hF : H+2*price ≤ F := by dsimp only [F,overhead,H,price]; omega
  have aF : size t+1 ≤ F := by dsimp only [F,overhead]; omega
  have pF : (size t+1)^e ≤ F := by dsimp only [F,overhead]; omega
  have ceil_price : H + 2*((N+1)*price) ≤ (N+1)*F := by
    have := Nat.mul_le_mul_left (N+1) hF
    rw [Nat.mul_add,Nat.mul_left_comm (N+1) 2] at this
    have hh := Nat.le_mul_of_pos_left H (show 0<N+1 by omega)
    omega
  have fW : F ≤ W := by have := Nat.le_mul_of_pos_left F (show 0<N+1 by omega); omega
  have bank : BankInput.total tag (Comparison.budget d) x.toBankInput ≤ W := by
    apply priced.trans
    apply Nat.mul_le_mul_left
    change H+2*((N+1)*price)+_+_+1 ≤ V+(N+1)*(C*(size t+1)^j)
    dsimp only [V,recordVolume]
    omega
  have si : size x.static + (input x).count + 1 ≤ W := by
    have := Nat.le_mul_of_pos_left F (show 0<N+1 by omega)
    change size x.static + (size x.layout + size (x.rows.source.map Prod.snd) + 1) + 1 ≤ W
    change size x.static + size x.layout + 1 + 1 ≤ F at aF
    dsimp only [V,recordVolume] at b1
    omega
  have priceW : (size (x.static,x.layout)+1)^e ≤ W := pF.trans fW
  have unitW : 1 ≤ W := by omega
  have timeW : time K d e x ≤ K*(5*W) := by
    apply Nat.mul_le_mul_left
    omega
  change _ ≤ (5*K+3)*W
  rw [Nat.add_mul,Nat.mul_comm 5 K,Nat.mul_assoc]
  omega

variable {J : Type} [DecidableEq J] {n b f : ℕ} [NeZero b] (ord : J ≃ Fin n)
  (P G S : Tape) (hp : solid P) (hg : solid G) (hs : solid S) (hb : 2 ≤ b)

theorem width_priced (x : Spot J) (a : Span b) (v : Keys P G S J (Block b f) → Tree) (d : ℕ) :
    Priced (arrays ord (line b f) P G S).count d (width ord P G S hp hg hs hb x a v) := by
  let z := width ord P G S hp hg hs hb x a v
  have native := native_price ord P G S hp hg hs hb x x
    (InterchangeAffineMask.widthRows a.neg a.top.count a.down.count).1
    (InterchangeAffineMask.widthRows a.neg a.top.count a.down.count).2 d z.toBankInput (fun _ _ => rfl)
  have sizes := congrArg Tree.count z.describes
  change Priced _ _ z
  change shapeVolume (z.static,z.layout) = headerCount tag z.toBankInput at sizes
  unfold Priced
  rw [sizes]
  exact native

theorem gather_priced (x y : Spot J) (legal : Lag.early (ranking ord) x y) (a : Pinpoint b)
    (v : Keys P G S J (Block b f) → Tree) (d : ℕ) :
    Priced (arrays ord (line b f) P G S).count d (gather ord P G S hp hg hs hb x y legal a v) := by
  let z := gather ord P G S hp hg hs hb x y legal a v
  have native := native_price ord P G S hp hg hs hb x y (InterchangeAffineMask.pinRows a).1
    (InterchangeAffineMask.pinRows a).2 d z.toBankInput (fun _ _ => rfl)
  have sizes := congrArg Tree.count z.describes
  change Priced _ _ z
  change shapeVolume (z.static,z.layout) = headerCount tag z.toBankInput at sizes
  unfold Priced
  rw [sizes]
  exact native

/-- Uniform bounds on all actual open calls satisfying the native price
certificate, including every single-field and two-field instruction. -/
theorem run_native : ∃ M C j d : ℕ, ∀ N (x : Active), Priced N d x → ∀ env deck base, DeckCap base deck →
    BoundedFits env (compile core x.static) (pile 0 (input x) deck) (pile 0 x.rows.answer deck)
      (M*work C j N x) (base+M*work C j N x) (M*work C j N x) := by
  obtain ⟨K,d,e,run⟩ := compiled
  obtain ⟨C,j,bound⟩ := cap_le K d e
  refine ⟨5*K+3,C,j,d,?_⟩
  intro N x hx env deck base hbase
  have h := bound N x hx
  exact (run x env deck base hbase).mono (by omega) (by omega) (by omega)

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_left _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_right _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The standalone signed affine width command on native packed records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

private theorem join_bounded {u v : Usage} {c g : Cmd} {x y z : Tree} {env : Env} {r : Deck} {base : ℕ}
    (p : BoundedFits env c (pile 0 x r) (pile 0 y r) u.time (base+u.space) u.depth)
    (q : BoundedFits env g (pile 0 y r) (pile 0 z r) v.time (base+v.space) v.depth) :
    BoundedFits env (c.join g) (pile 0 x r) (pile 0 z r) (joinUsage u v).time
      (base+(joinUsage u v).space) (joinUsage u v).depth := by
  exact (p.mono le_rfl (Nat.add_le_add_left (le_max_left ..) base) le_rfl).join
    (q.mono le_rfl (Nat.add_le_add_left (le_max_right ..) base) (le_max_right ..)) (le_max_left ..)

theorem run_width :
    ∃ K d e Km dm Cm : ℕ, ∀ {J : Type} [DecidableEq J] {n b f : ℕ} [NeZero b]
      (ord : J ≃ Fin n) (P G S : Tape) (hp : solid P) (hg : solid G) (hs : solid S) (hb : 2 ≤ b)
      (slot : Spot J) (a : Span b) (v : Keys P G S J (Block b f) → Tree)
      env deck base, DeckCap base deck →
      let h := header f P G S
      let loc := location ord b slot
      let sl := oneStop (p:=b) (j:=f) (P:=P) (G:=G) (B:=S) ord slot
      let rows := arrays ord (line b f) P G S
      let z := signedSource a.neg sl v
      let x := width ord P G S hp hg hs hb slot a z
      let u := widthUsage a.neg (send h) (stripe rows v) (stripe rows z)
        (mirrorUsage Km dm Cm loc h (stripe rows v) rows.count) (positiveUsage K d e x)
      BoundedFits env (numericWidth b n (slot.1,(ord slot.2).val) a.neg a.top.count a.down.count)
        (pile 0 (.fork (send h) (stripe rows v)) deck)
        (pile 0 (stripe rows (v ∘ (reflect ord (.width slot a) trivial P G S f).symm)) deck)
        u.time (base+u.space) u.depth := by
  obtain ⟨K,d,e,run⟩ := compiled
  obtain ⟨Km,dm,Cm,mirrorRun⟩ := InterchangeROMMirror.compiled_slot
  refine ⟨K,d,e,Km,dm,Cm,?_⟩
  intro J dec n b f nz ord P G S hp hg hs hb slot a v env deck base hd
  let h := header f P G S
  let loc := location ord b slot
  let sl := oneStop (p:=b) (j:=f) (P:=P) (G:=G) (B:=S) ord slot
  let rows := arrays ord (line b f) P G S
  let z := signedSource a.neg sl v
  let x := width ord P G S hp hg hs hb slot a z
  let target := stripe rows (v ∘ (reflect ord (.width slot a) trivial P G S f).symm)
  let lane := positiveUsage K d e x
  let m := mirrorUsage Km dm Cm loc h (stripe rows v) rows.count
  have source : input x = .fork (send h) (stripe rows z) := by
    change Tree.fork (send h) (send ((slotRows sl a z).source.map Prod.snd)) = _
    rw [slotRows_source,stripe_eq]
  have dest : x.rows.answer = target := by
    change send ((slotRows sl a (signedSource a.neg sl v)).target.map Prod.snd) = _
    rw [slotRows_signed]
    exact (stripe_eq _ _).symm
  have advance : BoundedFits env (compile core x.static)
      (pile 0 (.fork (send h) (stripe rows z)) deck) (pile 0 target deck)
      lane.time (base+lane.space) lane.depth := by
    have k := run x env deck base hd
    rw [dest] at k
    rw [← source]
    simpa only [lane,positiveUsage,Nat.add_assoc] using k
  change BoundedFits env (widthCommand a.neg loc x.static)
    (pile 0 (.fork (send h) (stripe rows v)) deck) (pile 0 target deck)
    (widthUsage a.neg (send h) (stripe rows v) (stripe rows z) m lane).time
    (base+(widthUsage a.neg (send h) (stripe rows v) (stripe rows z) m lane).space)
    (widthUsage a.neg (send h) (stripe rows v) (stripe rows z) m lane).depth
  cases eql : a.neg with
  | false =>
    have eqz : z = v := by simp [z,signedSource,eql]
    simpa only [eqz,widthCommand,widthUsage,Bool.cond_false] using advance
  | true =>
    have mir : ∀ r k, DeckCap k r →
        BoundedFits env (InterchangeROMMirror.compiled loc)
          (pile 0 (.fork (send h) (stripe rows v)) r) (pile 0 (stripe rows z) r)
          m.time (k+m.space) m.depth := by
      intro r k hr
      have arm := mirrorRun ord slot P G S hp hg hs hb v env r k hr
      simpa only [m,mirrorUsage,h,loc,rows,z,sl,signedSource,eql,ite_true, if_true] using arm
    have both := restoring_bounded _ (send h) (stripe rows v) (stripe rows z) m env mir deck base hd
    exact join_bounded both advance

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressGather
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a signed gather instruction from its literal and live header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom Space

/-- The fixed affine core and its computed literal execute the gather on the
actual logical payload. The prices depend on the class count, physical row
volume, and a uniform polynomial in the header. -/
theorem gather_command : ∃ M C j : ℕ, ∀ {J : Type} [DecidableEq J] {n b f : ℕ} [NeZero b]
    (ord : J ≃ Fin n) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S) (_ : 2 ≤ b)
    (target control : Spot J) (legal : Lag.early (ranking ord) control target)
    (a : Pinpoint b) (v : Keys P G S J (Block b f) → Tree) env deck base, DeckCap base deck →
    let physical := arrays ord (line b f) P G S
    let h := header f P G S
    let rows := InterchangeAffineMask.pinRows a
    let literal := spec ord b control target rows.1 rows.2
    let source := stripe physical v
    let dest := stripe physical (v ∘ (reflect ord (.gather target control a) legal P G S f).symm)
    let cost := scanPrice M C j (InterchangeAffineMask.colors rows.1 rows.2).length
      literal h physical.count source dest
    BoundedFits env (compile core literal) (pile 0 (.fork (send h) source) deck)
      (pile 0 dest deck) cost (base+cost) cost := by
  obtain ⟨M,C,j,d,ok⟩ := run_native
  refine ⟨M,C,j,?_⟩
  intro J dJ n b f nz ord P G S goodP goodG goodS hb dst ctrl legal a v env deck base hr
  let e := twoStops (p:=b) (j:=f) (P:=P) (G:=G) (B:=S) ord ctrl dst legal
  let native := arrays ord (line b f) P G S
  let z := gather ord P G S goodP goodG goodS hb ctrl dst legal a v
  have fromRows := axisRows_source e a v
  have toRows := axisRows_target e a v
  change z.rows.source.map Prod.snd = native.tab v at fromRows
  change z.rows.target.map Prod.snd = native.tab (v ∘ (reflect ord (.gather dst ctrl a) legal P G S f).symm) at toRows
  have run := ok native.count z (gather_priced ord P G S goodP goodG goodS hb ctrl dst legal a v d)
    env deck base hr
  let ab := InterchangeAffineMask.pinRows a
  have loc : z.static = spec ord b ctrl dst ab.1 ab.2 := rfl
  have hdr : z.layout = header f P G S := rfl
  have colors : z.rows.colors = InterchangeAffineMask.colors ab.1 ab.2 := rfl
  dsimp only
  simp only [input,InterchangeROMColors.Labeled.answer,work,recordVolume,fromRows,toRows,loc,hdr,colors] at run
  simpa only [scanPrice,stripe_eq,size,Nat.mul_assoc] using run

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidthClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_left _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_right _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full-stream bound for the signed width compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom Space AffineAddress InterchangeROMAddress

private theorem mirrorHeader_poly (K d : ℕ) : Dom size (mirrorHeader K d) := by
  let r := fun t : Template × Header => (t.1.1.1,t.2)
  have hr : Poly r := by unfold r; fun_prop
  have hproj := (hr.compose projection_poly).length
  have htime := ((Dom.const (size (X:=Template × Header)) 5).mul
    (show Poly (fun t : Template × Header => t.1.1.1) from by fun_prop).length).add
    ((Dom.const _ K).mul ((hr.length.add (Dom.const _ 1)).pow d))
  exact (((show Poly (fun t : Template × Header => t.2) from by fun_prop).length.add hproj).add
    (htime.add (Dom.const _ 20))).add (Dom.const _ 1)

private theorem mirror_below {K d C : ℕ} {t : Template × Header} {x : Tree} {n w : ℕ}
    (hv : mirrorHeader K d t ≤ w) (hx : x.count ≤ w) (hn : n ≤ w) (_hw : 1 ≤ w) :
    Under (mirrorUsage K d C t.1.1.1 t.2 x n) ((4*C+4)*w) := by
  let q := (Tree.fork (send (projection (t.1.1.1,t.2))) x).count+n+1
  have bound : q ≤ 4*w := by
    dsimp only [q,Tree.count]
    change (send t.2).count + (send (projection (t.1.1.1,t.2))).count + _ + 1 ≤ w at hv
    omega
  have u : C*q ≤ 4*C*w := by
    calc
      _ ≤ C*(4*w) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
  change Under ⟨_,max _ (C*q),max _ (C*q)⟩ _
  unfold Under
  dsimp only [Usage.time,Usage.space,Usage.depth,Tree.count]
  change (send t.2).count + (send (projection (t.1.1.1,t.2))).count +
    InterchangeROMMirror.projectTime K d t.1.1.1 t.2 + 1 ≤ w at hv
  dsimp only [q,Tree.count] at u ⊢
  rw [Nat.add_mul]
  omega

private theorem width_below {neg : Bool} {h x z : Tree} {m lane : Usage} {w A B : ℕ}
    (hh : h.count ≤ w) (hx : x.count ≤ w) (hz : z.count ≤ w) (hw : 1 ≤ w)
    (hm : Under m (A*w)) (hl : Under lane (B*w)) :
    Under (widthUsage neg h x z m lane) ((110+A+B)*w) := by
  rcases hm with ⟨mt,ms,md⟩
  rcases hl with ⟨lt,ls,ld⟩
  rw [Nat.add_mul,Nat.add_mul]
  cases neg <;> simp only [widthUsage,Bool.cond_false,Bool.cond_true,joinUsage,restoreUsage,Under,Tree.count] <;> omega

/-- Every signed width template executes within a single-stream affine scan price
for time, per-register capacity, and return depth. -/
theorem width_command : ∃ M C j : ℕ, ∀ {J : Type} [DecidableEq J] {n b f : ℕ} [NeZero b]
    (ord : J ≃ Fin n) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S) (_ : 2 ≤ b)
    (slot : Spot J) (a : Span b) (v : Keys P G S J (Block b f) → Tree) env deck base,
    DeckCap base deck →
    let physical := arrays ord (line b f) P G S
    let h := header f P G S
    let rows := InterchangeAffineMask.widthRows a.neg a.top.count a.down.count
    let literal := spec ord b slot slot rows.1 rows.2
    let source := stripe physical v
    let dest := stripe physical (v ∘ (reflect ord (.width slot a) trivial P G S f).symm)
    let cost := scanPrice M C j (InterchangeAffineMask.colors rows.1 rows.2).length
      literal h physical.count source dest
    BoundedFits env (numericWidth b n (slot.1,(ord slot.2).val) a.neg a.top.count a.down.count)
      (pile 0 (.fork (send h) source) deck) (pile 0 dest deck) cost (base+cost) cost := by
  obtain ⟨K,d,e,Km,dm,Cm,run⟩ := run_width
  obtain ⟨C₁,j₁,laneBound⟩ := cap_le K d e
  obtain ⟨j₂,C₂,headerBound⟩ := mirrorHeader_poly Km dm
  let C := C₁+C₂+1
  let j := j₁+j₂
  let M := 110+(4*Cm+4)+(5*K+3)
  refine ⟨M,C,j,?_⟩
  intro J dec n b f nz ord P G S hp hg hs hb slot a v env deck base hd
  let h := header f P G S
  let sl := oneStop (p:=b) (j:=f) (P:=P) (G:=G) (B:=S) ord slot
  let cells := arrays ord (line b f) P G S
  let z := signedSource a.neg sl v
  let x := width ord P G S hp hg hs hb slot a z
  let t := (x.static,x.layout)
  let source := stripe cells v
  let dest := stripe cells (v ∘ (reflect ord (.width slot a) trivial P G S f).symm)
  let N := cells.count
  let W := work C j N x
  have zsize : (stripe cells z).count = source.count := by
    change (stripe cells (signedSource a.neg sl v)).count = (stripe cells v).count
    rw [stripe_eq,stripe_eq]
    change size (cells.tab (signedSource a.neg sl v)) = size (cells.tab v)
    cases a.neg <;> simp only [signedSource,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,tab_volume_eq]
  have start := slotRows_source sl a z
  have stop := slotRows_signed sl a v
  change x.rows.source.map Prod.snd = cells.tab z at start
  change x.rows.target.map Prod.snd = cells.tab (v ∘ (reflect ord (.width slot a) trivial P G S f).symm) at stop
  have volume : recordVolume x = source.count+dest.count+1 := by
    simp only [recordVolume,start,stop]
    change (send (cells.tab z)).count+(send (cells.tab _)).count+1 = _
    rw [← stripe_eq,← stripe_eq,zsize]
  have short₁ : C₁*(size t+1)^j₁ ≤ C*(size t+1)^j :=
    Nat.mul_le_mul (by dsimp [C]; omega) (Nat.pow_le_pow_right (by omega) (by dsimp [j]; omega))
  have short₂ : C₂*(size t+1)^j₂ ≤ C*(size t+1)^j :=
    Nat.mul_le_mul (by dsimp [C]; omega) (Nat.pow_le_pow_right (by omega) (by dsimp [j]; omega))
  have wmono : work C₁ j₁ N x ≤ W :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ short₁) _)
  have lane := (laneBound N x (width_priced ord P G S hp hg hs hb slot a z d)).trans
    (Nat.mul_le_mul_left _ wmono)
  have lanes : Under (positiveUsage K d e x) ((5*K+3)*W) := by
    exact ⟨by dsimp [positiveUsage]; omega, lane, by dsimp [positiveUsage]; omega⟩
  have inner : recordVolume x+(N+1)*(C*(size t+1)^j) ≤ W :=
    Nat.le_mul_of_pos_left _ (by omega)
  have positive : 0 < C*(size t+1)^j := Nat.mul_pos (by dsimp [C]; omega) (Nat.pow_pos (by omega))
  have nle : N ≤ W := by
    have p := Nat.le_mul_of_pos_right (N+1) positive
    omega
  have mle : mirrorHeader Km dm t ≤ W := by
    have h₁ := (headerBound t).trans short₂
    have h₂ := Nat.le_mul_of_pos_left (C*(size t+1)^j) (show 0<N+1 by omega)
    omega
  have he : (send h).count ≤ W := by
    have : size t.2 ≤ mirrorHeader Km dm t := by dsimp [mirrorHeader]; omega
    exact this.trans mle
  have src : source.count ≤ W := by rw [volume] at inner; omega
  have one : 1 ≤ W := by rw [volume] at inner; omega
  have mir := mirror_below (C:=Cm) mle src nle one
  have total := width_below (neg:=a.neg) he src (zsize.le.trans src) one mir lanes
  have ok := run ord P G S hp hg hs hb slot a v env deck base hd
  have finish := ok.mono total.1 (Nat.add_le_add_left total.2.1 base) total.2.2
  dsimp only at finish ⊢
  change BoundedFits _ _ _ _ (M*W) (base+M*W) (M*W) at finish
  have price : M*W = scanPrice M C j x.rows.colors.length x.static h N source dest := by
    simp only [W,work,volume,scanPrice,Nat.mul_assoc]
    rfl
  rw [price] at finish
  exact finish

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressOpcode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatch for each operation in a numerical movement program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom CommonRegisters RegisterWitness GeneratorSyntax
  InterchangeROMAddress
open InterchangeAffineMask (gatherRows)

theorem pivot_core : ∃ R K d, (∀ sp, Within R (InterchangeROMAddress.command pivotCore sp)) ∧
    ∀ spec h (stream : Tree) env deck,
      Fits env (InterchangeROMAddress.prepare pivotCore spec) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (plan (spec,h))) stream) deck) (headerTime spec h K d) :=
  exists_core.choose_spec

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressPivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual singleton callback for a numerical pivot -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic InterchangeROMAddress InterchangeAddress InterchangeBatch
  InterchangeSpace Space

private theorem local_dom (K d : ℕ) : Dom size (pivotLocal K d) := by
  let size' := size (X:=Spec × Header)
  have a := Dom.base size'
  have src : Dom size' (fun t => size t.1) := a.mono (fun _ => by simp only [size',size_prod]; omega)
  have hdr : Dom size' (fun t => size t.2) := a.mono (fun _ => by simp only [size',size_prod]; omega)
  have one := Dom.const size' 1
  have comp := (((Dom.const size' 5).mul src).add ((Dom.const size' K).mul ((a.add one).pow d))).add (Dom.const size' 20)
  exact ((comp.add ((Dom.const size' 120).mul (plan_poly.length.add one))).add hdr).add (Dom.const size' 10)

private theorem start {X : Type} {x y : Tree} {payload reply : X → Tree} {qs : List X}
    (len : qs.length = 1) (chain : Chain payload reply x qs y) :
    ∀ q∈qs, payload q = x := by
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  cases chain
  rfl

theorem pivot_command : ∃ K e : ℕ, ∀ {n b f : ℕ} [NeZero b] (P G S : Tape)
    (x y : Fin n) (l : ℕ) (v : Keys P G S (Fin n) (Block b f) → Tree)
    (good : Tree → Prop) (_ : ∀ k, good (v k)),
    let ord := Equiv.refl (Fin n)
    let physical := arrays ord (line b f) P G S
    let h := header f P G S
    let sp := metadata b ord [(x,y)]
    let src := stripe physical v
    let dst := stripe physical (v ∘ (reflect ord (.pivot x y) trivial P G S f).symm)
    let cost := pivotPrice K e sp h src dst
    ∃ qs : List (Request b), qs.length = 1 ∧
      (∀ a∈qs, (a.width = f ∧ a.rows.count = physical.count ∧ a.recordWidth = l) ∧
        (∀ z, good (a.contents z)) ∧ inherited b P G S a) ∧
      ∀ parent env (price data depth : Request b → ℕ),
        (∀ a∈qs, ∀ d base, DeckCap base d → BoundedFits (parent::env) parent
          (pile 0 ((Request.job b).issue a) d) (pile 0 ((Request.job b).reply a) d)
          (price a) (base+data a) (depth a)) →
        ∀ deck base, DeckCap base deck →
          BoundedFits (parent::env) (dispatch b n (Opcode.encode (b:=b) (.pivot x y)))
            (pile 0 (.fork (send h) src) deck) (pile 0 dst deck)
            (cost+(qs.map price).sum) (base+cost+childPeak data qs) (cost+childPeak depth qs) := by
  obtain ⟨_,A,d,_,prep⟩ := pivot_core
  obtain ⟨e,K,big⟩ := local_dom A d
  refine ⟨K,e,?_⟩
  intro n b f nz P G S x y l v good hv
  let ord := Equiv.refl (Fin n)
  let physical := arrays ord (line b f) P G S
  let h := header f P G S
  let sp := metadata b ord [(x,y)]
  let src := stripe physical v
  let dst := stripe physical (v ∘ (reflect ord (.pivot x y) trivial P G S f).symm)
  let V := src.count + dst.count
  let amount := pivotPrice K e sp h src dst
  obtain ⟨all,ct,typed,tags,wire⟩ := InterchangeROMAddress.pivot_schedule
    ord (fun _ : Unit => P) (fun _ => G) (fun _ => S) (fun _ => f) (fun _ => l) (fun _ => good)
    [(x,y)] (fun _ => v) (fun _ => hv)
  let qs := all ()
  have card : qs.length = 1 := ct ()
  have lane : Chain Request.payload (Request.job b).reply src qs dst := by
    convert wire () using 1
    all_goals try with_reducible_and_instances rfl
    simp [dst,physical,layoutRows,pivotOps,recreation]
  refine ⟨qs,card,fun q hq => ?_,?_⟩
  · obtain ⟨⟨sizeEq,payloadGood⟩,shapeGood⟩ := typed () q hq
    exact ⟨sizeEq,payloadGood,shapeGood⟩
  · intro parent env price data depth calls deck base hold
    have hx (q) (hq : q ∈ qs) : (Request.payload q).count ≤ V := by
      rw [start card lane q hq]
      exact Nat.le_add_right ..
    have hy : dst.count ≤ V := Nat.le_add_left ..
    have ready := InterchangeROMAddress.run pivotCore A d prep sp h Request.header Request.payload
      (Request.job b).reply price data depth parent env V (tags ()) lane hx hy calls deck base hold
    let T := headerTime sp h A d
    let H := (headers Request.header qs).count
    have Hsize : size (plan (sp,h)) = H := congrArg Tree.count (tags ())
    have headCharge := big (sp,h)
    change T + 120*(size (plan (sp,h))+1)+size h+10 ≤ K*(size (sp,h)+1)^e at headCharge
    rw [Hsize] at headCharge
    change BoundedFits (parent::env) (InterchangeROMAddress.command pivotCore sp)
      (pile 0 (.fork (send h) src) deck) (pile 0 dst deck)
      (amount+(qs.map price).sum) (base+amount+childPeak data qs) (amount+childPeak depth qs)
    apply ready.mono
    · dsimp only [amount,pivotPrice]
      change T + ((qs.map price).sum+qs.length+110*(H+1))+2 ≤ _
      omega
    · dsimp only [amount,pivotPrice]
      change base + max ((size h + src.count+1) + T)
        (max (V+100*(H+1)) (H+childPeak data qs)) ≤ _
      dsimp only [V]
      omega
    · dsimp only [amount,pivotPrice]
      change max (T+1) (max (100*(H+1)) (childPeak depth qs+1)) ≤ _
      omega

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMajorant
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Freezing mixed-word routing prices at template generation time -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port InterchangeROMAddress
  InterchangeAffineMask KernelComputableAddress

private theorem rows_le (g : Bool) (o : Opcode.Op) :
    rowWeight (affineRows g o).1+rowWeight (affineRows g o).2+1 ≤ coeffWeight o := by
  cases g <;> cases q : Opcode.negative o <;> simp only [affineRows,widthRows,gatherRows,
    Bool.cond_true,Bool.cond_false,q,ite_true, if_true,ite_false, if_false,Bool.false_eq_true,rowWeight,coeffWeight] <;> omega

theorem classes_le (g : Bool) (o : Opcode.Op) :
    (colors (affineRows g o).1 (affineRows g o).2).length ≤ (coeffWeight o)^2 := by
  rw [colors_length,pow_two]
  have bound := rows_le g o
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem location_size (b n : ℕ) (s : Bool × ℕ) :
    size (InterchangeROMMirror.numericLocation b n s) ≤ 2*b + 4*n + 2*s.2 + 12 := by
  simp only [InterchangeROMMirror.numericLocation,size_prod,size_bit,size_tally,tally_length]
  omega

theorem affineLiteral_le (b n : ℕ) (g : Bool) (o : Opcode.Op) :
    size (affineLiteral b n g o) ≤ literalWeight b n o := by
  have h := rows_le g o
  have q := (template_size (affineRows g o).1 (affineRows g o).2).trans
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h 3))
  have a := location_size b n (Opcode.target o)
  have m := location_size b n (Opcode.source o)
  change size (InterchangeROMMirror.numericLocation b n (bif g then Opcode.source o else Opcode.target o)) +
    size (InterchangeROMMirror.numericLocation b n (Opcode.target o)) + 1 +
    size (template (affineRows g o).1 (affineRows g o).2) + 1 ≤ _
  unfold literalWeight ranksWeight
  cases g <;> simp only [Bool.cond_false,Bool.cond_true] at q ⊢ <;> omega

theorem pivotLiteral_le (b n : ℕ) (o : Opcode.Op) :
    size (pivotLiteral b n o) ≤ literalWeight b n o := by
  simp only [pivotLiteral,numericSpec,List.map_cons,List.map_nil,size_prod,size_tally,tally_length,
    size_cons,size_nil,literalWeight,ranksWeight]
  omega

private theorem pairPower {α β : Type} [Codec α] [Codec β] (x : α) (h : β) {s d j : ℕ}
    (hx : size x ≤ s) (hd : d ≤ j) : (size (x,h)+1)^d ≤ (s+2)^j*(size h+1)^j := by
  have split_ : size (x,h)+1 ≤ (s+2)*(size h+1) := by
    change size x + size h + 1 + 1 ≤ (s+2)*(size h+1)
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  rw [← Nat.mul_pow]
  exact (Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left split_ _)

private theorem scan_factor {V N H F A D : ℕ} (hf : 1 ≤ F) (hD : D ≤ A*F*H) :
    V+N*D ≤ ((A+1)*F)*(V+N*H) := by
  have bound := Nat.mul_le_mul_left N hD
  have rearr : N*(A*F*H) = A*F*(N*H) := by ac_rfl
  rw [rearr] at bound
  have own : V ≤ F*V := Nat.le_mul_of_pos_left _ hf
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_add F]
  have expand : A*F*(V+N*H) = A*F*V + A*F*(N*H) := Nat.mul_add ..
  omega

theorem scan_le_perOp {M₀ C₀ d M C K j : ℕ} (hm : M₀ ≤ M) (hc : C₀ ≤ C) (hd : d ≤ j)
    (b n : ℕ) (g : Bool) (o : Opcode.Op) (h : Header) (N : ℕ) (source dest : Tree) :
    Affine.scanPrice M₀ C₀ d (colors (affineRows g o).1 (affineRows g o).2).length
      (affineLiteral b n g o) h N source dest ≤ perOp M C K j b n o * geometry j h N source dest := by
  let F := (literalWeight b n o+2)^j
  let H := (size h+1)^j
  have power := pairPower _ h (affineLiteral_le b n g o) hd
  have D : C₀*(size (affineLiteral b n g o,h)+1)^d ≤ C*F*H := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul hc power
  have inner := scan_factor (V:=source.count+dest.count+1) (N:=N+1) (F:=F)
    (Nat.one_le_pow _ _ (by omega)) D
  have mm := Nat.mul_le_mul hm (Nat.succ_le_succ (classes_le g o))
  have all := Nat.mul_le_mul mm inner
  refine all.trans ?_
  change M*((coeffWeight o)^2+1)*((C+1)*F*geometry j h N source dest) ≤ _
  have re : M*((coeffWeight o)^2+1)*((C+1)*F*geometry j h N source dest) =
      M*((coeffWeight o)^2+1)*(C+1)*F*geometry j h N source dest := by ac_rfl
  rw [re]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right F (by omega))

theorem pivot_le_perOp {K₀ e M C K j : ℕ} (hk : K₀ ≤ K) (he : e ≤ j)
    (b n : ℕ) (o : Opcode.Op) (h : Header) (N : ℕ) (source dest : Tree) :
    pivotPrice K₀ e (pivotLiteral b n o) h source dest ≤ perOp M C K j b n o * geometry j h N source dest := by
  let F := (literalWeight b n o+2)^j
  let G := geometry j h N source dest
  have hH : (size h+1)^j ≤ G := by
    have q := Nat.le_mul_of_pos_left ((size h+1)^j) (show 0<N+1 by omega)
    dsimp only [G,geometry]; omega
  have pow := pairPower _ h (pivotLiteral_le b n o) he
  have D : K₀*(size (pivotLiteral b n o,h)+1)^e ≤ K*F*G := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hk (pow.trans (Nat.mul_le_mul_left F hH))
  have own := Nat.le_mul_of_pos_left G (Nat.pow_pos (a:=literalWeight b n o+2) (n:=j) (by omega))
  have lower : source.count+dest.count ≤ G := by dsimp [G,geometry]; omega
  have cap : (K+1)*F*G ≤ perOp M C K j b n o*G := Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by omega))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at cap
  change K₀*(size (pivotLiteral b n o,h)+1)^e+source.count+dest.count ≤ perOp M C K j b n o*G
  change G ≤ F*G at own
  omega

theorem geometry_source (j : ℕ) (h : Header) (N : ℕ) (src dst : Tree) :
    src.count ≤ geometry j h N src dst := by unfold geometry; omega

theorem geometry_header {j : ℕ} (hj : 1 ≤ j) (h : Header) (N : ℕ) (src dst : Tree) :
    size h + 1 ≤ geometry j h N src dst := by
  have p := Nat.pow_le_pow_right (show 0 < size h+1 by omega) hj
  rw [pow_one] at p
  have q := Nat.le_mul_of_pos_left ((size h+1)^j) (show 0<N+1 by omega)
  unfold geometry
  omega

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A generated affine and recursive instruction sequence on one row

The shape header stays on register one. Each instruction receives a fresh
copy beside the current payload and must return the next payload on register
zero. The payload crosses no register during dispatch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters LoomRegisters Space GeneratorSyntax
  NearSquareRoot.InterchangeBatch

private theorem frame_run (h x : Tree) (env : Env) (r : Deck) :
    Fits env frame (pile 1 h (pile 0 x r)) (pile 0 (.fork h x) (pile 1 h r)) (45*h.count+3) := by
  have dup := fits_clone (i:=1) (j:=0) (u:=2) (by decide) (by decide) (by decide) h env (pile 0 x r)
  have close := fits_pack h x (pile 1 h r) 0 env
  rw [pile_comm 0 x r 1 h (by decide),pile_comm 0 h _ 1 h (by decide)] at close
  exact dup.join close

private theorem body_run {X M : Type} (cmd : M → Cmd) (opcode : X → M) (input output : X → Tree)
    (h : Tree) (env : Env) (time : X → ℕ) (V S D : ℕ) {x y : Tree} {qs : List X}
    (wire : Chain input output x qs y) (src : ∀ z∈qs, (input z).count≤V) (dst : y.count≤V)
    (op : ∀ z∈qs, ∀ deck base, DeckCap base deck →
      BoundedFits env (cmd (opcode z)) (pile 0 (.fork h (input z)) deck) (pile 0 (output z) deck)
        (time z) (base+S) D)
    (r : Deck) (base : ℕ) (hc : DeckCap base r) :
    BoundedFits env (body cmd (qs.map opcode)) (pile 1 h (pile 0 x r)) (pile 0 y r)
      ((qs.map time).sum + (qs.length+1)*(55*(h.count+1)))
      (base+dataSpace V h.count S) (returnSpace h.count D) := by
  have la : V+100*(h.count+1) ≤ dataSpace V h.count S := le_max_left ..
  have sub : h.count+S ≤ dataSpace V h.count S := le_max_right ..
  have lret : 100*(h.count+1) ≤ returnSpace h.count D := le_max_left ..
  have cret : D+1 ≤ returnSpace h.count D := le_max_right ..
  induction wire with
  | nil x =>
    have t := fits_discard 1 h env (pile 0 x r)
    apply (BoundedFits.of_fits t (cap:=base+dataSpace V h.count S) (depth:=returnSpace h.count D)
      (fun i => by have := ((hc.pile 0 x).pile 1 h) i; omega) (by omega)).mono _ le_rfl le_rfl
    simp; omega
  | @cons q qs y more ih =>
    have rest := ih (fun z hz => src z (List.mem_cons_of_mem _ hz)) dst
      (fun z hz => op z (List.mem_cons_of_mem _ hz))
    have size := src q List.mem_cons_self
    have hd := hc.pile 1 h
    have subrun := op q List.mem_cons_self _ _ hd
    have same := subrun.mono le_rfl (by omega : base+h.count+S ≤ base+dataSpace V h.count S) le_rfl
    rw [← pile_comm 0 (output q) r 1 h (by decide)] at rest
    have next := same.join rest cret
    have prep := BoundedFits.of_fits (frame_run h (input q) env r)
      (cap:=base+dataSpace V h.count S) (depth:=45*h.count+3)
      (fun i => by have := ((hc.pile 0 (input q)).pile 1 h) i; omega) le_rfl
    apply (prep.join next (by omega)).mono _ le_rfl le_rfl
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- One shared input header, the exact sum of the actual instruction clocks
(including recursive clocks), and a single copy of the header beside each
child's peak. The return bound is independent of the word length. -/
theorem run {X M : Type} (cmd : M → Cmd) (opcode : X → M) (input output : X → Tree)
    (h : Tree) (env : Env) (time : X → ℕ) (V S D : ℕ) {x y : Tree} {qs : List X}
    (wire : Chain input output x qs y) (src : ∀ z∈qs, (input z).count≤V) (dst : y.count≤V)
    (op : ∀ z∈qs, ∀ deck base, DeckCap base deck →
      BoundedFits env (cmd (opcode z)) (pile 0 (.fork h (input z)) deck) (pile 0 (output z) deck)
        (time z) (base+S) D)
    (r : Deck) (base : ℕ) (hc : DeckCap base r) :
    BoundedFits env (command cmd (qs.map opcode)) (pile 0 (.fork h x) r) (pile 0 y r)
      ((qs.map time).sum + (qs.length+1)*(110*(h.count+1)))
      (base+dataSpace V h.count S) (returnSpace h.count D) := by
  have size : x.count≤V := by cases wire with
    | nil => exact dst
    | cons q => exact src q List.mem_cons_self
  have la : V+100*(h.count+1) ≤ dataSpace V h.count S := le_max_left ..
  have lret : 100*(h.count+1) ≤ returnSpace h.count D := le_max_left ..
  have openRun : Fits env start (pile 0 (.fork h x) r) (pile 1 h (pile 0 x r)) (42*h.count+4) :=
    fits_pair (fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) h env (pile 0 x r))
  have lift := BoundedFits.of_fits openRun (cap:=base+dataSpace V h.count S) (depth:=42*h.count+4)
    (fun i => by have := hc.pile 0 (.fork h x) i; simp only [Tree.count] at this; omega) le_rfl
  have calls := body_run cmd opcode input output h env time V S D wire src dst op r base hc
  apply (lift.join calls (by omega)).mono _ le_rfl le_rfl
  have room : 55*(h.count+1) ≤ (qs.length+1)*(55*(h.count+1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have split : (qs.length+1)*(110*(h.count+1)) =
      (qs.length+1)*(55*(h.count+1))+(qs.length+1)*(55*(h.count+1)) := by ring
  rw [split]
  omega

theorem trace_chain {M A : Type} (act : M → A → A) (row : A → Tree) (s : A) (ms : List M) :
    Chain (fun z : M × A => row z.2) (fun z => row (act z.1 z.2)) (row s) (trace act s ms)
      (row (ms.foldl (fun x m => act m x) s)) := by
  induction ms generalizing s with
  | nil => exact .nil _
  | cons m ms ih => exact .cons (m,s) (ih (act m s))

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMWordLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive call accounting inside the generated address word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeBatch NearSquareRoot.InterchangeSpace

private theorem bill {X Q : Type} (cost : X → ℕ) (docket : X → List Q) (price : Q → ℕ) (xs : List X) :
    (xs.map (fun x => cost x+((docket x).map price).sum)).sum =
      (xs.map cost).sum + ((xs.flatMap docket).map price).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
    omega

theorem summarize {X M Q : Type} (job : Job Q) (cmd : M → Cmd) (opcode : X → M)
    (input output : X → Tree) (docket : X → List Q) (time space depth : X → ℕ)
    (header : Tree) (V : ℕ) {x y : Tree} {xs : List X} (wire : Chain input output x xs y)
    (inner : ∀ q∈xs, Step job (cmd (opcode q)) header (input q) (output q) (docket q)
      (time q) (space q) (depth q))
    (src : ∀ z∈xs, (input z).count≤V) (dst : y.count≤V) :
    Step job (command cmd (xs.map opcode)) header x y (xs.flatMap docket)
      ((xs.map time).sum + (xs.length+1)*(110*(header.count+1)))
      (dataSpace V header.count (childPeak space xs)) (returnSpace header.count (childPeak depth xs)) := by
  intro parent env price data ret child deck base hc
  let s := childPeak space xs
  let d := childPeak depth xs
  let C := childPeak data (xs.flatMap docket)
  let D := childPeak ret (xs.flatMap docket)
  let t (q : X) := time q+((docket q).map price).sum
  have sub {q : X} (hq : q∈xs) (i : Q) (hi : i∈docket q) : i∈xs.flatMap docket :=
    List.mem_flatMap.mpr ⟨q,hq,hi⟩
  have per (q : X) (hq : q∈xs) (r : Deck) (b : ℕ) (hr : DeckCap b r) :
      BoundedFits (parent::env) (cmd (opcode q)) (pile 0 (.fork header (input q)) r)
        (pile 0 (output q) r) (t q) (b+(s+C)) (d+D) := by
    have p := inner q hq parent env price data ret (fun i hi => child i (sub hq i hi)) r b hr
    have e := le_childPeak space hq
    have f := le_childPeak depth hq
    have g := childPeak_le data (docket q) C (fun i hi => le_childPeak data (sub hq i hi))
    have h := childPeak_le ret (docket q) D (fun i hi => le_childPeak ret (sub hq i hi))
    apply p.mono le_rfl <;> dsimp only [s,d] <;> omega
  have outcome := run cmd opcode input output header (parent::env) t V (s+C) (d+D) wire src dst per deck base hc
  have sum := bill time docket price xs
  change (xs.map t).sum = _ at sum
  apply outcome.mono
  · omega
  · dsimp only [dataSpace,s,C]
    omega
  · dsimp only [returnSpace,d,D]
    omega

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_apply _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_symm _root_.OAI.Computability.NearSquareRoot.Interchange.coordinateAddress_trans _root_.OAI.Computability.NearSquareRoot.Interchange.hear_duplexCoords _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_apply _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_symm _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.perm_trans _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_early _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_first _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.querySlots_second _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_left _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.reservePairSlots_right _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_id _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open recursive semantics of every generated address opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom IntegerMultiplication.Adic
  IntegerMultiplication.Port InterchangeROMAddress InterchangeAddress InterchangeROMSequence

private theorem free {b : ℕ} {code_ : Cmd} {h x y : Tree} {t : ℕ}
    (run : ∀ env deck base, Space.DeckCap base deck →
      Space.BoundedFits env code_ (pile 0 (.fork h x) deck) (pile 0 y deck) t (base+t) t) :
    Step (Request.job b) code_ h x y [] t t t := by
  intro parent env _ _ _ _ deck base hbase
  simpa only [InterchangeSpace.childPeak,List.foldr_nil,List.map_nil,List.sum_nil,Nat.add_zero] using
    run (parent::env) deck base hbase

/-- The same finite numerical dispatcher serves all radices and dimensions.
A pivot contributes its unique physical request, and the two nonrecursive
cases consume no calls. The child copies only original cells and inherits
every exposed radix from the layout or the common field. -/
theorem run_step : ∃ c : Clocks, ∀ {n b f : ℕ} [NeZero b] (P G S : Tape)
    (_ : solid P) (_ : solid G) (_ : solid S) (_ : 2 ≤ b) (l : ℕ)
    (op : Lag (Fin n) b) (legal : op.legal (ranking (Equiv.refl (Fin n))))
    (v : Keys P G S (Fin n) (Block b f) → Tree) (good : Tree → Prop) (_ : ∀ k, good (v k)),
    let ord := Equiv.refl (Fin n)
    let s := arrays ord (line b f) P G S
    let h := header f P G S
    let src := stripe s v
    let dst := stripe s (v ∘ (reflect ord op legal P G S f).symm)
    let t := cost c b n (Opcode.encode op) h s.count src dst
    ∃ qs, qs.length = op.prices ∧ (∀ q∈qs, Valid (b:=b) f s.count l P G S good q) ∧
      Step (Request.job b) (dispatch b n (Opcode.encode op)) (send h) src dst qs t t t := by
  obtain ⟨Mw,Cw,jw,width⟩ := Affine.width_command
  obtain ⟨Mg,Cg,jg,gather⟩ := Affine.gather_command
  obtain ⟨K,j,pivot⟩ := pivot_command
  refine ⟨⟨⟨Mw,Cw,jw⟩,⟨Mg,Cg,jg⟩,K,j⟩,?_⟩
  intro n b f nz P G S hP hG hS hb l op leg v good cells
  let ord := Equiv.refl (Fin n)
  cases op with
  | width i a =>
    refine ⟨[],rfl,by simp,free ?_⟩
    exact width ord P G S hP hG hS hb i a v
  | gather i k a =>
    refine ⟨[],rfl,by simp,free ?_⟩
    have run := gather ord P G S hP hG hS hb i k leg a v
    cases a <;> exact run
  | pivot i k =>
    exact pivot P G S i k l v good cells

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressStepClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common, frozen local price for mixed address programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication.Code InterchangeROMAddress

/-- A larger common exponent can also pay for the header saved by the enclosing word. -/
theorem cost_le_perOp_of_degree (c : Clocks) {j : ℕ} (hj : c.maxDegree ≤ j)
    (b n : ℕ) (o : Opcode.Op) (h : Header) (N : ℕ) (src dst : Tree) :
    cost c b n o h N src dst ≤
      perOp c.maxCoefficient c.maxScale c.pivotSize j b n o * geometry j h N src dst := by
  unfold cost
  split
  · exact scan_le_perOp (le_max_left ..) (le_max_left ..)
      (((le_max_left ..).trans (le_max_left ..)).trans hj) b n false o h N src dst
  split
  · exact scan_le_perOp (le_max_right ..) (le_max_right ..)
      (((le_max_right ..).trans (le_max_left ..)).trans hj) b n true o h N src dst
  · exact pivot_le_perOp le_rfl ((le_max_right ..).trans hj) b n o h N src dst

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLegalWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native interpretation and pivot price of a literal address word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  NearSquareRoot.InterchangeBatch NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeAddress

variable {b n : ℕ} [NeZero b] (ord : Fin n ≃ Fin n) (P G B : Tape) (f : ℕ)

private theorem folded (l : List (Legal (b:=b) ord))
    (ok : ∀ m∈l.map Subtype.val, m.legal (ranking ord)) (e : Equiv.Perm (Key (b:=b) (n:=n) P G B f)) :
    l.foldl (fun s o => advance ord P G B f o s) e =
      e.trans (recreation ord P G B f (l.map Subtype.val) ok) := by
  induction l generalizing e with
  | nil => rfl
  | cons o os ih =>
    change List.foldl _ (advance ord P G B f o e) os = _
    rw [ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
    rfl

private theorem length_flat {X Q : Type} (xs : List X) (q : X → List Q) (cost : X → ℕ)
    (h : ∀ z∈xs, (q z).length=cost z) :
    (xs.flatMap q).length=(xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,h _ List.mem_cons_self,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem map_events {U V Z : Type} (a : U → V → V) (v : V) (l : List U) (g : U → Z) :
    (trace a v l).map (fun z => g z.1) = l.map g := by
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map g) (trace_code a v l)

private theorem peak_events {U Z : Type} (l : List U) (g : U → Z) (h : Z → ℕ) :
    childPeak (fun z => h (g z)) l = childPeak h (l.map g) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change max _ (childPeak _ l) = max _ (childPeak _ (l.map g))
    rw [ih]

/-- Each legal P192 instruction contributes its actual child list on the
intermediate permuted row. Concatenation pays each pivot exactly once and
produces the semantic pullback by the full native address permutation. -/
theorem run_legal (cmd : Opcode.Op → Cmd) (header : Tree)
    (ops : List (Lag (Fin n) b)) (leg : ∀ m∈ops, m.legal (ranking ord))
    (v : Key (b:=b) (n:=n) P G B f → Tree) (valid : Request b → Prop)
    (time space depth : Lag (Fin n) b → ℕ)
    (one : ∀ (m : Lag (Fin n) b) (hm : m.legal (ranking ord))
      (e : Equiv.Perm (Key (b:=b) (n:=n) P G B f)),
      ∃ qs : List (Request b), qs.length = m.prices ∧ (∀ q∈qs, valid q) ∧
      Step (Request.job b) (cmd (Opcode.encode m)) header
        (stripe (arrays ord (line b f) P G B) (v ∘ e.symm))
        (stripe (arrays ord (line b f) P G B) (v ∘ (e.trans (reflect ord m hm P G B f)).symm))
        qs (time m) (space m) (depth m)) :
    let rows := arrays ord (line b f) P G B
    let H := header.count
    ∃ qs : List (Request b), qs.length = (ops.map Lag.prices).sum ∧ (∀ q∈qs, valid q) ∧
      Step (Request.job b) (command cmd (ops.map Opcode.encode)) header
        (stripe rows v) (stripe rows (v ∘ (recreation ord P G B f ops leg).symm)) qs
        ((ops.map time).sum+(ops.length+1)*(110*(H+1)))
        (dataSpace (stripe rows v).count H (childPeak space ops)) (returnSpace H (childPeak depth ops)) := by
  intro rows H
  let l := ops.attachWith (fun m => m.legal (ranking ord)) leg
  have erase : l.map Subtype.val=ops := by simp [l]
  let act := advance (b:=b) ord P G B f
  let E := Equiv.Perm (Key (b:=b) (n:=n) P G B f)
  let start : E := Equiv.refl _
  let events := trace act start l
  let pos (z : Legal (b:=b) ord × E) := z.1.val
  let row (s : E) := stripe rows (v ∘ s.symm)
  have wire := trace_chain act row start l
  have ok : ∀ m∈l.map Subtype.val, m.legal (ranking ord) := by simpa only [erase] using leg
  have endEq : List.foldl (fun s o => act o s) start l = recreation ord P G B f ops leg := by
    have h := folded ord P G B f l ok start
    simpa only [erase, start,Equiv.refl_trans] using h
  have ordered (g : Lag (Fin n) b → ℕ) : events.map (fun z => g (pos z)) = ops.map g := by
    have u := map_events act start l (fun z => g z.val)
    rw [←erase,List.map_map]
    exact u
  have order : events.map (fun z => Opcode.encode (pos z))=ops.map Opcode.encode := by
    rw [←erase,List.map_map]
    exact map_events act start l (fun z => Opcode.encode z.val)
  have ids : events.map pos=ops := (map_events act start l Subtype.val).trans erase
  have atoms (z : Legal (b:=b) ord × E) := one z.1.val z.1.property z.2
  choose docket counts trusted runs using atoms
  refine ⟨events.flatMap docket,?_,?_,?_⟩
  · rw [length_flat events docket (fun z => (pos z).prices) (fun z _ => counts z),ordered]
  · intro q hq
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hq
    exact trusted z q hz
  · let input (z : Legal (b:=b) ord × E) := row z.2
    let output (z : Legal (b:=b) ord × E) := row (act z.1 z.2)
    have same (e : E) : (row e).count=(stripe rows v).count :=
      Controlled.stripe_count_perm rows e.symm v
    have result := summarize (Request.job b) cmd (fun z => Opcode.encode (pos z)) input output docket
      (fun z => time (pos z)) (fun z => space (pos z)) (fun z => depth (pos z)) header
      (stripe rows v).count wire (fun z _ => runs z) (fun z _ => (same z.2).le) (same _).le
    have ln := congrArg List.length ids
    simp only [List.length_map] at ln
    rw [show trace act start l=events from rfl,order,ordered,ln,peak_events events pos space,
      peak_events events pos depth,ids,endEq] at result
    exact result

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One effective physical program for a finite word of movements -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress
  InterchangeSpace GeneratorSyntax

theorem cost_congr (c : Clocks) (b n : ℕ) (op : Opcode.Op) (h : Header) (N : ℕ)
    {x y a z : Tree} (hx : x.count = a.count) (hy : y.count = z.count) :
    cost c b n op h N x y = cost c b n op h N a z := by simp only [cost,scan,Affine.scanPrice,pivotPrice,hx,hy]

/-- The complete dispatcher realizes the pullback by the P192 address
permutation. Its sum of local prices, maximum stack prices, and the
number and type of child requests refer to the actual serialized program. -/
theorem run_word : ∃ c : Clocks, ∀ {n b f : ℕ} [NeZero b] (P G S : Tape)
    (_ : solid P) (_ : solid G) (_ : solid S) (_ : 2 ≤ b) (l : ℕ)
    (ops : List (Lag (Fin n) b)) (leg : ∀ m∈ops, m.legal (ranking (Equiv.refl (Fin n))))
    (v : Keys P G S (Fin n) (Block b f) → Tree) (good : Tree → Prop) (_ : ∀ k, good (v k)),
    let ord := Equiv.refl (Fin n)
    let s := arrays ord (line b f) P G S
    let h := header f P G S
    let src := stripe s v
    let dst := stripe s (v ∘ (recreation ord P G S f ops leg).symm)
    let tick := fun o => cost c b n (Opcode.encode o) h s.count src src
    ∃ qs, qs.length = (ops.map Lag.prices).sum ∧
      (∀ q∈qs, Valid (b:=b) f s.count l P G S good q) ∧
      InterchangeROMSequence.Step (Request.job b) (word b n (ops.map Opcode.encode)) (send h) src dst qs
        ((ops.map tick).sum+(ops.length+1)*(110*((send h).count+1)))
        (InterchangeBatch.dataSpace src.count (send h).count (childPeak tick ops))
        (InterchangeBatch.returnSpace (send h).count (childPeak tick ops)) := by
  obtain ⟨c,atomic⟩ := run_step
  refine ⟨c,?_⟩
  intro n b f nz P G S p g s hb l ops leg v good mem
  let ord := Equiv.refl (Fin n)
  let rows := arrays ord (line b f) P G S
  let src := stripe rows v
  let h := header f P G S
  let tick (op : Lag (Fin n) b) := cost c b n (Opcode.encode op) h rows.count src src
  apply InterchangeROMSequence.run_legal ord P G S f (dispatch b n) (send h) ops leg v _ tick tick tick
  intro op hop e
  obtain ⟨qs,card,val,run⟩ := atomic P G S p g s hb l op hop (v ∘ e.symm) good (fun k => mem _)
  let next := e.trans (reflect ord op hop P G S f)
  have same (q : Equiv.Perm _) : (stripe rows (v ∘ q.symm)).count = src.count := by
    simpa only [src,stripe_eq,size] using AffineAddress.tab_volume_eq rows q.symm v
  have eq := cost_congr c b n (Opcode.encode op) h rows.count (same e) (same next)
  refine ⟨qs,card,val,?_⟩
  let t := cost c b n (Opcode.encode op) h rows.count (stripe rows (v ∘ e.symm)) (stripe rows (v ∘ next.symm))
  change InterchangeROMSequence.Step _ _ _ _ _ _ t t t at run
  change t = tick op at eq
  rw [eq] at run
  exact run

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWordRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running the literal word accepted by the finite stage checker -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress InterchangeSpace

/-- The executable word carries only numerical opcodes. Its certified output
permutation and its recursive-call price are those of the decoded legal word. -/
theorem run_raw : ∃ c : Clocks, ∀ {n b f : ℕ} [NeZero b] (P G S : Tape)
    (_ : solid P) (_ : solid G) (_ : solid S) (_ : 2 ≤ b) (l : ℕ)
    (ops : Opcode.Word) (ok : Opcode.admissible b n ops = true)
    (v : Keys P G S (Fin n) (Block b f) → Tree) (good : Tree → Prop) (_ : ∀ k, good (v k)),
    let ord := Equiv.refl (Fin n)
    let s := arrays ord (line b f) P G S
    let h := header f P G S
    let src := stripe s v
    let decoded := Opcode.decodeWord ops ok
    let dst := stripe s (v ∘ (recreation ord P G S f decoded (Opcode.legal_decodeWord ops ok)).symm)
    let tick := fun o => cost c b n o h s.count src src
    ∃ qs, qs.length = Opcode.price ops ∧
      (∀ q∈qs, Valid (b:=b) f s.count l P G S good q) ∧
      InterchangeROMSequence.Step (Request.job b) (word b n ops) (send h) src dst qs
        ((ops.map tick).sum+(ops.length+1)*(110*((send h).count+1)))
        (InterchangeBatch.dataSpace src.count (send h).count (childPeak tick ops))
        (InterchangeBatch.returnSpace (send h).count (childPeak tick ops)) := by
  obtain ⟨c,run⟩ := run_word
  refine ⟨c,?_⟩
  intro n b f nz P G S p g s hb l ops ok v good hgood
  let decoded := Opcode.decodeWord ops ok
  have enc : decoded.map Opcode.encode = ops := Opcode.encode_decodeWord ops ok
  have length := congrArg List.length enc
  simp only [List.length_map] at length
  let tick (o : Opcode.Op) := cost c b n o (header f P G S) (arrays (Equiv.refl (Fin n)) (line b f) P G S).count
    (stripe (arrays (Equiv.refl (Fin n)) (line b f) P G S) v) (stripe (arrays (Equiv.refl (Fin n)) (line b f) P G S) v)
  have peak (w : List (Lag (Fin n) b)) : childPeak (fun o => tick (Opcode.encode o)) w =
      childPeak tick (w.map Opcode.encode) := by
    induction w with
    | nil => rfl
    | cons m w ih => exact congrArg (max (tick (Opcode.encode m))) ih
  have mapped : decoded.map (fun o => tick (Opcode.encode o)) = ops.map tick := by
    rw [← enc,List.map_map]
    rfl
  have peak' := peak decoded
  rw [enc] at peak'
  obtain ⟨qs,card,typed,hstep⟩ := run P G S p g s hb l decoded (Opcode.legal_decodeWord ops ok) v good hgood
  refine ⟨qs,card.trans (Opcode.price_decodeWord ops ok),typed,?_⟩
  change InterchangeROMSequence.Step _ (word b n (decoded.map Opcode.encode)) _ _ _ qs
    ((decoded.map (fun o => tick (Opcode.encode o))).sum + (decoded.length+1)*_)
    (InterchangeBatch.dataSpace _ _ (childPeak (fun o => tick (Opcode.encode o)) decoded))
    (InterchangeBatch.returnSpace _ (childPeak (fun o => tick (Opcode.encode o)) decoded)) at hstep
  rwa [enc,mapped,length,peak'] at hstep

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMWordPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable coefficient for the whole address word

Each instruction has a frozen numerical weight. The header maintenance
performed by the sequence contributes one additional fixed cost per opcode.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.InterchangeBatch NearSquareRoot.InterchangeSpace

theorem Step.mono {Q : Type} {job : Job Q} {cmd : Cmd} {h x y : Tree} {children : List Q}
    {t s d T S D : ℕ} (run : Step job cmd h x y children t s d)
    (ht : t ≤ T) (hs : s ≤ S) (hd : d ≤ D) : Step job cmd h x y children T S D := by
  intro parent env clock data ret ih r b hb
  exact (run parent env clock data ret ih r b hb).mono (by omega) (by omega) (by omega)

private theorem total_le {U : Type} (ms : List U) (c coeff : U → ℕ) (G : ℕ)
    (hc : ∀ z∈ms, c z ≤ coeff z*G) : (ms.map c).sum ≤ (ms.map coeff).sum*G := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (hc m List.mem_cons_self) (ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)))

private theorem peak_le {U : Type} (ms : List U) (c coeff : U → ℕ) (G : ℕ)
    (hc : ∀ z∈ms, c z ≤ coeff z*G) : childPeak c ms ≤ (ms.map coeff).sum*G := by
  apply childPeak_le
  intro z hz
  exact (hc z hz).trans (Nat.mul_le_mul_right G (List.single_le_sum
    (fun n _ => Nat.zero_le n) (coeff z) (List.mem_map_of_mem (f:=coeff) hz)))

/-- Time, data space, and return depth have a common computable coefficient
under any geometry which covers the physical row and header. -/
theorem scaled {Q U : Type} (job : Job Q) (cmd : Cmd) (header x y : Tree) (children : List Q)
    (ms : List U) (time space depth coeff : U → ℕ) (V G : ℕ)
    (hs : V≤G) (hh : header.count+1≤G)
    (ht : ∀ z∈ms, time z ≤ coeff z*G) (hsp : ∀ z∈ms, space z ≤ coeff z*G)
    (hd : ∀ z∈ms, depth z ≤ coeff z*G)
    (run : Step job cmd header x y children
      ((ms.map time).sum +(ms.length+1)*(110*(header.count+1)))
      (dataSpace V header.count (childPeak space ms))
      (returnSpace header.count (childPeak depth ms))) :
    let F := weight (ms.map coeff).sum ms.length * G
    Step job cmd header x y children F F F := by
  dsimp only
  have t := total_le ms time coeff G ht
  have s := peak_le ms space coeff G hsp
  have d := peak_le ms depth coeff G hd
  have u := Nat.mul_le_mul_left (ms.length+1) (Nat.mul_le_mul_left 110 hh)
  have localCap : 110*G ≤ 110*(ms.length+1)*G :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have admin : (ms.length+1)*(110*G)=110*(ms.length+1)*G := by ring
  rw [admin] at u
  unfold weight
  simp only [Nat.add_mul]
  apply Step.mono run
  · omega
  · unfold dataSpace
    apply max_le
    · omega
    · omega
  · unfold returnSpace
    apply max_le
    · omega
    · omega

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWordBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frozen numerical cost of an effective native movement word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress InterchangeSpace

/-- All geometry-independent prices can be computed as soon as the template
is selected. The geometry uses only the actual packed input volume, the
number of addresses and the unary header, raised to a fixed absolute power. -/
theorem run_raw_scaled : ∃ M C K j : ℕ, 1 ≤ j ∧ ∀ {n b f : ℕ} [NeZero b] (P G S : Tape)
    (_ : solid P) (_ : solid G) (_ : solid S) (_ : 2 ≤ b) (l : ℕ)
    (ops : Opcode.Word) (ok : Opcode.admissible b n ops = true)
    (v : Keys P G S (Fin n) (Block b f) → Tree) (good : Tree → Prop) (_ : ∀ k, good (v k)),
    let ord := Equiv.refl (Fin n)
    let s := arrays ord (line b f) P G S
    let h := header f P G S
    let src := stripe s v
    let decoded := Opcode.decodeWord ops ok
    let dst := stripe s (v ∘ (recreation ord P G S f decoded (Opcode.legal_decodeWord ops ok)).symm)
    let F := wordWeight M C K j b n ops * geometry j h s.count src src
    ∃ qs, qs.length = Opcode.price ops ∧
      (∀ q∈qs, Valid (b:=b) f s.count l P G S good q) ∧
      InterchangeROMSequence.Step (Request.job b) (word b n ops) (send h) src dst qs F F F := by
  obtain ⟨c,run⟩ := run_raw
  let j := max 1 c.maxDegree
  have hj : 1 ≤ j := le_max_left ..
  refine ⟨c.maxCoefficient,c.maxScale,c.pivotSize,j,hj,?_⟩
  intro n b f nz P G S p g s hb l ops ok v good hgood
  let r := arrays (Equiv.refl (Fin n)) (line b f) P G S
  let h := header f P G S
  let src := stripe r v
  let tick (o : Opcode.Op) := cost c b n o h r.count src src
  let a := perOp c.maxCoefficient c.maxScale c.pivotSize j b n
  let geom := geometry j h r.count src src
  have coeff (o) (_ : o ∈ ops) : tick o ≤ a o * geom := cost_le_perOp_of_degree c (le_max_right ..) b n o h r.count src src
  obtain ⟨qs,card,typed,step⟩ := run P G S p g s hb l ops ok v good hgood
  refine ⟨qs,card,typed,?_⟩
  exact InterchangeROMSequence.scaled _ _ _ _ _ qs ops tick tick tick a src.count geom
    (geometry_source j h r.count src src) (geometry_header hj h r.count src src) coeff coeff coeff step

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeVerifiedAtlas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native rectangle layouts and routing programs read from a passing certificate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port StageLedger StageRoute RectangleAtlas Support InterchangeSlots InterchangeStageLift

variable {L B H : Type} [DecidableEq L] [Fintype L] [Fintype B]
  {r : B → Rectangle L} {a m b : ℕ} (w : Catalog r a m b) (hb : 1 < b) (hw : valid w = true)

private theorem reverse_act (c : Chart r m) (f : ℕ) (x : Duplex (Fin (a+m+a)) (Tower b f)) :
    (reverseList (w c)).foldl (Lag.fire f) x = (chartEquiv w hb hw c f).symm x := by
  have h := Lag.backlist f ((chartEquiv w hb hw c f).symm x) (w c) Fin.val (legal_at w hb hw c)
  change (reverseList (w c)).foldl (Lag.fire f) (chartEquiv w hb hw c f ((chartEquiv w hb hw c f).symm x)) = _ at h
  simpa using h

theorem instructions_act {I J : H → L} (v : Move r (Fin m) I J) (f : ℕ)
    (x : Duplex (Fin (a+m+a)) (Tower b f)) :
    (instructions w v).foldl (Lag.fire f) x = (layout w hb hw f).perm v x := by
  cases v with
  | idle | prepare | align => rfl
  | restore | unalign => exact reverse_act w hb hw _ f x
  | gather j t => rcases t with ⟨i,_ | d⟩ <;> rfl
  | distribute j t => rcases t with ⟨i,_ | d⟩ <;> exact reverse_act w hb hw _ f x

open IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic

theorem native_move [NeZero b] {I J : H → L} (v : Move r (Fin m) I J)
    (P G B : Tape) (f : ℕ) :
    let ord := Equiv.refl (Fin (a+m+a))
    recreation ord P G B f (instructions w v) (instructions_legal w hb hw v) =
      (extendLayout P G B (layout w hb hw f)).perm v := by
  intro ord
  apply Equiv.ext
  intro x
  apply square.injective
  rw [extendLayout_perm,square_extendDomain]
  exact (fore ord (instructions w v) (instructions_legal w hb hw v) x).trans
    (congrArg (fun y => (y,watcher x)) (instructions_act w hb hw v f (chase x)))

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralFibre
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting physical spectral sweeps to the main fields

The selected main pairs are embedded in the complete P192 address, with the
reserve pairs and outer tape positions fixed. A forward sweep, or a reversed
inverse sweep, agrees on each such fibre with the spectral map of the main cube.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeSpectralFibre

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress SwapSpectrum

section Payload

open Interchange StageRoute

variable {X A D L Q U H : Type} {r : U → Rectangle L} {I J : H → L}

theorem withPayload_perm (D : Type) (g : Layout r Q X) (op : Move r Q I J) :
    (withPayload D g).perm op = (g.perm op).prodCongr (Equiv.refl D) := by
  cases op with
  | gather j t => rcases t with ⟨_, _ | _⟩ <;> rfl
  | distribute j t => rcases t with ⟨_, _ | _⟩ <;> rfl
  | _ => rfl

end Payload

end InterchangeSpectralFibre

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the exact address word selected by a stage operand

The same raw chart lookup supplies both the emitted code and its recursive
price. The interpretation theorem uses the catalog verified by the selected
template. Its exact word ledger is valid for every address and every
choice of payload predicate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMStage InterchangeAddress
  InterchangeROMRepair.Physical GeneratorSyntax InterchangeSpace

theorem operand_decode {j threshold : ℕ} {x : Data} (h : Valid j threshold x)
    (μ : (roleRealization h).NativeMove) :
    Opcode.decodeWord (lookup x.chart ((roleRealization h).operand μ)) (operand_admissible h μ) =
      AddressROM.instructions (catalog h) μ := by
  apply List.map_injective_iff.mpr Opcode.encode_injective
  exact (Opcode.encode_decodeWord _ _).trans (lookup_operand h μ)

theorem operand_perm {j threshold f : ℕ} {x : Data} [NeZero x.b] (h : Valid j threshold x)
    (μ : (roleRealization h).NativeMove) (P G S : Tape) :
    let word := lookup x.chart ((roleRealization h).operand μ)
    let ops := Opcode.decodeWord word (operand_admissible h μ)
    recreation (Equiv.refl _) P G S f ops (Opcode.legal_decodeWord word (operand_admissible h μ)) =
      (nativeLayout h P G S f).perm μ := by
  dsimp only
  have replace (ops : List (Lag (Fin (x.a+x.m+x.a)) x.b))
      (legal : ∀ m ∈ ops, m.legal (ranking (Equiv.refl _)))
      (eqn : ops = AddressROM.instructions (catalog h) μ) :
      recreation (Equiv.refl _) P G S f ops legal = (nativeLayout h P G S f).perm μ := by
    subst ops
    exact AddressROM.native_move (catalog h) (radix_gt_one h) (catalog_valid h) μ P G S f
  exact replace _ _ (operand_decode h μ)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computed local costs of selected native movement words -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeROMStage InterchangeAddress GeneratorSyntax

private theorem chart_sum_le {A : Type} (f : A → ℕ) {l : List A} {a : A} (h : a ∈ l) :
    f a ≤ l.foldr (fun w n => f w+n) 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem moveWeight_le (M C K e : ℕ) (x : Data) (μ : Frame.Move) :
    moveWeight M C K e x μ ≤ moveWeightMax M C K e x := by
  let cost := OpcodeProgram.wordWeight M C K e x.b (x.a+x.m+x.a)
  let sum := x.chart.foldr (fun w n => cost w + cost (w.reverse.map rewindOp) + n) 0
  change cost (lookup x.chart μ) ≤ 1 + cost [] + sum
  rcases μ with _ | ⟨b,i⟩
  · change cost [] ≤ _
    omega
  · by_cases hi : i < x.chart.length
    · let w := x.chart[i]
      have hw : w ∈ x.chart := List.getElem_mem hi
      have hs : cost w + cost (w.reverse.map rewindOp) ≤ sum :=
        chart_sum_le (fun w => cost w+cost (w.reverse.map rewindOp)) hw
      have he : FlatAtlas.chart x.chart i = w := List.getD_eq_getElem _ _ hi
      cases b <;> simp only [lookup,he,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] <;> omega
    · have he : FlatAtlas.chart x.chart i = [] := by simp [FlatAtlas.chart,List.getD,hi]
      cases b <;> simp only [lookup,he,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,List.reverse_nil,List.map_nil] <;> omega

/-- All selected words use one common absolute tuple of compiler constants.
Their actual child sums and peaks remain available in `Step`. -/
theorem selected_word_run_scaled : ∃ M C K e : ℕ, 1 ≤ e ∧ ∀ {j threshold f l : ℕ}
    {x : Data} [NeZero x.b] (h : Valid j threshold x) (μ : (roleRealization h).NativeMove)
    (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
    (v : x.Address P G S f → Tree) (good : Tree → Prop) (_ : ∀ a, good (v a)),
    let hdr := InterchangeROMAddress.header f P G S
    let rows := x.stageRows P G S f
    let operand := (roleRealization h).operand μ
    let src := stripe rows v
    let dst := stripe rows (v ∘ ((nativeLayout h P G S f).perm μ).symm)
    let F := moveWeight M C K e x operand * OpcodeProgram.geometry e hdr rows.count src src
    ∃ qs, qs.length = wordPrice h μ ∧
      (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f rows.count l P G S good q) ∧
      InterchangeROMSequence.Step (Request.job x.b) (x.moveCmd operand) (send hdr) src dst qs F F F := by
  obtain ⟨M,C,K,e,he,run⟩ := OpcodeProgram.run_raw_scaled
  refine ⟨M,C,K,e,he,?_⟩
  intro j threshold f l x nz h μ P G S p g s v good hv
  have res := run P G S p g s (radix_gt_one h) l
    (lookup x.chart ((roleRealization h).operand μ)) (operand_admissible h μ) v good hv
  dsimp only at res
  rw [operand_perm h μ P G S] at res
  exact res

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intermediate semantic banks of the eleven-stage rectangle script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage.Frame.Realization
open Interchange StageRoute StageScript InterchangeROMStageTable InterchangeROMRepair

variable {g : Frame} (r : Realization g) {X : Type}

variable (p lanes : ℕ) [Fact p.Prime]
  (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ)

variable (π : r.NativeMove → Equiv.Perm X) (data : Fin g.labels → X → Fin lanes → ZMod p)

theorem states_route (k : Fin 6) (u : r.Boundary (routePos k+1)) (a : X) :
    r.states p lanes minor base query π data (routePos k+1) u a =
      r.states p lanes minor base query π data (routePos k) (r.srcAt k u) ((π (r.moveAt k u)).symm a) := by
  fin_cases k <;> rfl

end InterchangeROMStage.Frame.Realization

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifySelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Twelve boundary states of the selected native pencil -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data

open InterchangeROMStage InterchangeROMStageTable InterchangeROMRepair InterchangeSpectralFibre
  StageScript IntegerMultiplication.Strip.Dims

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

theorem stageStates_route (h : Valid j threshold x) (v : x.Wide P G S f D) (k : Fin 6)
    (z : (roleRealization h).Boundary (Frame.Realization.routePos k+1)) (a : x.Address P G S f × D) :
    let r := roleRealization h
    let π := (withPayload D (nativeLayout h P G S f)).perm (I:=r.sel true) (J:=r.sel false)
    stageStates h v (Frame.Realization.routePos k+1) z a =
      stageStates h v (Frame.Realization.routePos k) (r.srcAt k z) ((π (r.moveAt k z)).symm a) :=
  (roleRealization h).states_route ..

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordState
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual child ledgers between successive typed sparse movement states

Each move permutes complete payload records. Its output is the register
occurrence in the verified eleven-operation trajectory. The record-width,
inherited shape, and finite ground-symbol assertions hold on the contents of
every recursive child appearing in the returned ledger.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom InterchangeROMStage
  InterchangeAddress InterchangeSpectralFibre InterchangeROMTable Space

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

theorem stateRecord_good (h : Valid j threshold x) (pay : Series D) (v : x.Wide P G S f D)
    (n : ℕ) (row : (roleRealization h).Boundary n) (d : x.WideIndex) (a : x.Address P G S f) :
    x.recordGood pay (stateRecord h pay v n row d a) :=
  ⟨fun k => stageStates h v n row (a,k) d, rfl⟩

theorem stateRecord_move (h : Valid j threshold x) (pay : Series D) (v : x.Wide P G S f D)
    (k : Fin 6) (z : (roleRealization h).Boundary (Frame.Realization.routePos k+1)) (d : x.WideIndex) :
    let r := roleRealization h
    let n := Frame.Realization.routePos k
    stateRecord h pay v n (r.srcAt k z) d ∘ ((nativeLayout h P G S f).perm (r.moveAt k z)).symm =
      stateRecord h pay v (n+1) z d := by
  funext a
  apply congrArg (stripe pay)
  funext y
  have ht := stageStates_route h v k z (a,y)
  dsimp only at ht
  erw [withPayload_perm D (nativeLayout h P G S f) ((roleRealization h).moveAt k z)] at ht
  exact congrArg (fun val : x.WideIndex → x.Ground => numeral (val d).val) ht.symm

/-- The local movement program contract supplied to `execute_route`. The
induction hypothesis on the recursive parent is quantified by `Step`, so it
can charge the actual requests once at any subsequent recursive depth. -/
theorem selected_state_word_run : ∃ M C K e : ℕ, 1 ≤ e ∧ ∀ {j threshold f l : ℕ}
    {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    (h : Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
    {D : Type} (pay : Series D) (v : x.Wide P G S f D)
    (k : Fin 6) (z : (roleRealization h).Boundary (Frame.Realization.routePos k+1)) (d : x.WideIndex),
    let r := roleRealization h
    let n := Frame.Realization.routePos k
    let op := r.moveAt k z
    let μ := r.operand op
    let hdr := InterchangeROMAddress.header f P G S
    let rows := x.stageRows P G S f
    let u := stripe rows (stateRecord h pay v n (r.srcAt k z) d)
    let y := stripe rows (stateRecord h pay v (n+1) z d)
    let F := moveWeight M C K e x μ * OpcodeProgram.geometry e hdr rows.count u u
    ∃ qs, qs.length = wordPrice h op ∧
      (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f rows.count l P G S (x.recordGood pay) q) ∧
      InterchangeROMSequence.Step (Request.job x.b) (x.moveCmd μ) (send hdr) u y qs F F F := by
  obtain ⟨M,C,K,e,he,run⟩ := selected_word_run_scaled
  refine ⟨M,C,K,e,he,?_⟩
  intro j threshold f l x nz hp h P G S p g s D pay v k z d
  let r := roleRealization h
  let n := Frame.Realization.routePos k
  have res := run (l := l) h (r.moveAt k z) P G S p g s
    (stateRecord h pay v n (r.srcAt k z) d) (x.recordGood pay) (stateRecord_good h pay v n (r.srcAt k z) d)
  dsimp only at res
  rw [stateRecord_move h pay v k z d] at res
  exact res

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolume
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of a rendered interchange bank on bounded-width packed records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStage InterchangeROMStageTable InterchangeROMTable

theorem numeral_size_le {p : ℕ} [NeZero p] (a : ZMod p) : (numeral a.val).count ≤ 2*p+1 := by
  change size (tally a.val) ≤ _
  rw [size_tally,tally_length]
  have := a.val_lt
  omega

theorem stream_size {A : Type} {Y : A → Type} {p : ℕ} [NeZero p] (addr : Series A)
    (pay : (a : A) → Series (Y a)) (width : ℕ) (hw : ∀ a, (pay a).count ≤ width)
    (v : (a : A) → Y a → ZMod p) :
    (stripe addr fun a => stripe (pay a) fun k => numeral (v a k).val).count + 1 ≤
      (addr.count*(width+1)+1) * (2*p+2) := by
  have inner (a : A) :
      (stripe (pay a) (fun k => numeral (v a k).val)).count ≤ width*(2*p+2)+1 := by
    have h := stripe_size (pay a) _ (2*p+1) (fun k => numeral_size_le (v a k))
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hw a)) _)
  have outer := stripe_size addr _ _ inner
  change _ ≤ addr.count*(width*(2*p+2)+2)+1 at outer
  calc
    _ ≤ addr.count*(width*(2*p+2)+2)+2 := by omega
    _ ≤ addr.count*(width*(2*p+2)+(2*p+2))+(2*p+2) := by gcongr <;> omega
    _ = _ := by ring

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordUniform
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One computable movement coefficient for every scalar row of a chosen stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMTable Space

private theorem geom {p : ℕ} [NeZero p] {A D : Type} (rows : Series A) (pay : Series D)
    (x : A → D → ZMod p) (e : ℕ) (hdr : InterchangeROMAddress.Header) :
    let u := stripe rows fun a => stripe pay fun d => numeral (x a d).val
    OpcodeProgram.geometry e hdr rows.count u u ≤
      (2*(2*p+2)+1)*rowMass e hdr rows.count pay.count := by
  let N := rows.count
  let L := pay.count
  let W := rowMass e hdr N L
  let u := stripe rows fun a => stripe pay fun d => numeral (x a d).val
  have cells : N*(L+1)+1 ≤ W := by
    calc N*(L+1)+1 ≤ (N+1)*(L+1) := by nlinarith
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have front : (N+1)*(size hdr+1)^e ≤ W := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hu := InterchangeROMStageVolume.stream_size rows (fun _ => pay) L (fun _ => le_rfl) x
  change u.count+1 ≤ (N*(L+1)+1)*(2*p+2) at hu
  have hv := hu.trans (Nat.mul_le_mul_right (2*p+2) cells)
  change u.count+u.count+1+(N+1)*(size hdr+1)^e ≤ (2*(2*p+2)+1)*W
  calc _ ≤ W*(2*p+2)+W*(2*p+2)+W := by omega
       _ = _ := by ring

/-- Every local move uses the same computable multiple of a single mass.
The recursive child list, its exact price, its data invariant, and its
per-child recursive time and peak accounting are preserved. -/
theorem selected_state_uniform_q684_oai : ∃ M C K e : ℕ, 1 ≤ e ∧ ∀ {j threshold f l : ℕ}
    {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    (h : Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
    {D : Type} (pay : Series D) (v : x.Wide P G S f D)
    (k : Fin 6) (z : (roleRealization h).Boundary (Frame.Realization.routePos k+1)) (d : x.WideIndex),
    let r := roleRealization h
    let n := Frame.Realization.routePos k
    let op := r.moveAt k z
    let μ := r.operand op
    let hdr := InterchangeROMAddress.header f P G S
    let rows := x.stageRows P G S f
    let src := stripe rows (stateRecord h pay v n (r.srcAt k z) d)
    let dst := stripe rows (stateRecord h pay v (n+1) z d)
    let F := rowFactor M C K e x * rowMass e hdr rows.count pay.count
    ∃ qs, qs.length = wordPrice h op ∧
      (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f rows.count l P G S (x.recordGood pay) q) ∧
      InterchangeROMSequence.Step (Request.job x.b) (x.moveCmd μ) (send hdr) src dst qs F F F := by
  obtain ⟨M,C,K,e,he,run⟩ := selected_state_word_run
  refine ⟨M,C,K,e,he,?_⟩
  intro j threshold f l x nz hp h P G S p g s D pay v k z d
  let r := roleRealization h
  let n := Frame.Realization.routePos k
  let μ := r.operand (r.moveAt k z)
  let hdr := InterchangeROMAddress.header f P G S
  let rows := x.stageRows P G S f
  let src := stripe rows (stateRecord h pay v n (r.srcAt k z) d)
  obtain ⟨qs,hlen,valid,step⟩ := run (l:=l) h P G S p g s pay v k z d
  refine ⟨qs,hlen,valid,?_⟩
  have H : moveWeight M C K e x μ * OpcodeProgram.geometry e hdr rows.count src src ≤
      rowFactor M C K e x * rowMass e hdr rows.count pay.count := by
    calc _ ≤ moveWeightMax M C K e x * ((2*(2*(x.modulusIndex+1)+2)+1)*
            rowMass e hdr rows.count pay.count) :=
            Nat.mul_le_mul (moveWeight_le M C K e x μ) (geom rows pay
              (fun a k => stageStates h v n (r.srcAt _ z) (a,k) d) e hdr)
         _ = _ := (Nat.mul_assoc ..).symm
  exact step.mono H H H

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform_q684_oai := @OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform_q684_oai
