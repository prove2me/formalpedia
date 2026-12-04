-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.compileWith_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:22.235505+00:00
-- url     : https://prove2.me/submissions/57e9135b-8311-40d8-8ba2-f09646bfbbf7

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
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
import Mathlib.LinearAlgebra.Matrix.Defs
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
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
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
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_75.hex_44.Def_OAIQ684N020
import Definitions.hex_a4.hex_c7.Def_OAIQ684N021
import Theorems.hex_bd.hex_32.Thm_OAI_Computability_NearSquareRoot_EffectiveScale_compile_q684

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
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterWitness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Register bounds for concrete command witnesses

The P192 `Task` and the bounded-space variant both assert the existence of a
command. `Checked` records, for the same command, a bound on the registers it
uses; Lean checks the bound at every introduced command, including all the
branches of each inspection.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code CommonRegisters

theorem combine {R : ℕ} {P : Cmd → Prop} {Q : Prop} (h : Checked R P)
    (f : ∀ c, Within R c → P c → Q) : Q := by
  obtain ⟨c,hR,hc⟩ := h
  exact f c hR hc

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterConstructors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-register constructors for P192 commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code

namespace Easy
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z] {R : ℕ}
variable {f : X → Y} {g : Y → Z}

theorem identity : Easy R (id (α := X)) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem fst (hR : 4 ≤ R) : Easy R (Prod.fst : X × Y → X) :=
  (
      combine
        (combine
          (combine
            (Exists.intro
              (splitRoot 0 (fun (x : Bool) => Prog.pass)
                (Prog.join (move 0 1 2) (Prog.join (move 0 3 2) (Prog.join (move 1 0 2) (Prog.join (move 3 0 2) (pack 0))))))
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Prog.join (move 0 1 2) (Prog.join (move 0 3 2) (Prog.join (move 1 0 2) (Prog.join (move 3 0 2) (pack 0))))))),
                Exists.intro 90 fun (x : X × Y) (env : Env) (r : Deck) =>
                  have h₁ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((fun (x : X × Y) => send x.1) x) env
                      (pile 0 ((fun (x : X × Y) => send x.2) x) r);
                  have h₂ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 3)) ((fun (x : X × Y) => send x.2) x) env
                      (pile 1 ((fun (x : X × Y) => send x.1) x) r);
                  have h₃ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : X × Y) => send x.1) x) env
                      (pile 3 ((fun (x : X × Y) => send x.2) x) r);
                  have h₄ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 3 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : X × Y) => send x.2) x) env
                      (pile 0 ((fun (x : X × Y) => send x.1) x) r);
                  Fits.mono
                    (fits_pair
                      (Fits.join
                        (Eq.mp
                          (congrArg
                            (fun (_a : Deck) =>
                              Fits env (move 0 1 2)
                                (pile 0 ((fun (x : X × Y) => send x.1) x) (pile 0 ((fun (x : X × Y) => send x.2) x) r)) _a
                                (42 * ((fun (x : X × Y) => send x.1) x).count))
                            (pile_comm 1 ((fun (x : X × Y) => send x.1) x) r 0 ((fun (x : X × Y) => send x.2) x)
                              ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                          h₁)
                        (Fits.join
                          (Eq.mp
                            (congrArg
                              (fun (_a : Deck) =>
                                Fits env (move 0 3 2)
                                  (pile 0 ((fun (x : X × Y) => send x.2) x) (pile 1 ((fun (x : X × Y) => send x.1) x) r)) _a
                                  (42 * ((fun (x : X × Y) => send x.2) x).count))
                              (pile_comm 3 ((fun (x : X × Y) => send x.2) x) r 1 ((fun (x : X × Y) => send x.1) x)
                                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 3 ≠ 1))))
                            h₂)
                          (Fits.join
                            (Eq.mp
                              (congrArg
                                (fun (_a : Deck) =>
                                  Fits env (move 1 0 2)
                                    (pile 1 ((fun (x : X × Y) => send x.1) x) (pile 3 ((fun (x : X × Y) => send x.2) x) r)) _a
                                    (42 * ((fun (x : X × Y) => send x.1) x).count))
                                (pile_comm 0 ((fun (x : X × Y) => send x.1) x) r 3 ((fun (x : X × Y) => send x.2) x)
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 3))))
                              h₃)
                            (Fits.join h₄
                              (fits_pack ((fun (x : X × Y) => send x.2) x) ((fun (x : X × Y) => send x.1) x) r 0 env))))))
                    (id
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * ((fun (x : X × Y) => send x.1) x).count + (42 * ((fun (x : X × Y) => send x.2) x).count + (42 * ((fun (x : X × Y) => send x.1) x).count + (42 * ((fun (x : X × Y) => send x.2) x).count + 1 + 2) + 2) + 2) + 2 + 4 ≤ 90 * (((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + 1))))⟩)
            fun (w : Cmd) (within : CommonRegisters.Within R w)
              (hw :
                ∃ (C : ℕ),
                  ∀ (x : X × Y) (env : Env),
                    Fits.value env w 0
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                      (C *
                        ((fun (x : X × Y) =>
                              ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                            x +
                          1))) =>
            Exists.elim hw
              fun (w_1 : ℕ)
                (hw :
                  ∀ (x : X × Y) (env : Env),
                    Fits.value env w 0
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                      (w_1 *
                        ((fun (x : X × Y) =>
                              ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                            x +
                          1))) =>
              combine
                (Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))
                  ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))),
                    Exists.intro 22 fun (x : X × Y) (env : Env) (r : Deck) =>
                      Fits.mono
                        (fits_pair
                          (fits_discard 0 ((fun (x : X × Y) => send x.2) x) env (pile 0 ((fun (x : X × Y) => send x.1) x) r)))
                        (id
                          ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * ((fun (x : X × Y) => send x.2) x).count + 4 ≤ 22 * (((fun (x : X × Y) => send x.2) x).count + 1))))⟩)
                fun (w_2 : Cmd) (within : CommonRegisters.Within R w_2)
                  (hw_1 :
                    ∃ (C : ℕ),
                      ∀ (x : X × Y) (env : Env),
                        Fits.value env w_2 0
                          ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                          ((fun (x : X × Y) => send x.1) x)
                          (C * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))) =>
                Exists.elim hw_1
                  fun (w_3 : ℕ)
                    (hw_2 :
                      ∀ (x : X × Y) (env : Env),
                        Fits.value env w_2 0
                          ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                          ((fun (x : X × Y) => send x.1) x)
                          (w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))) =>
                  Exists.intro (Prog.join w w_2)
                    ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join w w_2)),
                      Exists.intro (w_1 + w_3 + 2) fun (x : X × Y) (env : Env) (y : Deck) =>
                        Fits.mono (Fits.join (hw x env y) (hw_2 x env y))
                          (Eq.mpr
                            (id
                              (congrArg
                                (fun (_a : ℕ) =>
                                  w_1 *
                                          ((fun (x : X × Y) =>
                                                ((fun (x : X × Y) => send x.1) x).count +
                                                  ((fun (x : X × Y) => send x.2) x).count)
                                              x +
                                            1) +
                                        w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) +
                                      2 ≤
                                    _a)
                                (Nat.add_mul (w_1 + w_3) 2
                                  ((fun (x : X × Y) =>
                                          ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                        x +
                                      (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                    1))))
                            (Eq.mpr
                              (id
                                (congrArg
                                  (fun (_a : ℕ) =>
                                    w_1 *
                                            ((fun (x : X × Y) =>
                                                  ((fun (x : X × Y) => send x.1) x).count +
                                                    ((fun (x : X × Y) => send x.2) x).count)
                                                x +
                                              1) +
                                          w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) +
                                        2 ≤
                                      _a +
                                        2 *
                                          ((fun (x : X × Y) =>
                                                  ((fun (x : X × Y) => send x.1) x).count +
                                                    ((fun (x : X × Y) => send x.2) x).count)
                                                x +
                                              (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                            1))
                                  (Nat.add_mul w_1 w_3
                                    ((fun (x : X × Y) =>
                                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                          x +
                                        (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                      1))))
                              (have hx :=
                                Nat.mul_le_mul_left w_1
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1 ≤ (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1));
                              have hy :=
                                Nat.mul_le_mul_left w_3
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1 ≤ (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1));
                              (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1) ≤ w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) → w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) ≤ w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) → w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1) + w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + 2 ≤ w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + 2 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))
                                hx hy)))⟩)
          fun (w : Cmd) (within : CommonRegisters.Within R w)
            (hw :
              ∃ (C : ℕ),
                ∀ (x : X × Y) (env : Env),
                  Fits.value env w 0
                    ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                    ((fun (x : X × Y) => send x.1) x)
                    (C *
                      ((fun (x : X × Y) =>
                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                              ((fun (x : X × Y) => send x.2) x).count)
                          x +
                        1))) =>
          Exists.elim hw
            fun (w_1 : ℕ)
              (hw :
                ∀ (x : X × Y) (env : Env),
                  Fits.value env w 0
                    ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                    ((fun (x : X × Y) => send x.1) x)
                    (w_1 *
                      ((fun (x : X × Y) =>
                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                              ((fun (x : X × Y) => send x.2) x).count)
                          x +
                        1))) =>
            Exists.intro w
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
                Exists.intro (w_1 * 2) fun (i : X × Y) (env : Env) (r : Deck) =>
                  Fits.mono (hw i env r)
                    (Eq.mpr
                      (id
                        (congrArg
                          (LE.le
                            (w_1 *
                              ((fun (x : X × Y) =>
                                    ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                                      ((fun (x : X × Y) => send x.2) x).count)
                                  i +
                                1)))
                          (Nat.mul_assoc w_1 2
                            ((fun (x : X × Y) =>
                                  ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                i +
                              1))))
                      (Nat.mul_le_mul_left w_1
                        ((fun (x : X × Y) =>
                            (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + ((fun (x : X × Y) => send x.2) x).count + 1 ≤ 2 * (((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + 1)))
                          i)))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.1) x)
                  (C * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.1) x)
                  (w_1 * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Y) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Y) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count + (send x.2).count ≤ size x → (fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1 ≤ size x + 1)
                              ((fun (x : X × Y) =>
                                  id
                                    (of_eq_true
                                      (Eq.trans (propext (le_add_iff_nonneg_right (size x.1 + size x.2))) (eq_true zero_le))))
                                x)))
                        i)))⟩)

theorem snd (hR : 1 ≤ R) : Easy R (Prod.snd : X × Y → Y) :=
  (
      combine
        (Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))
          ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))),
            Exists.intro 22 fun (x : X × Y) (env : Env) (r : Deck) =>
              Fits.mono
                (fits_pair
                  (fits_discard 0 ((fun (x : X × Y) => send x.1) x) env (pile 0 ((fun (x : X × Y) => send x.2) x) r)))
                (id
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * ((fun (x : X × Y) => send x.1) x).count + 4 ≤ 22 * (((fun (x : X × Y) => send x.1) x).count + 1))))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.2) x)
                  (C * ((fun (x : X × Y) => (send x.1).count) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.2) x)
                  (w_1 * ((fun (x : X × Y) => (send x.1).count) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Y) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : X × Y) => (send x.1).count) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Y) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : X × Y) => (send x.1).count) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count ≤ size x → (fun (x : X × Y) => (send x.1).count) x + 1 ≤ size x + 1)
                              ((fun (x : X × Y) => id (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : size x.1 ≤ size x.1 + size x.2 + 1)))) x)))
                        i)))⟩)

theorem cons : Easy R (fun i : X × List X => i.1 :: i.2) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X × List X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem const (hR : 1 ≤ R) (y : Y) : Easy R (fun _ : X => y) :=
  (
      Exists.intro (Prog.join (Code.discard 0) (Task.prepare 0 (send y)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.discard 0) (Task.prepare 0 (send y)))),
          Exists.intro (20 + 5 * (send y).count) fun (i : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.join (fits_discard 0 (send i) env r) (Task.fits_prepare 0 (send y) env r))
              (Eq.mpr
                (id
                  (congrArg (LE.le (17 * (send i).count + 5 * (send y).count + 2))
                    (Eq.trans (Nat.mul_add (20 + 5 * (send y).count) (send i).count 1)
                      (congr (congrArg HAdd.hAdd (Nat.add_mul 20 (5 * (send y).count) (send i).count))
                        (Nat.mul_one (20 + 5 * (send y).count))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * (send i).count + 5 * (send y).count + 2 ≤ 20 * (send i).count + 5 * (send y).count * (send i).count + (20 + 5 * (send y).count))))⟩)

theorem clone (hR : 3 ≤ R) : Easy R (fun x : X => (x,x)) :=
  (
      Exists.intro (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))),
          Exists.intro 100 fun (x : X) (env : Env) (r : Deck) =>
            have ha := fits_clone ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1)) (send x) env r;
            have hb := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (send x) env (pile 0 (send x) r);
            Fits.mono
              (Fits.join
                (Eq.mp
                  (congrArg (fun (_a : Deck) => Fits env (Code.clone 0 1 2) (pile 0 (send x) r) _a (45 * (send x).count))
                    (pile_comm 0 (send x) r 1 (send x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                  ha)
                (Fits.join hb (fits_pack (send x) (send x) r 0 env)))
              (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 45 * (send x).count + (42 * (send x).count + 1 + 2) + 2 ≤ 100 * ((send x).count + 1))))⟩)

end Easy

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable families of register-bounded linear tree commands

The command file depends effectively on its parameter. The running-time
constant may depend on that same parameter, and the occupied register
indices have a common bound across the entire family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P Q X Y Z : Type} [Primcodable P] [Primcodable Q] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.comp {c d : Cmd} {f : X → Y} {g : Y → Z} (hs : Runs c f) (ht : Runs d g) :
    Runs (c.join d) (fun x => g (f x)) := by
  have fe : Code.Easy f := ⟨c,hs⟩
  obtain ⟨k,hk⟩ := fe.length
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨u+v*(k+1)+2,fun x env r => ((hu x env r).join (hv (f x) env r)).mono ?_⟩
  have he : size (f x)+1 ≤ (k+1)*(size x+1) := by
    have h := hk x
    simp only [Nat.succ_mul, Nat.mul_succ] at *
    omega
  have hv' := Nat.mul_le_mul_left v he
  simpa only [Nat.add_mul, Nat.mul_assoc] using
    (show u*(size x+1) + v*(size (f x)+1)+2 ≤
      (u+v*(k+1)+2)*(size x+1) by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
        omega)

namespace Family

theorem fixed {f : X → Y} (h : RegisterWitness.Easy R f) :
    Family R (fun _ : P => f) := by
  obtain ⟨c,hR,hc⟩ := h
  exact ⟨fun _ => c,effective_const ltr c,fun _ => ⟨hR,hc⟩⟩

theorem identity : Family R (fun _ : P => id (α := X)) := fixed RegisterWitness.Easy.identity

theorem const (hR : 1 ≤ R) (y : Y) : Family R (fun _ : P => fun _ : X => y) :=
  fixed (RegisterWitness.Easy.const hR y)

theorem reindex {f : P → X → Y} (h : Family R f) (g : Q → P) (hg : Computable g) :
    Family R (fun q => f (g q)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨fun q => c (g q),he.comp hg,fun q => hc (g q)⟩

theorem congr {f g : P → X → Y} (hf : Family R f) (e : ∀ p x, f p x = g p x) : Family R g :=
  (funext fun p => funext (e p)) ▸ hf

theorem ite {f g : P → X → Y} (test : P → Bool) (ht : Computable test)
    (hf : Family R f) (hg : Family R g) : Family R (fun p => if test p then f p else g p) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => if test p then c p else d p, ?_, ?_⟩
  · change Computable fun p => file ltr (if test p then c p else d p)
    apply (Computable.cond ht ce de).of_eq
    intro p
    cases test p <;> rfl
  · intro p
    cases e : test p <;> simp [e,cs p,ds p]

theorem comp {f : P → X → Y} {g : P → Y → Z} (hf : Family R f) (hg : Family R g) :
    Family R (fun p x => g p (f p x)) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => .join (c p) (d p),ce.join de,fun p => ⟨⟨(cs p).1,(ds p).1⟩,?_⟩⟩
  exact Runs.comp (cs p).2 (ds p).2

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product constructors for effective linear commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.left {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (leftCmd c) (fun x : X × Z => (f x.1,x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+7, fun x env r => ?_⟩
  apply (fits_pair ((hc x.1 env (pile 0 (send x.2) r)).join (fits_pack _ _ _ _ _))).mono
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.1+1 ≤ size x.1+size x.2+1+1 by omega)
  omega

theorem Runs.right {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (rightCmd c) (fun x : Z × X => (x.1,f x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨91+C,fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (send x.1) env (pile 0 (send x.2) r)
  have h₂ := hc x.2 env (pile 1 (send x.1) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (send x.1) env (pile 0 (send (f x.2)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  refine (fits_pair (h₁.join (h₂.join (h₃.join (fits_pack _ _ _ _ _))))).mono ?_
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.2+1 ≤ size x.1+size x.2+1+1 by omega)
  have hsize : (send x.1).count = size x.1 := rfl
  rw [hsize]
  omega

namespace Family

theorem left {f : P → X → Y} (hR : 1 ≤ R) (h : Family R f) :
    Family R (fun p (x : X × Z) => (f p x.1,x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_left he,fun p => ⟨within_left hR (hc p).1, (hc p).2.left⟩⟩

theorem right {f : P → X → Y} (hR : 3 ≤ R) (h : Family R f) :
    Family R (fun p (x : Z × X) => (x.1,f p x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_right he,fun p => ⟨within_right hR (hc p).1, (hc p).2.right⟩⟩

theorem pair {f : P → X → Y} {g : P → X → Z} (hR : 3 ≤ R) (h : Family R f) (h' : Family R g) :
    Family R (fun p x => (f p x,g p x)) :=
  ((fixed (RegisterWitness.Easy.clone hR)).comp (left (by omega) h)).comp (right hR h')

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time folds of an effectively indexed sequence of commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem effective_unroll {s : P × ℕ → Cmd} (hs : Effective ltr s) (n : P → ℕ)
    (hn : Computable n) : Effective ltr (fun p => unroll s p (n p)) := by
  have step : Computable₂ (fun (p : P) (t : ℕ × File) => joinFile (file ltr (s (p,t.1))) t.2) :=
    (primrec_joinFile.to_comp.comp (hs.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hn (Computable.const (file ltr (.pass : Cmd))) step).of_eq
  intro p
  change Nat.rec (file ltr (.pass : Cmd)) (fun k acc => joinFile (file ltr (s (p,k))) acc)
    (n p) = file ltr (unroll s p (n p))
  generalize n p = k
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (joinFile (file ltr (s (p,k)))) ih).trans (joinFile_file ..)

theorem Family.unroll {step : P × ℕ → X → X} (hs : Family R step) (n : P → ℕ)
    (hn : Computable n) :
    Family R (fun p x => (List.range (n p)).foldr (fun k a => step (p,k) a) x) := by
  obtain ⟨s,se,sc⟩ := hs
  refine ⟨_,effective_unroll se n hn,fun p => ?_⟩
  dsimp only
  generalize n p = k
  induction k with
  | zero => exact ⟨trivial,1,fun x env r => (Fits.pass _).mono (by simp)⟩
  | succ i ih =>
    refine ⟨⟨(sc (p,i)).1,ih.1⟩,?_⟩
    rw [NearSquareRoot.KernelEffectiveFamily.unroll]
    simpa only [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil] using
      Runs.comp (sc (p,i)).2 ih.2

omit [Codec Z] in
private theorem range_map {n : ℕ} (g : ℕ → Z) :
    (List.range n).map g = List.ofFn (fun j : Fin n => g j.val) := by
  apply List.ext_getElem <;> simp

theorem Family.foldList (hR : 4 ≤ R) (n : P → ℕ) (hn : Computable n)
    {v : P × ℕ → X → Z} (hv : Family R v) (op : Z × Y → Y)
    (hop : RegisterWitness.Easy R op) (y : Y) :
    Family R (fun p x => (List.ofFn (fun j : Fin (n p) => v (p,j.val) x)).foldr
      (fun a b => op (a,b)) y) := by
  have fst : Family R (fun _ : P × ℕ => Prod.fst : P × ℕ → X × Y → X) :=
    Family.fixed (RegisterWitness.Easy.fst hR)
  have act := (Family.left (by omega : 1 ≤ R) hv (Z := Y)).comp (Family.fixed hop)
  have step := Family.pair (by omega : 3 ≤ R) fst act
  have all := step.unroll n hn
  have init := Family.pair (by omega : 3 ≤ R) (Family.identity (X := X) (P := P))
    (Family.const (by omega : 1 ≤ R) y)
  apply ((init.comp all).comp (Family.fixed (RegisterWitness.Easy.snd (by omega)))).congr
  intro p x
  rw [← range_map (fun j => v (p,j) x),List.foldr_map]
  let s := fun j (z : X × Y) => (z.1,op (v (p,j) z.1,z.2))
  have h (l : List ℕ) (w : Y) : l.foldr s (x,w) = (x,l.foldr (fun j a => op (v (p,j) x,a)) w) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [s,List.foldr_cons,ih]
  exact congrArg Prod.snd (h _ y)

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyIterate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time iteration of a fixed linear command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {X : Type} [Codec X] {R : ℕ}

theorem effective_copies (c : Cmd) : Effective ltr (copies c) := by
  have h := Computable.nat_rec (σ := File) Computable.id (Computable.const (file ltr (.pass : Cmd)))
    (primrec_joinFile.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const (file ltr c))).to₂
  apply h.of_eq
  intro n
  change Nat.rec (file ltr (.pass : Cmd)) (fun _ acc => joinFile acc (file ltr c)) n = file ltr (copies c n)
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun s => joinFile s (file ltr c)) ih).trans (joinFile_file ..)

theorem Family.iterate_fixed {f : X → X} (h : RegisterWitness.Easy R f) :
    Family R (fun n : ℕ => f^[n]) := by
  obtain ⟨c,hR,hc⟩ := h
  refine ⟨copies c,effective_copies c,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨trivial,1,fun x env r => (Fits.pass _).mono ?_⟩
    simp
  | succ n ih =>
    exact ⟨⟨ih.1,hR⟩, by dsimp only; rw [show f^[n+1] = (fun x => f (f^[n] x)) from funext (Function.iterate_succ_apply' f n)]; exact
      (Runs.comp ih.2 (show Runs c f from hc))⟩

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem discard_within {R i : ℕ} (hi : i < R) : Within R (discard i) :=
  forward_within hi (by simp)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyMapping
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective mapping over a runtime list

One call to a compiled action processes each element. The element is parked on
register one while its tail is processed and returns to register zero before
the action runs. The total shuttle distance is linear in the input size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily
open IntegerMultiplication Code CommonRegisters GeneratorSyntax RegisterWitness

private theorem map_runs {X Y : Type} [Codec X] [Codec Y] {c : Cmd} {f : X → Y}
    (h : Runs c f) : Runs (.tie (mapBody c)) (List.map f) := by
  obtain ⟨C,hc⟩ := h
  let K := C+100
  have body (l : List X) (env : Env) (r : Deck) :
      Fits (mapBody c :: env) (mapBody c) (pile 0 (send l) r) (pile 0 (send (l.map f)) r) (K*size l) := by
    let G := mapBody c :: env
    induction l generalizing r with
    | nil =>
      apply (fits_bit (b := false) (c := fun _ => give 0 false) (fits_give false r 0 G)).mono
      simp [K]
    | cons x xs ih =>
      let xt := send x
      let tl := send xs
      let ans := send (xs.map f)
      have save := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) xt G (pile 0 tl r)
      rw [pile_comm 1 _ r 0 tl (by decide)] at save
      have sub := Fits.again0 (ih (pile 1 xt r))
      have back := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) xt G (pile 0 ans r)
      rw [pile_comm 1 _ r 0 ans (by decide)] at back
      have act := hc x G (pile 0 ans r)
      have pair := fits_pack (send (f x)) ans r 0 G
      apply (fits_pair (save.join (sub.join (back.join (act.join pair))))).mono
      change 42*size x + (_ + (42*size x + (C*(size x+1)+1+2)+2)+2)+2+4 ≤ _
      simp only [K,size_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
  refine ⟨K+1,fun l env r => ((body l env r).tie).mono ?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- Mapping a uniformly generated family preserves its register cutoff, the
linear contract, and computability of its entire P192 source file. -/
theorem Family.mapping {P X Y : Type} [Primcodable P] [Codec X] [Codec Y] {R : ℕ}
    {f : P → X → Y} (hR : 4 ≤ R) (h : Family R f) :
    Family R (fun p => List.map (f p)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨fun p => .tie (mapBody (c p)),(mapBody_effective c he).tie,
    fun p => ⟨mapBody_within (by omega) (hc p).1,map_runs (hc p).2⟩⟩

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling stream operations in the scope of a recursive Walsh call

The local scan constant can depend on the fixed instruction template. Each
execution of the recursive command is charged its supplied time exactly once.
The child arena has coefficient one even when several children are executed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {U X Y : Type*} {m : Meter U} {n n' : ℕ} {u : X → U} {q r v : X → Tree}

namespace Runs

theorem closed {c : Cmd} (h : ClosedRuns c (m.scan ∘ u) (m.arena ∘ u) q r) : Runs c m 0 u q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env t s _ p b hp => ?_⟩
  exact (h x env p b hp).mono (by simp) (by dsimp only [Function.comp_apply]; omega)
    (by dsimp only [Function.comp_apply]; omega)

end Runs

namespace Runs

theorem seq {c d : Cmd} (h : Runs c m n u q r) (g : Runs d m n' u r v) :
    Runs (c.join d) m (n+n') u q v := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D+2,fun x env t s ok p b hp => ?_⟩
  have h₁ := h x env t s ok p b hp
  have h₂ := g x env t s ok p b hp
  let peak := (C+D+2)*(m.arena (u x)+1)+s
  have ec : C*(m.arena (u x)+1)+s+1 ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  have ed : D*(m.arena (u x)+1)+s ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  exact ((h₁.mono le_rfl (Nat.add_le_add_left (by omega : _ ≤ peak) b) le_rfl).join
    (h₂.mono le_rfl (Nat.add_le_add_left ed b) ed) ec).mono
    (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

/-- The left input field is at the stack head. A sibling bank remains parked
beneath it throughout a child invocation, costing only its resident volume. -/
theorem left {c : Cmd} (h : Runs c m n u q r) (spect : X → Tree) (D : ℕ)
    (hs : ∀ x, (spect x).count ≤ D*(m.arena (u x)+1)) :
    Runs (splitRoot 0 (fun _ => .pass) (c.join (pack 0))) m n u
      (fun x => .fork (q x) (spect x)) (fun x => .fork (r x) (spect x)) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C+D+8, fun x env t s ok p b hp => ?_⟩
  let cap := b + ((C+D+8)*(m.arena (u x)+1)+s)
  let dep := (C+D+8)*(m.arena (u x)+1)+s
  have sub := h x env t s ok (pile 0 (spect x) p) _ (hp.pile 0 _)
  have room : b+(spect x).count+(C*(m.arena (u x)+1)+s)+1 ≤ cap := by
    dsimp [cap]; simp only [Nat.add_mul]; have := hs x; omega
  have ret : C*(m.arena (u x)+1)+s+1 ≤ dep := by dsimp [dep]; simp only [Nat.add_mul]; omega
  have first := sub.mono le_rfl (by omega : _ ≤ cap) le_rfl
  obtain ⟨_,_,run⟩ := sub
  have fin := (show DeckCap _ (pile 0 (r x) (pile 0 (spect x) p)) from run.finish).coverFork.mono room
  have ini := (show DeckCap _ (pile 0 (q x) (pile 0 (spect x) p)) from run.start).coverFork.mono room
  have full := BoundedFits.pair (c := fun _ => .pass)
    (first.join (BoundedFits.pack _ _ _ _ env (depth := dep) fin) ret) ini (by omega)
  exact full.mono (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

end Runs

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A space-aware compiler for the normalized stream grammar

The row type may carry width invariants. On the tape a bank is a shared header
followed by a list of complete serialized rows in order. Parallel composition
splits at a fixed row boundary, parks the sibling while executing each branch,
and joins both results. All of these operations are implemented P192 commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space KernelPass

variable {U H R : Type} {A i j o : ℕ}

variable [Codec H] [Codec R] {l : Layout U H R} {m : Meter U}

theorem FitsLayout.packet (h : FitsLayout m l) {n : ℕ} (u : U) (x : Rows l u n) :
    size (packet l u x) ≤ (n+3)*(m.arena u+1) := by
  have hr := PhysicalWalshBank.size_rows_le (fun i => l.store u (x i)) (m.arena u) fun i => h.row u _
  have hh := h.header u
  simp only [PhysicalWalsh.packet, size_prod, Nat.add_mul]
  omega

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-state selection on an absolute register bank

A parser may branch on an arbitrarily large finite state or fixed tree-depth
bound. Its only data operation uses the designated input register. A clock
majorant for its continuations can depend on the finite table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code CommonRegisters RegisterWitness Filter

theorem checked_eventually {P : Cmd → Prop} (h : ∃ c, P c) : ∀ᶠ R in atTop, Checked R P := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [within_eventually c] with R hR
  exact ⟨c,hR,hc⟩

theorem easy_eventually {X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Code.Easy f) : ∀ᶠ R in atTop, RegisterWitness.Easy R f :=
  checked_eventually h

end RegisterSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyTally
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting a parameter-dependent unary literal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily.Family

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

theorem tally {P X : Type} [Primcodable P] [Codec X] {R : ℕ} (hR : 1 ≤ R)
    (n : P → ℕ) (hn : Computable n) :
    Family R (fun p => fun _ : X => Code.tally (n p)) := by
  let ruler (p : P) := send (Code.tally (n p))
  refine ⟨fun p => (discard 0).join (Task.prepare 0 (ruler p)),
    (effective_const ltr _).join (PhysicalWalshCompile.effective_tally_prepare.comp hn),?_⟩
  intro p
  refine ⟨⟨LoomRegisters.discard_within hR, (RegisterWitness.prepare_within _).mpr hR⟩,
    20+5*(ruler p).count,fun x env r => ?_⟩
  change Fits env _ (pile 0 (send x) r) (pile 0 (ruler p) r) (_*((send x).count+1))
  apply ((fits_discard _ _ _ _).join (Task.fits_prepare 0 (ruler p) env r)).mono
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end KernelEffectiveFamily.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixError
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding a common-denominator complex accumulator

A fixed dyadic row can first be accumulated exactly on Gaussian integers. Dropping the
common denominator bits truncates each signed component toward zero, so only one rounding
error per output record occurs, independently of the number of summands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication

/-- Re-encoding the two truncated signed components produces precisely the marked output
record read by the next tape pass. -/
theorem spell_rounded (d w : ℕ) (x : Grid.Coef)
    (h : Grid.focus w (Grid.divA d (Grid.content x))) :
    Grid.spell (Grid.fit (Code.tally (w+1), Grid.rest (Code.tally d, x))) =
      Dusk.mark (Grid.wrapMap w (Grid.divA d (Grid.content x))) := by
  rw [Grid.spellG _ (Grid.fit_r _ _), Grid.fit_small, Grid.rest_r]
  rw [Grid.rest_r]
  unfold Grid.focus Grid.tiny at h ⊢
  have hp : (2 : ℤ)^w ≤ 2^(w+1) := pow_le_pow_right₀ (by decide) (Nat.le_succ _)
  exact ⟨lt_of_lt_of_le h.1 hp, lt_of_lt_of_le h.2 hp⟩

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-coefficient mixing on encoded complex records

Each coefficient row has a fixed common binary denominator. Multiply the decoded signed
magnitudes by fixed integers, add with arbitrary-length signed accumulators, truncate once
by a binary shift, and then re-encode the width requested on the ruler. Cost is linear
in the combined lengths of the records, for the whole fixed coefficient matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication IntegerMultiplication.Code KernelPass

theorem mixMarked_exact {i o w : ℕ} (c : Fin o → Fin i → Coefficient) (v : Fin i → Dusk.Grain w)
    (headroom : ∀ b, Grid.focus w (Grid.divA (denom (c b)) (accum (c b) (Grid.aspect ∘ v)))) :
    mixMarked c (tally (w+1), List.ofFn (fun j => Dusk.mark (v j))) =
      List.ofFn (fun b => Dusk.mark (rounded (c b) v)) := by
  apply congrArg List.ofFn
  funext b
  dsimp only [mixMarked, rounded]
  rw [spell_rounded, content_accumulateRow]
  rw [content_accumulateRow]
  exact headroom b

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixParameters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source parameters for a compiled row of dyadic coefficients

The row ruler and the magnitudes of its integer weights are primitive
recursive functions of the literal opcode and the row and column numbers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelComputableDyadic

set_option maxHeartbeats 900000

theorem primrec_raw : Primrec raw := by
  have op : Primrec (fun t : Entry => t.1.1) := Primrec.fst.comp Primrec.fst
  exact (Primrec.list_getD KernelComputableDyadic.zero).comp ((Primrec.snd.comp Primrec.snd).comp op)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
      (primrec_arg.comp op (.const 0))) Primrec.snd)

theorem primrec_prefixDenom : Primrec₂ prefixDenom := by
  have hs : Primrec₂ (fun r : Row => fun v : ℕ × ℕ => max (raw (r,v.1)).2 v.2) :=
    Primrec.nat_max.comp (Primrec.snd.comp (primrec_raw.comp
      (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (Primrec.const 0) hs).of_eq ?_
  intro r n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (max (raw (r,n)).2) ih

theorem primrec_rowDenom : Primrec rowDenom :=
  primrec_prefixDenom.comp Primrec.id (primrec_arg.comp Primrec.fst (.const 0))

private theorem prefixDenom_eq (r : Row) (n : ℕ) :
    prefixDenom r n = (Finset.range n).sup fun j => (raw (r,j)).2 := by
  induction n with
  | zero => simp [prefixDenom]
  | succ n ih => rw [prefixDenom, ih, Finset.range_add_one, Finset.sup_insert]

theorem rowDenom_eq_raw (r : Row) :
    rowDenom r = _root_.OAI.Computability.NearSquareRoot.KernelPassMix.denom (rowCoeff r) := by
  rw [rowDenom, prefixDenom_eq, _root_.OAI.Computability.NearSquareRoot.KernelPassMix.denom]
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact Finset.le_sup (f := fun k => (rowCoeff r k).2)
      (Finset.mem_univ (⟨j,Finset.mem_range.mp hj⟩ : Fin (arg r.1 0)))
  · apply Finset.sup_le
    intro j _
    exact Finset.le_sup (f := fun j => (raw (r,j)).2)
      (Finset.mem_range.mpr j.isLt)

theorem rowDenom_eq (op : Op) (b : Fin (arg op 1)) :
    rowDenom (op,b.val) = _root_.OAI.Computability.NearSquareRoot.KernelPassMix.denom (coeff op b) := rowDenom_eq_raw _

theorem primrec_negative : PrimrecPred negative :=
  Primrec.nat_lt.comp ((Primrec.fst.comp Primrec.fst).comp primrec_raw)
    ((Primrec.snd.comp Primrec.fst).comp primrec_raw)

theorem primrec_weightMagnitude : Primrec weightMagnitude := by
  have hp := (Primrec.fst.comp Primrec.fst).comp primrec_raw
  have hn := (Primrec.snd.comp Primrec.fst).comp primrec_raw
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp hp hn)
    (Primrec.nat_sub.comp hn hp)) (Generator.primrecNatPow.comp (.const 2)
    (Primrec.nat_sub.comp (primrec_rowDenom.comp Primrec.fst) (Primrec.snd.comp primrec_raw)))

theorem numerator_eq_weight (t : Entry) :
    numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t)) =
      if negative t then -(weightMagnitude t : ℤ) else (weightMagnitude t : ℤ) := by
  let a := (raw t).1.1
  let b := (raw t).1.2
  let d := rowDenom t.1 - (raw t).2
  split_ifs with h
  · change a < b at h
    change ((a : ℤ)-b) * 2^d = -(((a-b + (b-a)) * 2^d : ℕ) : ℤ)
    push_cast
    rw [show (a : ℤ)-b = -((a-b : ℕ) + (b-a : ℕ) : ℤ) by omega]
    ring
  · change ¬a < b at h
    change ((a : ℤ)-b) * 2^d = (((a-b + (b-a)) * 2^d : ℕ) : ℤ)
    push_cast
    rw [show (a : ℤ)-b = ((a-b : ℕ) + (b-a : ℕ) : ℤ) by omega]

theorem signedScale_weight (t : Entry) (s : Grid.S) :
    signedScale (numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t))) s =
      if negative t then Grid.neg (natScale (weightMagnitude t) s)
      else natScale (weightMagnitude t) s := by
  rw [numerator_eq_weight]
  by_cases h : negative t
  · simp only [h, ↓reduceIte]
    have pos : 0 < weightMagnitude t := by
      have h' := h
      change (raw t).1.1 < (raw t).1.2 at h'
      unfold weightMagnitude
      exact Nat.mul_pos (by omega) (pow_pos (by decide) _)
    cases n : weightMagnitude t with
    | zero => omega
    | succ n => rfl
  · simp only [h, ↓reduceIte]
    rfl

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the physical row arithmetic from a literal instruction

The same fixed suite of sign, addition, shift, and packing commands serves
every instruction. The numerical weights determine how many additions to
emit, and the matrix dimensions determine how many columns and rows to emit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelEffectiveFamily RegisterSelect Filter

private theorem fold_scale (n : ℕ) (w : Bits.Word) :
    (List.ofFn (fun _ : Fin n => w)).foldr (fun a b => Bits.add (a,b)) [] = Bits.scale n w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,List.foldr_cons,ih]; rfl

private theorem magnitudeFamily {R : ℕ} (hR : 4 ≤ R) (hAdd : Fixed R Bits.add) :
    Family R (fun t : Entry => natScale (weightMagnitude t)) := by
  have words := Family.foldList (P := Entry) (X := Bits.Word) hR
    weightMagnitude primrec_weightMagnitude.to_comp (v := fun _ => id)
    Family.identity Bits.add hAdd []
  have scale := words.congr fun t w => fold_scale (weightMagnitude t) w
  exact Family.pair (by omega) (Family.fixed (RegisterWitness.Easy.fst hR))
    ((Family.fixed (RegisterWitness.Easy.snd (by omega))).comp scale)

private theorem signedFamily {R : ℕ} (hR : 4 ≤ R) (hAdd : Fixed R Bits.add)
    (hNeg : Fixed R Grid.neg) :
    Family R (fun t : Entry => signedScale
      (numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t)))) := by
  have mag := magnitudeFamily hR hAdd
  have sgn := Family.ite (fun t => decide (negative t))
    primrec_negative.decide.to_comp (mag.comp (Family.fixed hNeg)) mag
  apply sgn.congr
  intro t s
  rw [signedScale_weight]
  by_cases h : negative t <;> simp [h]

private theorem sumFamily {R : ℕ} (hR : 4 ≤ R) (hAdd : Fixed R Bits.add)
    (hNeg : Fixed R Grid.neg) (hPlus : Fixed R Grid.plusG)
    (hPick : Fixed R (Iter.pick (([],[]) : Dusk.Pair))) (hDisp : Fixed R Grid.disp) :
    Family R (fun r : Row => accumulateRow (rowCoeff r)) := by
  let z (t : Entry) := numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t))
  have hs : Family R (fun t => signedScale (z t)) := signedFamily hR hAdd hNeg
  have sp : Family R (fun t => scaleRecord (z t)) :=
    Family.pair (by omega) ((Family.fixed (RegisterWitness.Easy.fst hR)).comp hs)
      ((Family.fixed (RegisterWitness.Easy.snd (by omega))).comp hs)
  have term := (((Family.pair (by omega : 3 ≤ R) Family.identity
    (Family.tally (by omega) (fun t : Entry => t.2) Computable.snd)).comp
    (Family.fixed hPick)).comp (Family.fixed hDisp)).comp sp
  have sums := Family.foldList hR (fun r : Row => arg r.1 0)
    (primrec_arg.comp Primrec.fst (.const 0)).to_comp term Grid.plusG hPlus ((false,[]),(false,[]))
  apply sums.congr
  intro r x
  unfold accumulateRow sumRecords
  rw [← rowDenom_eq_raw]
  rfl

/-- A complete row opcode emits a finite physical arithmetic command with
uniform register support and an index-dependent linear time constant. -/
theorem markedFamily : ∀ᶠ R in atTop, Family R (fun op : Op => mixMarked (coeff op)) := by
  have add : Code.Easy Bits.add := Bits.easy_add Code.Easy.identity
  filter_upwards [eventually_ge_atTop 4, easy_eventually add, easy_eventually Grid.easy_neg,
    easy_eventually Grid.facile_G, easy_eventually (Iter.facile (([],[]) : Dusk.Pair)),
    easy_eventually Grid.disp_easy, easy_eventually Grid.rest_easy,
    easy_eventually Grid.fit_easy, easy_eventually Grid.spell_easy] with
    R hR hAdd hNeg hPlus hPick hDisp hRest hFit hSpell
  have accum := sumFamily hR hAdd hNeg hPlus hPick hDisp
  have shift := (Family.pair (by omega : 3 ≤ R)
    (Family.tally (X := Tally × List Dusk.Pair) (by omega) rowDenom primrec_rowDenom.to_comp)
    ((Family.fixed (RegisterWitness.Easy.snd (by omega))).comp accum)).comp (Family.fixed hRest)
  have row := ((Family.pair (by omega : 3 ≤ R) (Family.fixed (RegisterWitness.Easy.fst hR)) shift).comp
    (Family.fixed hFit)).comp (Family.fixed hSpell)
  have rows := Family.foldList hR (fun op : Op => arg op 1)
    (primrec_arg.comp Primrec.id (.const 1)).to_comp row
    (fun v : Dusk.Pair × List Dusk.Pair => v.1 :: v.2) RegisterWitness.Easy.cons []
  apply rows.congr
  intro op x
  simp only [List.foldr_cons_nil]
  apply congrArg List.ofFn
  funext b
  simp only [rowDenom_eq]
  rfl

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveTranspose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated fixed commands for gathering and scattering a row bank

The input arity determines how often to prepend a row to the per-address
tuples. The output arity determines how often to split off one row. Both
iterations use a fixed state type, including at arity zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveTranspose

open IntegerMultiplication IntegerMultiplication.Code MixBankLayout

variable {X : Type} [Codec X] (d : X)

open _root_.OAI.Computability.NearSquareRoot.MixBankLayout (tail_easy)

theorem easy_gatherInit : Code.Easy (gatherInit (X := X)) :=
  (Easy.snd.compose Easy.reverse).pair (Easy.fst.compose (Easy.const ([] : List X)).mapping)

theorem easy_gatherStep : Code.Easy (gatherStep d) := by
  have add : Code.Easy (fun p : List X × Bank X => prepend d p.1 p.2) :=
    (easy_zip d []).compose Easy.cons.mapping
  exact (Easy.fst.compose tail_easy).pair
    (((Easy.fst.compose (Iter.leader [])).pair Easy.snd).compose add)

omit [Codec X] in
private theorem gather_iter (rows acc : Bank X) :
    (gatherStep d)^[rows.length] (rows, acc) = ([], rows.foldl (fun a r => prepend d r a) acc) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih (prepend d r acc)

omit [Codec X] in
private theorem align_fold (r : Tally) (s : Bank X) :
    align s.length d (r,s) = s.foldr (prepend d) (r.map fun _ => []) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change prepend d a (align s.length d (r,s)) = prepend d a _
    rw [ih]

omit [Codec X] in
theorem collect_exact (r : Tally) (rows : Bank X) :
    collect d rows.length (r,rows) = align rows.length d (r,rows) := by
  rw [collect,gatherInit]
  have e := gather_iter d rows.reverse (r.map fun _ => [])
  rw [List.length_reverse,List.foldl_reverse] at e
  change ((gatherStep d)^[rows.length] (rows.reverse,_)).2 = _
  rw [e,align_fold]

theorem easy_scatterInit : Code.Easy (scatterInit (X := X)) := Easy.identity.pair (Easy.const [])

theorem easy_scatterStep : Code.Easy (scatterStep d) :=
  (Easy.fst.compose tail_easy.mapping).pair
    (((Easy.fst.compose (Iter.leader d).mapping).pair Easy.snd).compose Easy.cons)

theorem easy_scatterDone : Code.Easy (scatterDone (X := X)) := Easy.snd.compose Easy.reverse

omit [Codec X] in
private theorem scatter_iter (n : ℕ) (columns acc : Bank X) :
    ((scatterStep d)^[n] (columns,acc)).2 = (scatter n d columns).reverse ++ acc := by
  induction n generalizing columns acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change ((scatterStep d)^[n] (columns.map List.tail,_)).2 = _
    rw [ih]
    simp [MixBankLayout.scatter]

omit [Codec X] in
theorem distribute_exact (n : ℕ) (columns : Bank X) : distribute d n columns = scatter n d columns := by
  simp [distribute,scatterInit,scatterDone,scatter_iter]

open KernelEffectiveFamily RegisterSelect Filter

end KernelEffectiveTranspose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective transpose on Walsh record banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code MixBankLayout

theorem easy_gatherInit : Code.Easy gatherInit := KernelEffectiveTranspose.easy_gatherInit

theorem easy_gatherStep : Code.Easy gatherStep := KernelEffectiveTranspose.easy_gatherStep blank

theorem collect_exact (r : Tally) (rows : Bank) :
    collect rows.length (r,rows) = align rows.length blank (r,rows) :=
  KernelEffectiveTranspose.collect_exact blank r rows

theorem easy_scatterInit : Code.Easy scatterInit := KernelEffectiveTranspose.easy_scatterInit

theorem easy_scatterStep : Code.Easy scatterStep := KernelEffectiveTranspose.easy_scatterStep blank

theorem easy_scatterDone : Code.Easy scatterDone := KernelEffectiveTranspose.easy_scatterDone

theorem distribute_exact (n : ℕ) (columns : Bank) : distribute n columns = scatter n blank columns :=
  KernelEffectiveTranspose.distribute_exact blank n columns

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packet interface to the effective fixed-coefficient mixer

The two arithmetic rulers are selected from a fixed control header. The
complete header is available again on return, including any recursion
descriptor or shape rulers parked by the caller.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code KernelPassMix MixBankLayout

variable {H : Type} [Codec H]

open _root_.OAI.Computability.NearSquareRoot.KernelPassMixBanks (finish_eq)
open _root_.OAI.Computability.NearSquareRoot.KernelPassMixBanks (size_replicate)

omit [Codec H] in
theorem answer_bank {α : Type} {i o : ℕ} (key : H → Rulers) (header : H) (l : List α)
    (w : ℕ) (f : RowFunction) (x : α → Fin i → Record) (y : α → Fin o → Record)
    (hk : key header = (tally l.length,tally (w+1)))
    (correct : ∀ a ∈ l, f (tally (w+1),List.ofFn (x a)) = List.ofFn (y a)) :
    answer key i o f (header,bank l x) = (header, bank l y) := by
  apply Prod.ext
  · rfl
  simp only [answer,replicated,hk,tally_length,finish,distribute_exact]
  have hsize : (bank l x).length = i := by simp [bank]
  have align := collect_exact (ruler (List.replicate l.length (tally (w+1)))) (bank l x)
  rw [hsize] at align
  rw [align]
  exact finish_eq ([],[]) ([],[]) f (tally (w+1)) l x y correct

/-- The prepass which makes one copy of the needed arithmetic ruler per address.
Its command is fixed across all matrix dimensions and coefficient tables. -/
theorem prepare (key : H → Rulers) (hk : Code.Easy key) :
    Task (expense key) send (fun z => send (replicated key z)) := by
  let start (z : H × Bank) := (z.1,key z.1,z.2)
  have copy : Code.Easy start := Easy.fst.pair ((Easy.fst.compose hk).pair Easy.snd)
  have gen := ((generate (X := Tally)).on (fun z : H × Bank => key z.1)).left
    (fun z => send z.2)
  have run := gen.right (fun z => send z.1)
  apply (Task.compose copy run).bound 2
  intro z
  simp only [expense]
  change size z + (size z.1 + _) + 1 ≤ 2 * (_ + _ + 1)
  rcases z with ⟨a,b⟩
  simp only [size_prod]
  omega

theorem size_replicated (key : H → Rulers) (z : H × Bank) :
    size (replicated key z) ≤ 3*(expense key z+1) := by
  have p := size_pos (key z.1).2
  have n := Nat.le_mul_of_pos_right (key z.1).1.length p
  rcases z with ⟨a,b⟩
  simp only [replicated,expense,size_prod,size_replicate, Nat.mul_add, Nat.add_mul, Nat.mul_one,
    Nat.one_mul] at *
  omega

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankCompile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linking the fixed ruler prepass to the generated matrix commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters GeneratorSyntax
open KernelEffectiveFamily RegisterSelect Filter

variable {H P : Type} [Codec H] [Primcodable P]

/-- A generated list-processing command receives the physically replicated rulers.
The remaining header fields are parked throughout the entire operation. -/
theorem assemble (key : H → Rulers) (hk : Code.Easy key)
    (i o : P → ℕ) (f : P → RowFunction)
    (hfinish : ∀ᶠ R in atTop, Family R (fun p => finish (i p) (o p) (f p))) :
    ∀ᶠ R in atTop, ∃ c : P → Cmd, Effective ltr c ∧
      ∀ p, Within R (c p) ∧ Sound (c p) key (i p) (o p) (f p) := by
  obtain ⟨prep,C,hprep⟩ := prepare key hk
  filter_upwards [within_eventually prep, hfinish, eventually_ge_atTop 3] with R hR hf h₃
  obtain ⟨c,he,hc⟩ := Family.right (Z := H) h₃ hf
  refine ⟨fun p => prep.join (c p), (effective_const ltr prep).join he,fun p => ⟨⟨hR,(hc p).1⟩,?_⟩⟩
  obtain ⟨D,hd⟩ := (hc p).2
  refine ⟨C+D*4+2,fun z env park => ((hprep z env park).join
    (hd (replicated key z) env park)).mono ?_⟩
  have hs := size_replicated key z
  have hb : size (replicated key z)+1 ≤ 4*(expense key z+1) := by omega
  have hn := Nat.mul_le_mul_left D hb
  rw [← Nat.mul_assoc] at hn
  simp only [Nat.add_mul]
  omega

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective bank-level mixing for variable instruction dimensions

Compilation uses the input and output arities to repeat two fixed bank
commands. The per-address arithmetic command is mapped across the gathered
columns. The same set of registers suffices for every instruction.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters GeneratorSyntax
open KernelEffectiveFamily RegisterSelect Filter

variable {P H : Type} [Primcodable P] [Codec H]

theorem collect_family : ∀ᶠ R in atTop, Family R collect := by
  filter_upwards [easy_eventually easy_gatherInit, easy_eventually easy_gatherStep,
    easy_eventually (Easy.snd : Code.Easy (@Prod.snd Bank Bank))] with R init step done
  exact ((Family.fixed init).comp (Family.iterate_fixed step)).comp (Family.fixed done)

theorem distribute_family : ∀ᶠ R in atTop, Family R distribute := by
  filter_upwards [easy_eventually easy_scatterInit, easy_eventually easy_scatterStep,
    easy_eventually easy_scatterDone] with R init step done
  exact ((Family.fixed init).comp (Family.iterate_fixed step)).comp (Family.fixed done)

theorem finish_family (i o : P → ℕ) (hi : Computable i) (ho : Computable o) (f : P → RowFunction)
    (hf : ∀ᶠ R in atTop, Family R f) : ∀ᶠ R in atTop, Family R (fun p => finish (i p) (o p) (f p)) := by
  let shape (z : List Tally × Bank) := (ruler z.1,z.2)
  have hs : Code.Easy shape := (Easy.ruler Easy.fst).pair Easy.snd
  have fstE : Code.Easy (fun z : List Tally × Bank => z.1) := Easy.fst
  have zipE := easy_zip ([] : Tally) ([] : List Record)
  filter_upwards [eventually_ge_atTop 4,collect_family,distribute_family,hf,
    easy_eventually hs,easy_eventually fstE,easy_eventually zipE] with R hR collect' dist row shape' fst' zip'
  have g := (Family.fixed shape').comp (collect'.reindex i hi)
  exact ((((Family.pair (by omega) (Family.fixed fst') g).comp (Family.fixed zip')).comp
    (Family.mapping hR row)).comp (dist.reindex o ho))

/-- A single effective syntax generator for all arities and coefficient
tables. Its witnesses run on the actual P192 packet and restore its header. -/
theorem compile (key : H → Rulers) (hk : Code.Easy key) (i o : P → ℕ) (hi : Computable i)
    (ho : Computable o) (f : P → RowFunction) (hf : ∀ᶠ R in atTop, Family R f) :
    ∀ᶠ R in atTop, ∃ c : P → Cmd, Effective ltr c ∧
      ∀ p, Within R (c p) ∧ Sound (c p) key (i p) (o p) (f p) :=
  assemble key hk i o f (finish_family i o hi ho f hf)

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the exact command emitted by the prefix compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelPass.ComputableSyntax

variable {X U H R : Type}
  {m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U}
  [Codec H]
  [Codec R]
  {l : Layout U H R}
  {u : X → U}

/-- Empty and malformed serial plans operate on an empty bank. -/
theorem empty_sound {A : ℕ} (f : Ops A l) (G : Guards A l) (u : X → U) (fit : FitsLayout m l) :
    Implements f G m u (Packed.empty A) .pass := by
  intro x _
  refine ⟨3,fun t env c s _ parked base hp => ?_⟩
  have he : f.applyPlan (Packed.empty A).plan (u t) (x t) = x t := by
    funext k
    exact Fin.elim0 k
  dsimp only
  rw [he]
  have bound := fit.packet (u t) (x t)
  change (send (packet l (u t) (x t))).count ≤ 3*(m.arena (u t)+1) at bound
  apply (BoundedFits.pass (env := env) ((hp.pile 0 (send (packet l (u t) (x t)))).mono
    (by omega : base + _ ≤ base + (3*(m.arena (u t)+1)+s)))).mono _ le_rfl le_rfl
  change 1 ≤ 3*(m.scan (u t)+1)+0*c
  omega

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the normalized scale pass to one physical row bank

Leading spectator positions repeat the whole table, and trailing positions
repeat each table entry. The records for different spectator positions are
independent. At each address a finite tag selects a fixed dyadic operation on
one complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleBank
open IntegerMultiplication Code KernelPass
open KernelScaleStream (singleColumns tag )
open KernelScaleSpectator (expand)

variable {a q : ℕ} {I F : Type} (L : Layout a I F)

theorem count_eq (i : I) : (L.rows i).length = L.prefixCount i *
    (2^(width L i) * L.suffixCount i) := by
  simpa [width, KernelSelector.addressColumns] using congrArg List.length (L.address_order i)

end KernelScaleBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded grid primitives on a shared row-bank header

The packet carries the address-count and record-width rulers for mixing and the
three shape rulers for producing the scale table. A fixed rearrangement places
the required header at the head of the work stack and restores the full header
with the result. Every primitive works on arbitrary admissible intermediate rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

private theorem count_bounds (u : U) : L.prefixCount u ≤ (L.rows u).length ∧
    L.suffixCount u ≤ (L.rows u).length := by
  rw [KernelScaleBank.count_eq]
  have h := L.prefix_pos u
  have s := L.suffix_pos u
  have powpos : 0 < 2 ^ KernelScaleBank.width L u := pow_pos (by decide) _
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos powpos s),
    (Nat.le_mul_of_pos_left _ powpos).trans (Nat.le_mul_of_pos_left _ h)⟩

theorem fitsLayout {m : Meter U} (hm : ∀ u, 20*(budget L w u+1) ≤ m.arena u) :
    FitsLayout m (layout L w) := by
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hN : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hw : KernelScaleBank.width L u+w u+1 ≤ budget L w u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hp := (count_bounds L u).1
    have hs := (count_bounds L u).2
    simp only [layout, header, KernelScaleBank.header, size_prod, size_tally,tally_length]
    omega
  · intro u x
    apply le_trans _ (hm u)
    have bound (l : List F) : size (l.map fun z => Dusk.mark (x z)) ≤ l.length*(4*(w u+1)+4)+1 := by
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [List.map_cons, List.length_cons, size_cons, Dusk.volume]
        rw [Nat.succ_mul l.length]; omega
    have V : (L.rows u).length*(w u+1) ≤ budget L w u := by
      apply Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have N : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change size ((L.rows u).map _) ≤ _
    have h := bound (L.rows u)
    rw [Nat.mul_add, Nat.mul_left_comm _ 4] at h
    omega

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshContext
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the recursion descriptor across the fixed-grid plan

The header on the tape consists of the arithmetic shape rulers and the current
node's descriptor. An arithmetic instruction consumes the same rulers as before
and restores the descriptor. Address instructions receive the entire header so
that a child entry point can construct its new shape from physical data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshContext

open IntegerMultiplication Code KernelPass Space PhysicalWalsh
open PhysicalWalshGrid (Header Row mix scale)

variable {a i o : ℕ} {U F X D : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

variable [Codec D]

variable {m : Meter U} (hm : ∀ u, routeArena L w desc u ≤ m.arena u)
include hm

theorem fitsLayout : FitsLayout m (routeLayout L w desc) := by
  let base : Meter U := {
    scan := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena_le := fun _ => le_rfl
    permit := m.permit }
  have sizes : FitsLayout base (PhysicalWalshGrid.layout L w) := PhysicalWalshGrid.fitsLayout L w (fun _ => le_rfl)
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hh := sizes.header u
    change size (PhysicalWalshGrid.header L w u) ≤ 20*(PhysicalWalshGrid.budget L w u+1) at hh
    change size (PhysicalWalshGrid.header L w u, desc u) ≤ _
    rw [size_prod]
    exact Nat.add_le_add_right (Nat.add_le_add_right hh _) _
  · intro u x
    apply (sizes.row u x).trans
    apply le_trans _ (hm u)
    dsimp only [base,routeArena]; omega

end PhysicalWalshContext

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness of a generated matrix mixer in the recursive stream grammar

The command runs on the full routed packet, keeping its recursion descriptor.
The clock for physically replicating the width ruler fits the local arena,
so the same command also admits bounded live data and return stacks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshContext
open KernelPass KernelPass.ComputableSyntax KernelPassMix

variable {U F X D H : Type} [Codec H] [Codec D] {a i o : ℕ}

/-- Lift the witnessed run of the very same command to a bounded open call
without consuming a child allowance. -/
theorem Sound.runs {cmd : Cmd} {key : H → Rulers} {f : RowFunction}
    (h : Sound cmd key i o f) (m : Meter U) (u : X → U) (z : X → H × Bank)
    (K : ℕ) (volume : ∀ x, expense key (z x) ≤ K*(m.arena (u x)+1)) :
    PhysicalWalsh.Runs cmd m 0 u (fun x => send (z x))
      (fun x => send (answer key i o f (z x))) := by
  obtain ⟨C, run⟩ := h
  refine ⟨(C+1)*(K+1), fun x env t s _ p base cap => ?_⟩
  have e : expense key (z x) + 1 ≤ (K+1)*(m.arena (u x)+1) := by
    rw [Nat.succ_mul]; have := volume x; omega
  have bytes : size (z x) ≤ expense key (z x) := Nat.le_add_right ..
  have localBound : size (z x) + C*(expense key (z x)+1) ≤ (C+1)*(K+1)*(m.arena (u x)+1) := calc
    _ ≤ (C+1)*(expense key (z x)+1) := by rw [Nat.succ_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_left (C+1) e).trans_eq (Nat.mul_assoc ..).symm
  have time : (C+1)*(K+1)*(m.arena (u x)+1) ≤ (C+1)*(K+1)*(m.scan (u x)+1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (m.arena_le (u x)))
  apply (BoundedFits.of_fits (run (z x) env p)
    (cap := base + ((C+1)*(K+1)*(m.arena (u x)+1)+s))
    (depth := (C+1)*(K+1)*(m.arena (u x)+1)+s) ?_ (by omega)).mono (by omega) le_rfl le_rfl
  intro j
  have start := (cap.pile 0 (send (z x))) j
  change _ ≤ base + size (z x) at start
  omega

variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)
  {m : Meter U} (fit : ∀ s, routeArena L w desc s ≤ m.arena s)

include fit in
private theorem expense_packet (s : U) (x : Rows (routeLayout L w desc) s i) :
    expense (routeKey D) (packet (routeLayout L w desc) s x) ≤ (i+6)*(m.arena s+1) := by
  have bankBound := (fitsLayout L w desc fit).packet s x
  have gr : PhysicalWalshGrid.budget L w s ≤ m.arena s := by
    apply le_trans _ (fit s)
    unfold routeArena
    omega
  have cpu : ((L.rows s).length+1)*size (tally (w s+1)) ≤ 3 * PhysicalWalshGrid.budget L w s := by
    simp only [size_tally,tally_length,PhysicalWalshGrid.budget]
    ring_nf
    omega
  have hG := Nat.mul_le_mul_left 3 gr
  change size (packet (routeLayout L w desc) s x) +
    ((tally (L.rows s).length).length+1)*size (tally (w s+1)) ≤ _
  rw [tally_length]
  rw [Nat.add_mul i 3] at bankBound
  rw [Nat.add_mul i 6]
  omega

omit [Codec D] in
private theorem answer_mix (c : Fin o → Fin i → Coefficient) (s : U)
    (x : Rows (routeLayout L w desc) s i) (room : PhysicalWalshGrid.mixFits L w c s x) :
    answer (routeKey D) i o (mixMarked c) (packet (routeLayout L w desc) s x) =
      packet (routeLayout L w desc) s (PhysicalWalshGrid.mix L w c s x) := by
  apply answer_bank (routeKey D) _ (L.rows s) (w s) (mixMarked c)
    (fun z b => Dusk.mark (x b z)) (fun z b => Dusk.mark (rounded (c b) (fun j => x j z))) rfl
  intro z hz
  exact mixMarked_exact c (fun j => x j z) (room z hz)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → PhysicalWalshGrid.Row L w s)
  (child : Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → PhysicalWalshGrid.Row L w s)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → Prop)
  (childReady : Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → Prop)

include fit

/-- A generated, well-ranged dyadic mixer implements the typed primitive on
the layout used for recursive children and permutations. -/
theorem implements_mix (u : X → U) (c : Fin o → Fin i → Coefficient) (cmd : Cmd)
    (h : Sound cmd (routeKey D) i o (mixMarked c)) :
    PhysicalWalshCompile.Implements (routeOps L w desc xor child) (routeGuards L w desc xorReady childReady)
      m u ⟨i,o,.mix c⟩ cmd := by
  intro x room
  have run := h.runs m u (fun t => packet (routeLayout L w desc) (u t) (x t)) (i+6)
    (fun t => expense_packet L w desc fit (u t) (x t))
  change PhysicalWalsh.Runs cmd m 0 u _ (fun t => send (packet (routeLayout L w desc) (u t)
    (PhysicalWalshGrid.mix L w c (u t) (x t))))
  simpa only [answer_mix L w desc c _ _ (room _)] using run

/-- On a tag-zero opcode the compiler's typed decoder uses precisely its
row-major coefficient table. Missing entries decode as zero. -/
theorem implements_leaf_mix (u : X → U) (op : Op) (tag : op.1 = 0) (cmd : Cmd)
    (h : Sound cmd (routeKey D) (arg op 0) (arg op 1) (mixMarked (EffectiveMix.coeff op))) :
    PhysicalWalshCompile.Implements (routeOps L w desc xor child) (routeGuards L w desc xorReady childReady)
      m u (Packed.leaf (a+1) op) cmd := by
  rw [Packed.leaf, ite_eq_left tag]
  exact implements_mix L w desc fit xor child xorReady childReady u (EffectiveMix.coeff op) cmd h

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixBankOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical bank commands generated from literal mix instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveMixBank

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters GeneratorSyntax
open KernelPass KernelPass.ComputableSyntax KernelPassMix Filter

/-- For each raw opcode the output file encodes the actual command on the tape.
All executions restore the opaque control fields along with the two arithmetic
rulers. Register support is uniform even for malformed literal opcodes. -/
theorem compileOpcode {H : Type} [Codec H] (key : H → Rulers) (hk : Code.Easy key) :
    ∀ᶠ R in atTop, ∃ c : Op → Cmd, Effective ltr c ∧ ∀ op, Within R (c op) ∧
      Sound (c op) key (arg op 0) (arg op 1) (mixMarked (EffectiveMix.coeff op)) :=
  compile key hk _ _ (primrec_arg.comp Primrec.id (.const 0)).to_comp
    (primrec_arg.comp Primrec.id (.const 1)).to_comp _ EffectiveMix.markedFamily

open PhysicalWalsh PhysicalWalshContext

/-- The command family can be selected before the shape, meter, and input are
known. It implements the decoded mix leaf on every ready recursive packet. -/
theorem compileRoute (D : Type) [Codec D] :
    ∀ᶠ R in atTop, ∃ c : Op → Cmd, Effective ltr c ∧ ∀ op, Within R (c op) ∧
      ∀ {a : ℕ} {U F X : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)
        (m : Meter U), (∀ s, routeArena L w desc s ≤ m.arena s) →
        ∀ (xor : Fin (a+1) × Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → PhysicalWalshGrid.Row L w s)
          (child : Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → PhysicalWalshGrid.Row L w s)
          (xorReady : Fin (a+1) × Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → Prop)
          (childReady : Fin (a+1) → ∀ s, PhysicalWalshGrid.Row L w s → Prop)
          (u : X → U), op.1 = 0 →
          PhysicalWalshCompile.Implements (routeOps L w desc xor child)
            (routeGuards L w desc xorReady childReady) m u (Packed.leaf (a+1) op) (c op) := by
  have select : Code.Easy (routeKey D) := Easy.fst.compose Easy.fst
  filter_upwards [compileOpcode (routeKey D) select] with R hc
  obtain ⟨c,he,h⟩ := hc
  exact ⟨c,he,fun op => ⟨(h op).1,fun L w d _ fits xor child xr cr u tag =>
    implements_leaf_mix L w d fits xor child xr cr u op tag (c op) (h op).2⟩⟩

end KernelEffectiveMixBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective geometry of a recursive Walsh piece

A compact descriptor stores the level, active bit count, and word width in
unary, and both spectator lengths in binary. From this descriptor one fixed
tape program computes the new descriptor for a given child slot. Unary layout
rulers used by a bank pass can be expanded separately at their encoded size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh

variable (A W : ℕ)

private theorem groups_le (W : ℕ) (s : Shape) : groups W s ≤ s.pref :=
  max_le s.pref_pos (Nat.div_le_self _ _)

/-- The active size of the physical grid at a nonbase node is exactly the
number of address bits written in its compact descriptor. -/
theorem grid_width (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    KernelScaleBank.width (coords a W) s = grow (a+1) s.level := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  change (a+1)*(2*(a+1)^(s.level-1)) = 2*(a+1)^s.level
  rw [hj,Nat.succ_sub_one, pow_succ]; ring

theorem grid_size (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    size (PhysicalWalshGrid.header (coords a W) Shape.w s) ≤ 10*(count (a+1) s+s.w+1) + 8 := by
  have hg := (groups_le W s).trans (left_le_count (a+1) s)
  have suff : s.suff ≤ count (a+1) s :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^grow (a+1) s.level)).trans (inner_le_count (a+1) s)
  have width := grid_width W a s hs
  have bits : grow (a+1) s.level ≤ count (a+1) s := (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ s.suff_pos)).trans (inner_le_count (a+1) s)
  have lanes := Nat.mul_le_mul_right (inner (a+1) s) (groups_le W s)
  change groups W s * (2^grow (a+1) s.level*s.suff) ≤ count (a+1) s at lanes
  simp only [PhysicalWalshGrid.header,KernelScaleBank.header,KernelScaleBank.count_eq,
    size_prod,size_tally,tally_length,width]
  change 2 * (groups W s * (2 ^ grow (a+1) s.level * s.suff)) + 1 + (2*(s.w+1)+1) + 1 +
    (2*groups W s+1+(2*s.suff+1)+1+(2*grow (a+1) s.level+1)+1)+1 ≤ _
  omega

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChildAdapter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parking the parent descriptor across a recursive Walsh call

The caller's enriched grid packet contains a singleton work row. The down
command emits the tagged child descriptor and that same row, with the parent's
entire header beneath them. The up command restores the singleton row bank
and its original header after the child returns.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ChildAdapter

open IntegerMultiplication Code Space PhysicalWalsh

private theorem header_size (a W : ℕ) (s : Shape) (pos : 0 < s.level) :
    size (saved a W s) ≤ 30*volume (a+1) s + Header.scale (a+1) s + 9 := by
  have h := Header.grid_size W a s pos
  have n : count (a+1) s + 1 ≤ volume (a+1) s := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have w : s.w + grow (a+1) s.level + 1 ≤ volume (a+1) s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  change size (PhysicalWalshGrid.header (coords a W) Shape.w s) + Header.scale (a+1) s + 1 ≤ _
  omega

private theorem expose_easy {R : Type} [Codec R] (dummy : R) : Easy (expose dummy) :=
  (Easy.fst.compose Easy.snd).pair ((Easy.snd.compose (Iter.leader dummy)).pair Easy.fst)

private theorem tagRow_easy {R : Type} [Codec R] : Easy (@tagRow R) := by unfold tagRow; fun_prop

private theorem replaceRow_easy {R : Type} [Codec R] : Easy (@replaceRow R) := by
  unfold replaceRow
  exact Easy.snd.pair (((Easy.fst.compose Easy.snd).pair (Easy.const [])).compose Easy.cons)

end PhysicalWalshNode.ChildAdapter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a child descriptor with literal arity, batch and axis inputs

One polynomial descriptor command reads its three parameters from the tape.
The input carries the active bit count in unary, bounding the smaller child
bit count that will be used as the exponent in the spectator lengths.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode

private theorem key : regime.Has input := regime.self

private theorem arity : Realizes regime fun t => t.a+1 := key.ez (Easy.fst.compose Easy.fst)
private theorem batch : Realizes regime World.W := key.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
private theorem axis : Realizes regime fun t => t.axis.val := key.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
private theorem wire : regime.Has descriptor := key.ez Easy.snd

private theorem level : Realizes regime fun t => t.shape.level := wire.ez (Easy.fst.compose Easy.fst)
private theorem active : Realizes regime fun t => grow (t.a+1) t.shape.level :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
private theorem width : Realizes regime fun t => t.shape.w+1 :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
private theorem prefFigure : Figure regime fun t => t.shape.pref :=
  ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value t.shape.pref⟩
private theorem suffix : Figure regime fun t => t.shape.suff :=
  ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value t.shape.suff⟩

private theorem predLevel : Realizes regime (fun t => t.shape.level-1) := level.minused (Realizes.fix 1)

private theorem childBits : Realizes regime fun t => grow (t.a+1) (t.shape.level-1) := by
  have formula : Figure regime (fun t => grow (t.a+1) (t.shape.level-1)) :=
    (Figure.natural 2).multiplied ((Figure.of_spoken arity).repeated predLevel)
  have d : Dom regime.scale (fun t => size (tally (grow (t.a+1) t.shape.level))) := Regime.Small.extent active
  apply formula.pay (d.mono ?_)
  intro t
  have hA : 1 ≤ t.a+1 := by omega
  have hle := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hA (Nat.sub_le t.shape.level 1))
  simp only [size_tally,tally_length]; unfold grow; omega

theorem childWire : regime.Has (fun t => Header.wire (t.a+1) (child t)) := by
  have group : Figure regime (fun t => groups t.W t.shape) :=
    (Figure.natural 1).maximum (prefFigure.quotients (Figure.of_spoken batch))
  have leftWidth := axis.times childBits
  have rightWidth := ((arity.minused (Realizes.fix 1)).minused axis).times childBits
  have pref := group.multiplied ((Figure.natural 2).repeated leftWidth)
  have suff := ((Figure.natural 2).repeated rightWidth).multiplied suffix
  exact ((Regime.Has.pair predLevel (Regime.Has.pair childBits width))).pair
    ((Header.toBinary pref).pair (Header.toBinary suff))

/-- A single descriptor command works for every template, slot and level. -/
theorem generated : regime.Has tag := by
  have pol : Poly (fun w : Header.Wire => ((!w.1.1.isEmpty),w)) := by
    exact ((Easy.fst.compose Easy.fst).compose (Carry.vacant Unit) |>.compose
      (show Easy (! · : Bool → Bool) from Easy.finite _)).pair Easy.identity |>.poly
  have h := childWire.thenDo pol
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t

  cases e : (child t).level with
  | zero => simp [tag,Header.wire,e,tally]
  | succ n => simp [tag,Header.wire,e,tally_succ]

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source specialization of the recursive descriptor command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Strip PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

private theorem supply {R : ℕ} (hr : 3 ≤ R) :
    Family R (fun k : Control => fun w : Header.Wire => (params k.1 k.2.1 k.2.2,w)) :=
  Family.pair hr (Family.pair hr (Family.tally (by omega) _ Computable.fst)
    (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp Computable.snd))
      (Family.tally (by omega) _ (Computable.snd.comp Computable.snd)))) Family.identity

/-- The same register cutoff and polynomial degree apply to the full
parameterized compact descriptor generator, including its literal prelude_. -/
theorem configuredWith {H : Type} [Codec H] (f : World → H) (hf : regime.Has f) : ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧ ConfiguredWith f d c := by
  have ext : Dom regime.scale (fun t => size (f t)) := Regime.Small.extent hf
  obtain ⟨clock,dt,body,K,hbody⟩ := hf
  obtain ⟨d,C,bound⟩ := dt.add ext
  obtain ⟨R,hr,hreg⟩ := ((eventually_ge_atTop 3).and (RegisterSelect.within_eventually body)).exists
  obtain ⟨pre,he,hpre⟩ := supply hr
  refine ⟨R,d+1,fun k => (pre k).join body,by omega,he.join (effective_const ltr body),
    fun k => ⟨(hpre k).1,hreg⟩,?_⟩
  intro a W ax
  let k : Control := (a+1,W,ax.val)
  obtain ⟨B,hB⟩ := (hpre k).2
  let P := size (params (a+1) W ax.val)+2
  let D := C*P^d
  refine ⟨B+K*(D+1)+D+2,fun s => ?_⟩
  let t : World := ⟨a,W,ax,s⟩
  let N := Header.scale (a+1) s+1
  have npos : 0 < N := Nat.succ_pos _
  have qpos : 1 ≤ N^(d+1) := Nat.one_le_pow _ _ npos
  have nle : N ≤ N^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right npos (by omega : 1 ≤ d+1)
  have inp : regime.scale t+1 ≤ P*N := by
    change size (params (a+1) W ax.val) + Header.scale (a+1) s +1+1 ≤
      (size (params (a+1) W ax.val)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  have caps : clock t + size (f t) ≤ D*N^(d+1) := by
    have h := (bound t).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left inp d))
    rw [mul_pow,← Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right npos (by omega)))
  have timeGen : K*(clock t+1) ≤ (K*(D+1))*N^(d+1) := by
    rw [Nat.mul_assoc,Nat.succ_mul]
    exact Nat.mul_le_mul_left K (by omega)
  have timePre := Nat.mul_le_mul_left B nle
  constructor
  · intro env r
    have first := hB (Header.wire (a+1) s) env r
    have bod := hbody t env r
    apply (first.join bod).mono
    change B*N + K*(clock t+1)+2 ≤ (B+K*(D+1)+D+2)*N^(d+1)
    simp only [Nat.add_mul]; omega
  · change size (f t) ≤ (B+K*(D+1)+D+2)*N^(d+1)
    simp only [Nat.add_mul]; omega

/-- Specialize the emitter to the tagged recursive child descriptor. -/
theorem configured : ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧ Configured d c :=
  configuredWith tag generated

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildAdapter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source-generating the descent and return frames of a recursive call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (header_size)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (expose)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (expose_easy)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (tagRow)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (tagRow_easy)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (replaceRow)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ChildAdapter (replaceRow_easy)

private theorem fitsLeft {c : Cmd} {a b z : Tree} {env : Env} {park : Deck} {n : ℕ}
    (h : Fits env c (pile 0 a (pile 0 z park)) (pile 0 b (pile 0 z park)) n) :
    Fits env (leftCmd c) (pile 0 (.fork a z) park) (pile 0 (.fork b z) park) (n+7) :=
  (fits_pair (h.join (fits_pack _ _ _ _ _))).mono (by omega)

/-- Both commands have the same meaning for any compact descriptor program
satisfying the polynomial bound on its own input and output. -/
private theorem assemble {d : ℕ} (hd : 1 ≤ d) {c : Control → Cmd} (calculate : Configured d c)
    {ex tg ret : Cmd} (xe : Runs ex (expose ([] : Stream))) (xt : Runs tg (@tagRow Stream))
    (xr : Runs ret (@replaceRow Stream)) :
    Adapter d (fun k => (ex.join (leftCmd (c k))).join tg) ret := by
  obtain ⟨E,hE⟩ := xe
  obtain ⟨T,hT⟩ := xt
  obtain ⟨U,hU⟩ := xr
  intro a W ax
  obtain ⟨G,g⟩ := calculate a W ax
  let C := E*45 + G + T*(G+45) + U*(G+45) + (G+45) + 12
  refine ⟨C,fun s pos row => ?_⟩
  let t := (⟨a,W,ax,s⟩ : World)
  let parent := ChildAdapter.saved a W s
  let pow := (Header.scale (a+1) s+1)^d
  let v := ChildAdapter.volume (a+1) s
  let b := pow + v + size row + 1
  have bp : 1 ≤ b := by dsimp [b]; omega
  have pbound : pow ≤ b := by dsimp [b]; omega
  have scale : Header.scale (a+1) s ≤ pow := by
    have hp := Nat.pow_le_pow_right (Nat.succ_pos (Header.scale (a+1) s)) hd
    rw [pow_one] at hp
    exact (Nat.le_succ _).trans hp
  have hdr := header_size a W s pos
  change size parent ≤ 30*v + Header.scale (a+1) s + 9 at hdr
  have room : size parent ≤ 40*b := by dsimp only [b]; omega
  have small : size parent + size row + 4 ≤ 45*b := by dsimp only [b] at *; omega
  let tagged := tag t
  have hc := g s
  have tagCap : size tagged ≤ G*pow := hc.2
  have wireCap : size tagged.2 ≤ size tagged := by
    rw [size_prod tagged]
    omega
  have budget : size tagged + size row + size parent + 3 ≤ (G+45)*b := by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left G pbound
    omega
  have qSize : size (parent,[row])+1 ≤ 45*b := by
    simpa only [size_prod,size_cons,size_nil,Prod.fst,Prod.snd] using (by omega :
      size parent + (size row+1+1)+1+1 ≤ 45*b)
  have tagSize : size (tagged,row,parent)+1 ≤ (G+45)*b := by
    simpa only [size_prod,Prod.fst,Prod.snd] using (by omega :
      size tagged + (size row + size parent + 1)+1+1 ≤ (G+45)*b)
  have replySize : size ((tagged.2,row),parent)+1 ≤ (G+45)*b := by
    simpa only [size_prod,Prod.fst,Prod.snd] using (by omega :
      size tagged.2 + size row+1+size parent+1+1 ≤ (G+45)*b)
  have allBudget : G*b + (E*45)*b + (T*(G+45))*b + (U*(G+45))*b + (G+45)*b + 12*b ≤ C*b := by
    dsimp [C]; simp only [Nat.add_mul]; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro env park
    have ep := hE (parent,[row]) env park
    have cl := fitsLeft (hc.1 env (pile 0 (send (row,parent)) park))
    have tc := hT (tagged,row,parent) env park
    apply ((ep.join cl).join tc).mono
    have eb := Nat.mul_le_mul_left E qSize
    have tb := Nat.mul_le_mul_left T tagSize
    have gb := Nat.mul_le_mul_left G pbound
    rw [← Nat.mul_assoc] at eb tb
    change E*(size (parent,[row])+1)+(G*pow+7)+2 + T*(size (tagged,row,parent)+1)+2 ≤ C*b
    omega
  · intro env park
    apply (hU ((tagged.2,row),parent) env park).mono
    have ub := Nat.mul_le_mul_left U replySize
    rw [← Nat.mul_assoc] at ub
    change U*(size ((tagged.2,row),parent)+1) ≤ C*b
    omega
  · change size (parent,[row]) ≤ C*b
    have h45 : 45*b ≤ (G+45)*b := Nat.mul_le_mul_right _ (by omega)
    omega
  · change size ((tagged.2,row),parent) ≤ C*b
    omega
  · change size parent ≤ C*b
    have h40 : 40*b ≤ (G+45)*b := Nat.mul_le_mul_right _ (by omega)
    omega

/-- The prologue and return adapter are chosen before the template, slot,
layout, input rows, and recursive time and space budgets. -/
theorem compiledFrames : ∃ (R d : ℕ) (down : Control → Cmd) (up : Cmd),
    1 ≤ d ∧ Effective ltr down ∧ (∀ k, Within R (down k)) ∧ Within R up ∧ Adapter d down up := by
  obtain ⟨R,d,c,hd,he,hR,calculate⟩ := configured
  obtain ⟨ex,xe⟩ := expose_easy ([] : Stream)
  obtain ⟨tg,xt⟩ := @tagRow_easy Stream _
  obtain ⟨ret,xr⟩ := @replaceRow_easy Stream _
  obtain ⟨L,lr,le',rex,rtg,rret⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop 1).and
    ((RegisterSelect.within_eventually ex).and ((RegisterSelect.within_eventually tg).and
      (RegisterSelect.within_eventually ret))))).exists
  exact ⟨L,d,_,ret,hd,((effective_const ltr ex).join (effective_left he)).join (effective_const ltr tg),
    fun k => ⟨⟨rex,within_left le' (RegisterSelect.within_mono lr _ (hR k))⟩,rtg⟩,rret,assemble hd calculate xe xt xr⟩

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling the normalized recursive command on a physical work lane

At each child entry the parent layout enumerates precisely the child's flat
record interval. The parent header is reconstructed on return. The polynomial
degree and the code handling the finite set of slots are fixed independently
of the input width and the contents of the stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass Space PhysicalWalsh

private theorem flat_child {a W : ℕ} (axis : Fin (a+1)) (s : Shape) (pos : 0 < s.level) (x : Data s) :
    (work a W).store s x = flat (a+1) (descend (a+1) W axis s) x := by
  have size := Header.grid_width W a s pos
  change (a+1)*(2*(a+1)^(s.level-1)) = grow (a+1) s.level at size
  change (List.range (groups W s*(2^((a+1)*(2*(a+1)^(s.level-1)))*s.suff))).map (Dusk.mark ∘ x) =
    (List.range (count (a+1) (descend (a+1) W axis s))).map (Dusk.mark ∘ x)
  rw [size, child_count s axis pos]
  rfl

private theorem row_budget {a W : ℕ} (axis : Fin (a+1)) (s : Shape) (pos : 0 < s.level) (x : Data s) :
    size ((work a W).store s x) ≤ 8*(ChildAdapter.volume (a+1) s+1) := by
  rw [flat_child axis s pos x]
  let L := List.range (count (a+1) (descend (a+1) W axis s))
  have h (l : List ℕ) : size (l.map (Dusk.mark ∘ x)) = l.length*(4*(s.w+1)+4)+1 := by
    induction l with
    | nil => simp
    | cons z l ih => simp only [List.map_cons, List.length_cons, size_cons, Function.comp_apply, Dusk.volume, ih] <;> ring
  have cg : count (a+1) (descend (a+1) W axis s) ≤ count (a+1) s := by
    rw [child_count s axis pos]; exact Nat.mul_le_mul_right _ (max_le s.pref_pos (Nat.div_le_self ..))
  change size (L.map (Dusk.mark ∘ x)) ≤ _
  rw [h, List.length_range]
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ cg) 1)
  unfold ChildAdapter.volume
  ring_nf; omega

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One emitted recursive child call with its parent frame restored -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax

theorem effective_command {down : Control → Cmd} (he : Effective ltr down) (up : Cmd) :
    Effective ltr (command down up) := he.join (effective_const ltr _)

theorem within_command {R : ℕ} {down : Control → Cmd} {up : Cmd}
    (hr : 0 < R) (hd : ∀ k, Within R (down k)) (hu : Within R up) (k : Control) :
    Within R (command down up k) :=
  ⟨hd k, RegisterWitness.splitRoot_within.mpr ⟨hr,trivial,trivial,trivial,hr⟩, hu⟩

private theorem closed_output {X U : Type} (m : Meter U) (u : X → U) {c : Cmd}
    {q r : X → Tree} {h : X → ℕ} (D : ℕ) (bound : ∀ x, h x ≤ D*(m.arena (u x)+1))
    (clock : ∀ x env park, Fits env c (pile 0 (q x) park) (pile 0 (r x) park) (h x))
    (inputSize : ∀ x, (q x).count ≤ h x) :
    Runs c m 0 u q r := by
  apply Runs.closed
  refine ⟨2*D,fun x env park b hp => ?_⟩
  have he := bound x
  have hs := inputSize x
  have ht : D*(m.arena (u x)+1) ≤ D*(m.scan (u x)+1) := Nat.mul_le_mul_left D (Nat.succ_le_succ (m.arena_le (u x)))
  have hc := BoundedFits.of_fits (clock x env park) (cap := b+(2*D)*(m.arena (u x)+1))
    (depth := (2*D)*(m.arena (u x)+1)) (fun j => ?_) (by rw [Nat.mul_assoc, Nat.two_mul]; omega)
  · exact hc.mono (by dsimp only [Function.comp_apply]; rw [Nat.mul_assoc,Nat.two_mul]; omega) le_rfl le_rfl
  · rw [Nat.mul_assoc,Nat.two_mul]
    by_cases hj : j=0
    · subst j
      rw [letters_here,List.length_append,Tree.spell_length]
      have := hp 0
      omega
    · rw [pile_far _ _ (Ne.symm hj)]
      have := hp j
      omega

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (flat_child)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (row_budget)

/-- The actual child command has one unit of recursive time, independently
of its descriptor and the extent of the restored parent frame. -/
theorem runs {a W d : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (down : Control → Cmd) (up : Cmd) (frame : Adapter d down up)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)
    (cap : ∀ s, allowance (a+1) d s ≤ arena s) (axis : Fin (a+1)) :
    let vm := spec hw p scan arena cost
    let u := fun t : vm.Step => t.val.shape
    ∀ x : ∀ t, Rows (work a W) (u t) 1,
    (∀ t, Good hw p (descend (a+1) W axis (u t)) (x t 0)) →
    Runs (command down up (a+1,W,axis.val)) vm.meter 1 u
      (fun t => send (packet (work a W) (u t) (x t)))
      (fun t => send (packet (work a W) (u t) (fun _ : Fin 1 => run hw p (descend (a+1) W axis (u t)) (x t 0)))) := by
  intro vm u x ready
  obtain ⟨C,hframe⟩ := frame a W axis
  let shape t := descend (a+1) W axis (u t)
  let y (t : vm.Step) := childInvocation hw p t.val t.property axis (x t 0) (ready t)
  let parent t := ChildAdapter.saved a W (u t)
  let input t := (work a W).store (u t) (x t 0)
  let output t := (work a W).store (u t) (run hw p (shape t) (x t 0))
  let localTime (t : vm.Step) (row : Stream) :=
    C*((Header.scale (a+1) (u t)+1)^d + ChildAdapter.volume (a+1) (u t) + size row +1)
  have pos (t : vm.Step) : 0 < (u t).level := t.property
  have fits (t : vm.Step) (v : Data (u t)) :
      localTime t ((work a W).store (u t) v) ≤ (C*9)*(arena (u t)+1) := by
    have bound := cap (u t)
    change (count (a+1) (u t)+1)*(grow (a+1) (u t).level+(u t).w+1)+(Header.scale (a+1) (u t)+1)^d ≤ arena (u t) at bound
    rw [Nat.add_comm (grow _ _) (u t).w] at bound
    change ChildAdapter.volume (a+1) (u t)+(Header.scale (a+1) (u t)+1)^d ≤ arena (u t) at bound
    have vol := row_budget (W := W) axis (u t) (pos t) v
    dsimp only [localTime]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left C
    omega
  have call : Runs (.again 0) vm.meter 1 u (vm.query ∘ y) (vm.reply ∘ y) := by
    refine ⟨0,fun t env clock space permit park base hp => ?_⟩
    simpa using permit (y t) ⟨pos t,t.val.batches,axis,rfl⟩ park base hp
  have useFrame := call.left (fun t => send (parent t)) (C*9)
    (fun t => (hframe (u t) (pos t) (input t)).2.2.2.2.trans (fits t (x t 0)))
  have eqIn (t) : input t = flat (a+1) (shape t) (x t 0) := flat_child axis _ (pos t) _
  have eqOut (t) : output t = flat (a+1) (shape t) (run hw p (shape t) (x t 0)) := flat_child axis _ (pos t) _
  have pre : Runs (down (a+1,W,axis.val)) vm.meter 0 u
      (fun t => send (parent t,[input t])) (fun t => .fork (vm.query (y t)) (send (parent t))) := by
    apply closed_output vm.meter u (h := fun t => localTime t (input t))
      (C*9) (fun t => fits t (x t 0)) _ (fun t => (hframe (u t) (pos t) (input t)).2.2.1)
    intro t env park
    have h := (hframe (u t) (pos t) (input t)).1 env park
    change Fits env _ _ (pile 0 (.fork (.fork (.atom _) (send (_, flat (a+1) (shape t) (x t 0)))) _) _) _
    rw [← eqIn t]
    exact h
  have post : Runs up vm.meter 0 u (fun t => .fork (vm.reply (y t)) (send (parent t)))
      (fun t => send (parent t,[output t])) := by
    apply closed_output vm.meter u (h := fun t => localTime t (output t))
      (C*9) (fun t => fits t (run hw p (shape t) (x t 0))) ?_ ?_
    · intro t env park
      change Fits env _ (pile 0 (.fork (send (_,flat (a+1) (shape t) (run hw p (shape t) (x t 0)))) _) _) _ _
      rw [← eqOut t]
      exact (hframe (u t) (pos t) (output t)).2.1 env park
    · intro t
      change (Tree.fork (send (_,flat (a+1) (shape t) (run hw p (shape t) (x t 0)))) _).count ≤ _
      rw [← eqOut t]
      exact (hframe (u t) (pos t) (output t)).2.2.2.1
  exact pre.seq (useFrame.seq post)

/-- A well-formed opcode invokes exactly the indicated shorter slot with the
parent plan and the guard for its reached input lane. -/
theorem implements {a W d : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (down : Control → Cmd) (up : Cmd) (frame : Adapter d down up)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)
    (cap : ∀ s, allowance (a+1) d s ≤ arena s) (op : Op)
    (hop : op.1 = 3) (valid : arg op 0 < a+1) :
    LeafRuns hw p scan arena cost op (command down up (a+1,W,arg op 0)) := by
  dsimp only [LeafRuns]
  rw [show Packed.leaf (a+1) op = ⟨1,1,Plan.child ⟨arg op 0,valid⟩⟩ by simp [Packed.leaf,hop,valid]]
  exact runs hw p down up frame scan arena cost cap ⟨arg op 0,valid⟩

/-- One code generator and register cutoff serve every recursively called
node. The local polynomial degree is selected together with the emitter. -/
theorem compile : ∃ (c : Control → Cmd) (R d : ℕ),
    Effective ltr c ∧ 1 ≤ d ∧ (∀ k, Within R (c k)) ∧
    ∀ (a W : ℕ) (hw : 0 < W) (p : Plan (a+1) W W)
      (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
      (∀ s, allowance (a+1) d s ≤ arena s) → ∀ (op : Op), op.1 = 3 → arg op 0 < a+1 →
        LeafRuns hw p scan arena cost op (c (a+1,W,arg op 0)) := by
  obtain ⟨R,d,down,up,hd,he,hr,hu,frame⟩ := compiledFrames
  refine ⟨command down up,R+1,d,effective_command he up,hd,fun k => within_command (by omega)
    (fun k => RegisterSelect.within_mono (Nat.le_succ R) _ (hr k))
    (RegisterSelect.within_mono (Nat.le_succ R) _ hu) k,?_⟩
  intro a W hw p scan arena cost cap op tag valid
  exact implements hw p down up frame scan arena cost cap op tag valid

theorem primrec_rawControl : Primrec rawControl := by
  have pa : Primrec (fun e : Raw × Op => (ComputableSyntax.Shape.algebra e.1.1).parse e.1.2) := ComputableSyntax.Shape.primrec_algebra.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst)
  exact (Primrec.fst.comp Primrec.fst).pair (((Primrec.fst.comp Primrec.fst).comp pa).pair
    (primrec_arg.comp Primrec.snd (.const 0)))

/-- A child opcode participates directly in the prefix compiler interface.
The arity and actual square width may vary across selected templates. -/
theorem compileRaw : ∃ (c : Raw → Op → Cmd) (R d : ℕ), Effective ltr (Function.uncurry c) ∧
    1 ≤ d ∧ (∀ raw op, Within R (c raw op)) ∧
    ∀ (a W : ℕ) (ops : List Op) (_ : (Packed.decode (a+1) ops).i = W)
      (hw : 0 < W) (p : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
      (cost : ∀ s, arena s ≤ scan s), (∀ s, allowance (a+1) d s ≤ arena s) →
      ∀ (op : Op), op.1 = 3 → arg op 0 < a+1 →
        LeafRuns hw p scan arena cost op (c (a+1,ops) op) := by
  obtain ⟨c,R,d,he,hd,hr,run⟩ := compile
  refine ⟨fun raw op => c (rawControl (raw,op)), R,d,he.comp primrec_rawControl.to_comp,hd,
    fun raw op => hr _,?_⟩
  intro a W ops eqn hw p scan arena cost cap op tag valid
  dsimp only [rawControl]
  rw [← Packed.decode_shape, show (Packed.decode (a+1) ops).shape.1.1 = W from eqn]
  exact run a W hw p scan arena cost cap op tag valid

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective dispatch of physical Walsh instructions

The bounded tape program follows the total prefix decoder, including its
zero-row convention for malformed axes and the identity on a diagonal XOR.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext PhysicalWalshCompileChild
open CommonRegisters GeneratorSyntax Filter

private theorem effectiveIf {X : Type} [Primcodable X] {f g : X → Cmd} {p : X → Prop}
    [DecidablePred p] (hp : PrimrecPred p) (hf : Effective ltr f) (hg : Effective ltr g) :
    Effective ltr (fun x => if p x then f x else g x) :=
  (Computable.cond hp.decide.to_comp hf hg).of_eq (fun x => by by_cases h : p x <;> simp [h])

private theorem effective_dispatchFor {X : Type} [Primcodable X] (raw : X → Raw) (hr : Primrec raw)
    {mix scale} {xorCode : X → Op → Cmd} {child : Raw → Op → Cmd}
    (hm : Effective ltr mix) (hs : Effective ltr scale)
    (hx : Effective ltr (Function.uncurry xorCode)) (hc : Effective ltr (Function.uncurry child)) :
    Effective ltr (fun e : X × Op => dispatch mix scale (fun _ => xorCode e.1) child (raw e.1) e.2) := by
  have A : Primrec (fun e : X × Op => (raw e.1).1) := Primrec.fst.comp (hr.comp Primrec.fst)
  have tag : Primrec (fun e : X × Op => e.2.1) := Primrec.fst.comp Primrec.snd
  have arg' (k : ℕ) : Primrec (fun e : X × Op => arg e.2 k) := primrec_arg.comp Primrec.snd (.const k)
  have sc := hs.comp ((Primrec.nat_sub.comp A (.const 1)).pair Primrec.snd).to_comp
  exact effectiveIf (Primrec.eq.comp tag (.const 0)) (hm.comp Computable.snd)
    (effectiveIf (Primrec.eq.comp tag (.const 1))
      (effectiveIf ((Primrec.nat_lt.comp (arg' 0) A).and (Primrec.nat_lt.comp (arg' 1) A))
        (effectiveIf (Primrec.eq.comp (arg' 0) (arg' 1)) (effective_const ltr .pass) hx)
        (effective_const ltr (mix zeroOpcode)))
      (effectiveIf (Primrec.eq.comp tag (.const 2)) sc
        (effectiveIf (Primrec.eq.comp tag (.const 3))
          (effectiveIf (Primrec.nat_lt.comp (arg' 0) A) (hc.comp ((hr.to_comp.comp Computable.fst).pair Computable.snd)) (effective_const ltr (mix zeroOpcode)))
          (effective_const ltr .pass))))

theorem within_dispatch {R : ℕ} {mix scale xorCode child}
    (hm : ∀ op, Within R (mix op)) (hs : ∀ p, Within R (scale p))
    (hx : ∀ raw op, Within R (xorCode raw op)) (hc : ∀ raw op, Within R (child raw op))
    (raw : Raw) (op : Op) : Within R (dispatch mix scale xorCode child raw op) := by
  unfold dispatch
  split_ifs <;> first | apply hm | apply hs | apply hx | apply hc | trivial

private theorem diagonal {a W : ℕ} (hw : 0<W) (p : Plan (a+1) W W)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) s ≤ arena s)
    (op : Op) (tag : op.1 = 1) (valid : arg op 0 < a+1) (eqn : arg op 0 = arg op 1) :
    PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op .pass := by
  let vm := spec hw p scan arena cost
  let u (t : vm.Step) := t.val.shape
  let i : Fin (a+1) := ⟨arg op 0,valid⟩
  let L := work a W
  have same : Packed.leaf (a+1) op = ⟨1,1,Plan.xor (i,i)⟩ := by
    simp [Packed.leaf,tag,←eqn,valid,i]
  dsimp only [PhysicalWalshCompileChild.LeafRuns]
  rw [same]
  intro x _
  have row (t : vm.Step) : (fun _ : Fin 1 => PhysicalWalshNode.xor a (i,i) (u t) (x t 0)) = x t := by
    funext j n
    rw [show j=0 from Subsingleton.elim _ _]
    change x t 0 (xorIndex a (i,i) (u t) n) = x t 0 n
    rw [xorIndex_diag]
  change Runs .pass vm.meter 0 u (fun t => send (packet L (u t) (x t)))
    (fun t => send (packet L (u t) (fun _ : Fin 1 => PhysicalWalshNode.xor a (i,i) (u t) (x t 0))))
  simp only [row]
  refine ⟨4, fun t env clock space _ park base hp => ?_⟩
  have small := (fitsLayout (m:=vm.meter) (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) fit).packet (u t) (x t)
  change (send (packet L (u t) (x t))).count ≤ 4*(arena (u t)+1) at small
  apply (BoundedFits.pass (env := env) ((hp.pile 0 (send (packet L (u t) (x t)))).mono
    (by omega : base + _ ≤ base+(4*(arena (u t)+1)+space)))).mono _ le_rfl le_rfl
  change 1 ≤ 4*(scan (u t)+1)+0*clock
  omega

/-- All valid and malformed instructions are covered. The only external
routine is the non-diagonal physical XOR permutation. -/
theorem compileWith_q684_oai {Z : Type} [Primcodable Z] (xorCode : Z × Raw → Op → Cmd) (N : ℕ)
    (effective : Effective ltr (Function.uncurry xorCode)) (within : ∀ r op, Within N (xorCode r op)) :
    ∃ (emit : Z × Raw → Op → Cmd) (R d : ℕ), Effective ltr (Function.uncurry emit) ∧
      1 ≤ d ∧ (∀ raw op, Within R (emit raw op)) ∧
      ∀ (z : Z) (a W : ℕ) (ops : List Op), (Packed.decode (a+1) ops).i = W →
        ∀ (hw : 0<W) (p : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
          (cost : ∀ s, arena s ≤ scan s), (∀ s, allowance (a+1) d s ≤ arena s) →
          (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) s ≤ arena s) →
          (∀ op, op.1 = 1 → arg op 0 < a+1 → arg op 1 < a+1 → arg op 0 ≠ arg op 1 →
            PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op (xorCode (z,a+1,ops) op)) →
          ∀ op, PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op (emit (z,a+1,ops) op) := by
  obtain ⟨child,Rc,d,ec,hd,hc,childOK⟩ := compileRaw
  obtain ⟨R,mixPack,scalePack,rx,rc⟩ := ((KernelEffectiveMixBank.compileRoute Header.Wire).and
    (EffectiveScale.compile_q684.and ((eventually_ge_atTop N).and (eventually_ge_atTop Rc)))).exists
  obtain ⟨mix,em,hm⟩ := mixPack
  obtain ⟨scale,es,hs⟩ := scalePack
  refine ⟨fun k => dispatch mix scale (fun _ => xorCode k) child k.2,R,d,
    effective_dispatchFor Prod.snd Primrec.snd em es effective ec,hd,
    fun k => within_dispatch (fun op => (hm op).1) (fun k => (hs k).1)
      (fun _ op => RegisterSelect.within_mono rx _ (within k op))
      (fun raw op => RegisterSelect.within_mono rc _ (hc raw op)) k.2,?_⟩
  intro z a W ops width hw p scan arena cost cap fit xrun
  let vm := spec hw p scan arena cost
  let u (t : vm.Step) := t.val.shape
  let L := coords a W
  let w := PhysicalWalshNode.Shape.w
  let desc := Header.wire (a+1)
  let xc := PhysicalWalshNode.xor a
  let cc := fun axis s => run hw p (descend (a+1) W axis s)
  let xr := fun (_ : Fin (a+1) × Fin (a+1)) (s : PhysicalWalshNode.Shape) (_ : Data s) => True
  let cr := fun axis s => Good hw p (descend (a+1) W axis s)
  have mixOK (op : Op) (ht : op.1 = 0) : PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op (mix op) :=
    (hm op).2 L w desc vm.meter fit xc cc xr cr u ht
  have zeroOK := mixOK zeroOpcode rfl
  dsimp only [PhysicalWalshCompileChild.LeafRuns] at zeroOK
  rw [leaf_zeroOpcode] at zeroOK
  intro op
  by_cases t0 : op.1=0
  · simpa [dispatch,t0] using mixOK op t0
  by_cases t1 : op.1=1
  · by_cases v0 : arg op 0<a+1
    · by_cases v1 : arg op 1<a+1
      · by_cases eqn : arg op 0=arg op 1
        · simpa [dispatch,t0,t1,v0,v1,eqn] using diagonal hw p scan arena cost fit op t1 v0 eqn
        · simpa [dispatch,t0,t1,v0,v1,eqn] using xrun op t1 v0 v1 eqn
      · simpa [PhysicalWalshCompileChild.LeafRuns,Packed.leaf,dispatch,t0,t1,v0,v1] using zeroOK
    · simpa [PhysicalWalshCompileChild.LeafRuns,Packed.leaf,dispatch,t0,t1,v0] using zeroOK
  by_cases t2 : op.1=2
  · simp only [dispatch,ite_eq_right t0,ite_eq_right t1,ite_eq_left t2,Nat.add_sub_cancel]
    exact (hs (a,op)).2 L w desc vm.meter fit xc cc xr cr u t2
  by_cases t3 : op.1=3
  · by_cases v0 : arg op 0<a+1
    · simpa [dispatch,t0,t1,t2,t3,v0] using childOK a W ops width hw p scan arena cost cap op t3 v0
    · simpa [PhysicalWalshCompileChild.LeafRuns,Packed.leaf,dispatch,t0,t1,t2,t3,v0] using zeroOK
  · simp only [PhysicalWalshCompileChild.LeafRuns,Packed.leaf,dispatch,ite_eq_right t0,ite_eq_right t1,ite_eq_right t2,ite_eq_right t3]
    exact (empty_sound (routeOps L w desc xc cc) (routeGuards L w desc xr cr) u
        (fitsLayout (m:=vm.meter) L w desc fit))

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.compileWith_q684_oai := @OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.compileWith_q684_oai
