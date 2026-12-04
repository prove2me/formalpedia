-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedLayer.effectivePlansAt_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:25.657511+00:00
-- url     : https://prove2.me/submissions/11f19fcd-b3c3-45c4-93b0-b545749118d2

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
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
import Definitions.hex_b6.hex_78.Def_OAIQ684N028
import Theorems.hex_0a.hex_08.Thm_OAI_Computability_NearSquareRoot_FixedLayer_effectiveDiagonalAt_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateEffectiveTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective families with simultaneous time and live-stack bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space Filter

namespace Family

variable {P : Type} [Primcodable P] {I J : P → Type} {t s : ∀ p, I p → ℕ}
  {u v w z : ∀ p, I p → Tree}

theorem control (tag : ∀ p, I p → Bool)
    (hf : Family (fun p (i : {i // tag p i = false}) => t p i.val) (fun p i => s p i.val)
      (fun p i => u p i.val) (fun p i => v p i.val))
    (ht : Family (fun p (i : {i // tag p i = true}) => t p i.val) (fun p i => s p i.val)
      (fun p i => u p i.val) (fun p i => v p i.val)) :
    Family t (fun p i => s p i+(u p i).count) (fun p i => .fork (.atom (tag p i)) (u p i)) v := by
  obtain ⟨c,R,ce,hR,hc⟩ := hf
  obtain ⟨d,S,de,_,hd⟩ := ht
  let W := max R S
  have hp : 0 < W := hR.trans_le (le_max_left ..)
  refine ⟨fun p => decodeBit (c p) (d p),W,?_,hp,fun p => ⟨?_,(hc p).2.control (tag p) (hd p).2⟩⟩
  · apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
    apply KernelEffectiveFamily.effective_splitRoot _ _ (effective_const _ _)
    intro b
    cases b
    · exact ce
    · exact de
  · apply RegisterWitness.splitRoot_within.mpr
    refine ⟨hp,trivial,trivial,RegisterWitness.splitRoot_within.mpr ⟨hp,?_,?_,trivial⟩⟩
    · exact RegisterSelect.within_mono (le_max_left ..) _ (hc p).1
    · exact RegisterSelect.within_mono (le_max_right ..) _ (hd p).1

end Family
end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductMatrixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of a fixed-point transform

A factorization lists its leftmost factor first. Matrix-vector execution applies
its factors from right to left. For the adjoint transform the order reverses and
each individual matrix is replaced by its conjugate transpose.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductMatrixLayers

open Matrix WithLp SynchronizedPadding
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem execute_prefix (ms : List (Square ι)) (h : UnitaryFactors ms) (x : ι → ℂ)
    {j : ℕ} (hj : j ≤ ms.length) :
    exactLayerPrefix (ideal ms h) (toLp 2 x) j =
      toLp 2 ((ms.reverse.take j).reverse.prod *ᵥ x) := by
  induction j with
  | zero => simp [exactLayerPrefix]
  | succ j ih =>
    have hj' : j < ms.reverse.length := by simpa using hj
    rw [exactLayerPrefix, ih (by omega), List.take_succ_eq_append_getElem hj']
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.prod_cons, ideal, LinearIsometryEquiv.coe_toLinearIsometry, matrixIsometry_apply]
    simp [atTick, List.getElem?_eq_getElem hj', Matrix.mulVec_mulVec]

theorem execute (ms : List (Square ι)) (h : UnitaryFactors ms) (x : EuclideanSpace ℂ ι) :
    exactLayerPrefix (ideal ms h) x ms.length = toLp 2 (ms.prod *ᵥ ofLp x) := by
  simpa [List.take_of_length_le (show ms.reverse.length ≤ ms.length by simp)] using
    execute_prefix ms h (ofLp x) (le_refl ms.length)

end
end ProductMatrixLayers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerTickets
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological physical stage headers for the synchronized transform

The direction and matrix-list index address the finite schedule. Its rows act
on a column vector in reverse order. Each header also carries the kind of the
selected row, so the dispatcher can enter the appropriate physical subroutine.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayerTickets

open IntegerMultiplication Code ShortFourier.BatchWord
open SynchronizedLayers.ScheduleProgram

theorem header_poly : Poly header := by
  have tab : Poly (fun p : Key × Tally => Iter.pick (default : Entry) (directedPlan p.1,p.2)) :=
    ((Easy.fst.poly.compose directedPlan_poly).pair Easy.snd.poly).compose (Iter.facile _).poly
  have code := tab.sndCompose.fstCompose
  exact code.pair ((Easy.fst.sndCompose).poly.pair ((Easy.fst.fstCompose).poly.pair Easy.snd.poly))

theorem chronological_poly : Poly chronological := by
  have list := (directedPlan_poly.compose (Easy.ruler Easy.identity).poly).compose Iter.poly_line
  exact (Poly.identity.pair list.rev).compose (Poly.push (false,[]) [] header_poly)

end FixedLayerTickets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatching a physical row by its two encoded opcode bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate Space FixedPoint DigitPacking FixedLayerTickets
  SynchronizedLayers SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord SynchronizedPadding Matrix

set_option maxRecDepth 3500
noncomputable section

private theorem second_mem {X : Type} {b : Bool} {w : List X} {r : Bool × X}
    (hr : r ∈ orientRows (b,w)) : r.2 ∈ w := by
  cases b
  · change r ∈ w.map (fun x => (false,x)) at hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact hx
  · change r ∈ w.reverse.map (fun x => (true,x)) at hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact List.mem_reverse.mp hx

private theorem actual_code (p : Key) (j : Fin (directedPlan p).length) :
    kindCode (classify (directedPlan p)[j.val].2.1) = (directedPlan p)[j.val].2.1 := by
  let r := (directedPlan p)[j.val]
  have mem : r ∈ orientRows (p.1,boxPlan p.2) := List.getElem_mem ..
  have h := second_mem mem
  obtain ⟨u,_,hc⟩ := List.mem_flatMap.mp h
  simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at hc
  change kindCode (classify r.2.1) = r.2.1
  rcases hc with z|z|z <;> rw [z] <;> rfl

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)
  (hd : ∀ i, 4 ≤ (box (n i)).length)

private theorem inputSize (hn : ∀ i, 2 ≤ n i) (e : RowInput n hv dir) :
    size (encodedInput n hv dir e) ≤ 1920000100000*(n e.instanceIndex+1) := by
  let i := e.instanceIndex
  have h := phaseStageTicket_size (addressBits (n i)) (dir i) e.position.val e.position.isLt
  have w : addressBits (n i)+1 ≤ 192*n i :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans (array_volume (hn i))
  have q := framed_size (hn i) e.payload
  have head : e.ticket n hv dir = phaseStageTicket (addressBits (n i)) (dir i) e.position.val e.position.isLt :=
    header_at _ _
  change (send (e.ticket n hv dir)).count + (framed e.payload).count + 1 ≤ _
  rw [head]
  change size _ + _ + 1 ≤ _
  dsimp only [i] at *
  omega

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the two-bit physical Fourier-row dispatcher -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate Space FixedPoint DigitPacking FixedLayerTickets
  SynchronizedLayers SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord SynchronizedPadding Matrix
open EffectiveBoundedTask

set_option maxRecDepth 3500
noncomputable section

private theorem budgetFamily {P : Type} [Primcodable P] {I : P → Type}
    {t s tt ss : ∀ p, I p → ℕ} {u v : ∀ p, I p → Tree}
    (h : Family t s u v) (D E : ℕ) (ht : ∀ p i, t p i+1 ≤ D*(tt p i+1))
    (hs : ∀ p i, s p i+1 ≤ E*(ss p i+1)) : Family tt ss u v := by
  obtain ⟨c,R,he,hr,hc⟩ := h
  exact ⟨c,R,he,hr,fun p => ⟨(hc p).1,(hc p).2.bound D E (ht p) (hs p)⟩⟩

/-- Dispatch on one encoded bit. Both parameter-dependent command families
carry their own checked code generation and register bounds. -/
theorem effectiveChooseResult {P X : Type} [Primcodable P] {I : P → Type} [Codec X]
    {Y : (p : P) → I p → Type} (xs : ∀ p, I p → X) (bit : X → Bool) (easy : Easy bit)
    (dst : ∀ p (i : I p), Y p i → Tree) (ok : ∀ p (i : I p), Y p i → Prop)
    {t n : ∀ p, I p → ℕ} (hnt : ∀ p i, n p i ≤ t p i) (K : ℕ)
    (vol : ∀ p i, size (xs p i) ≤ K*(n p i+1))
    (branches : ∀ b : Bool, ∃ out : ∀ p (e : {i // bit (xs p i) = b}), Y p e.val,
      Family (fun p e => t p e.val) (fun p e => n p e.val) (fun p e => send (xs p e.val))
        (fun p e => dst p e.val (out p e)) ∧ ∀ p e, ok p e.val (out p e)) :
    ∃ out : ∀ p i, Y p i, Family t n (fun p i => send (xs p i)) (fun p i => dst p i (out p i)) ∧
      ∀ p i, ok p i (out p i) := by
  classical
  choose f fRun fOk using branches
  let y p i := f (bit (xs p i)) p ⟨i,rfl⟩
  refine ⟨y,?_,fun p i => fOk _ p ⟨i,rfl⟩⟩
  have branch (b : Bool) : Family
      (fun p (e : {i // bit (xs p i) = b}) => t p e.val) (fun p e => n p e.val)
      (fun p e => send (xs p e.val)) (fun p e => dst p e.val (y p e.val)) := by
    apply (fRun b).conform (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    rintro p ⟨i,rfl⟩
    rfl
  have setup : Family t n (fun p i => send (xs p i))
      (fun p i => send (bit (xs p i),xs p i)) :=
    Family.joint (linearTree (fun x => (bit x,x)) (easy.pair Easy.identity)
      (fun z : Sigma I => xs z.1 z.2) K (fun z => hnt z.1 z.2) (fun z => vol z.1 z.2))
  have interpret := Family.control (t := t) (s := n) (u := fun p i => send (xs p i))
    (v := fun p i => dst p i (y p i)) (fun p i => bit (xs p i)) (branch false) (branch true)
  exact setup.sequence (budgetFamily interpret 1 (K+2) (fun _ _ => by simp) (fun p i => by
    have hs := vol p i
    change n p i + size (xs p i) + 1 ≤ _
    rw [Nat.add_mul]; omega))

open _root_.OAI.Computability.NearSquareRoot.FixedLayer (classify)
open _root_.OAI.Computability.NearSquareRoot.FixedLayer (actual_code)
open _root_.OAI.Computability.NearSquareRoot.FixedLayer (inputSize)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (hv : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)
  (hd : ∀ p i, 4 ≤ (box (n p i)).length)

/-- The two physical opcode bits select a generated Walsh, diagonal or
permutation command. The finite register cutoff is common to all parameters. -/
theorem effectiveDispatchAt (hn : ∀ p i, 2 ≤ n p i) (arena clock : P → ℕ → ℕ)
    (fit : ∀ p i, n p i ≤ arena p (n p i)) (lin : ∀ p i, arena p (n p i) ≤ clock p (n p i))
    (runs : ∀ kind, EffectiveImplementsAt n hv dir hd arena clock kind) :
    ∃ y : ∀ p (e : RowInput (n p) (hv p) (dir p)), Array (n p e.instanceIndex),
      Family (fun p e => clock p (n p e.instanceIndex)) (fun p e => arena p (n p e.instanceIndex))
        (fun p e => send (encodedInput (n p) (hv p) (dir p) e)) (fun p e => framed (y p e)) ∧
        ∀ p e, rowError (n p) (hv p) (dir p) (hd p) e (y p e) := by
  let X p := RowInput (n p) (hv p) (dir p)
  let src p := encodedInput (n p) (hv p) (dir p)
  let fst (x : Payload) := x.1.1.1
  let snd (x : Payload) := x.1.1.2
  have fe : Easy fst := by unfold fst; fun_prop
  have se : Easy snd := by unfold snd; fun_prop
  have hcode p (e : X p) : kindCode (classify ((e.ticket (n p) (hv p) (dir p)).1)) = (e.ticket (n p) (hv p) (dir p)).1 := by
    rw [RowInput.ticket,header_at]
    exact actual_code _ _
  have volume p (e : X p) : size (src p e) ≤ 1920000100000*(arena p (n p e.instanceIndex)+1) :=
    (inputSize (n p) (hv p) (dir p) (hn p) e).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (fit p e.instanceIndex)))
  apply effectiveChooseResult src fst fe (fun _ _ => framed)
    (fun p => rowError (n p) (hv p) (dir p) (hd p)) (fun p e => lin p e.instanceIndex)
    1920000100000 volume
  intro a
  cases a with
  | true =>
    let J p := {e : X p // fst (src p e) = true}
    have cast p (e : J p) : HasKind (n p) (hv p) (dir p) .walsh e.val := by
      have h := hcode p e.val
      have ha : (e.val.ticket (n p) (hv p) (dir p)).1.1 = true := e.property
      simpa [HasKind,classify,ha] using h.symm
    obtain ⟨out,machine,num⟩ := runs .walsh
    let f p (e : J p) := (⟨e.val,cast p e⟩ : {e : X p // HasKind (n p) (hv p) (dir p) .walsh e})
    exact ⟨fun p e => out p (f p e),machine.on f,fun p e => num p (f p e)⟩
  | false =>
    let J p := {e : X p // fst (src p e) = false}
    apply effectiveChooseResult (fun p (e : J p) => src p e.val) snd se (fun _ _ => framed)
      (fun p e => rowError (n p) (hv p) (dir p) (hd p) e.val)
      (fun p e => lin p e.val.instanceIndex) 1920000100000
      (fun p e => volume p e.val)
    intro b
    let L p := {e : J p // snd (src p e.val) = b}
    let kind : Kind := if b then .diagonal else .permutation
    have cast p (e : L p) : HasKind (n p) (hv p) (dir p) kind e.val.val := by
      have h := hcode p e.val.val
      have ha : (e.val.val.ticket (n p) (hv p) (dir p)).1.1 = false := e.val.property
      have hb : (e.val.val.ticket (n p) (hv p) (dir p)).1.2 = b := e.property
      simpa [HasKind,classify,ha,hb,kind] using h.symm
    obtain ⟨out,machine,num⟩ := runs kind
    let f p (e : L p) := (⟨e.val.val,cast p e⟩ : {e : X p // HasKind (n p) (hv p) (dir p) kind e})
    exact ⟨fun p e => out p (f p e),machine.on f,fun p e => num p (f p e)⟩


end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal chronological Fourier sweep for a supplied row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate ProductRecovery DigitPacking
open FixedPoint FixedLayerTickets ShortFourier.BatchWord GeneratorSyntax CommonRegisters
open EffectiveBoundedTask

theorem effective_sweepCmd {P : Type} [Primcodable P] {c : P → Cmd} (h : Effective ltr c) :
    Effective ltr (fun p => sweepCmd (c p)) := by
  apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
  apply (effective_const ltr (move 0 1 2)).join
  apply Effective.tie
  apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
  exact (effective_const ltr (move 1 0 2)).join ((effective_const ltr (pack 0)).join
    (h.join (effective_const ltr (.again 0))))

theorem within_sweepCmd {c : Cmd} {R : ℕ} (hR : 3 ≤ R) (h : Within R c) : Within R (sweepCmd c) := by
  unfold sweepCmd
  rw [RegisterWitness.splitRoot_within]
  refine ⟨by omega,trivial,trivial,?_,(RegisterLookup.sweepBody_within hR c).mpr h⟩
  simp [move,forward,forwardBody,flood,give,pack,Within]
  omega

noncomputable section

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
/-- Recover the physical program used by the chronological sweep. Both callers
supply their particular checked commands, so the inferred sweep runs that very
row instruction at every ticket and uses the corresponding header prelude_. -/
theorem namedProgramAt (area : I → ℕ) (fit : ∀ i, n i ≤ area i) (hn : ∀ i, 2 ≤ n i) (hk : ∀ i, 1 ≤ addressBits (n i))
    (F : ∀ i, Program (hv i))
    (len : ∀ i, steps (hv i) (F i) = (directedPlan (rowKey n dir i)).length)
    (ok : ∀ i, ForwardOK (hv i) (F i) ∨ InverseOK (hv i) (F i))
    (out : (i : I) → Fin (directedPlan (rowKey n dir i)).length →
      Array (n i) → Array (n i))
    (agree : ∀ i (j : Fin (directedPlan (rowKey n dir i)).length) u,
      nextArray (hv i) (F i) j.val u =
        out i ⟨(directedPlan (rowKey n dir i)).length-1-j.val, by omega⟩ u)
    (clock : ℕ → ℕ) (row pre : Cmd)
    (localRun : Runs row (fun e : RowInput n hv dir => clock (n e.instanceIndex))
      (fun e => area e.instanceIndex) (fun e => .fork (send (e.ticket n hv dir)) (framed e.payload))
      (fun e => framed (out e.instanceIndex e.position e.payload)))
    (prepare : Runs pre (fun e : Admitted n hv => n e.val.1) (fun e => n e.val.1)
      (fun e => framed e.val.2)
      (fun e => .fork (send (chronological (rowKey n dir e.val.1))) (framed e.val.2)))
    (K : ℕ) (vol : ∀ i, (send (chronological (rowKey n dir i))).count ≤ K*(n i+1)) :
    Runs (pre.join (sweepCmd row))
      (fun e : Admitted n hv => 3*boxDepth (addressBits (n e.val.1))*clock (n e.val.1)+n e.val.1)
      (fun e => area e.val.1) (fun e => framed e.val.2) (fun e => framed (eval (hv e.val.1) (F e.val.1) e.val.2)) :=
  runProgramAt_run n hv dir area fit hn hk F len ok out agree clock localRun prepare K vol

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedChronologicalBox
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical forward and adjoint Fourier instructions in execution order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code Matrix SynchronizedBlocks
open SynchronizedLayers.ScheduleProgram

variable {k L : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]

/-- Exact logarithmic row count of the finite-tape output. -/
theorem executionPlan_length (dir : Bool) (k : ℕ) :
    (executionPlan (dir,tally k)).length = 936230400 * Nat.clog 2 k + 117074160 := by
  rw [executionPlan, List.length_reverse, directedPlan_length]
  unfold boxDepth BoxScale.width
  ring

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-candidate transform program from physical opcode semantics

The physical branch at a ticket updates the array in packed address order.
The program translates the incoming and outgoing records through the fixed
directory equivalence. Its exact isometry at tick `t` is the matrix of ticket
`length - 1 - t` in the generated directed word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code DigitPacking FixedPoint FixedCandidate Matrix WithLp
  SynchronizedLayers.ScheduleProgram ShortFourier ShortFourier.BatchWord ProductMatrixLayers
  SynchronizedPadding ResidueFourier ProductRecovery

noncomputable section

private theorem tick_map {X Y : Type} [Fintype Y] [DecidableEq Y] (f : X → Square Y)
    (l : List X) (t : ℕ) (ht : t < l.length) :
    atTick (l.map f) t = f l[l.length-1-t] := by
  have hmap : t < (l.map f).length := by simpa using ht
  have hi : l.length - 1 - t < l.length := by omega
  simp only [atTick, List.getElem?_reverse hmap, List.length_map, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private theorem ticket_depth {k : ℕ} (hk : 1024 ≤ k) (dir : Bool) :
    (directedPlan (dir,tally k)).length ≤ 2^(10*k) := by
  have he := executionPlan_length dir k
  rw [executionPlan, List.length_reverse] at he
  rw [he]
  have hlog : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k)).le
  calc
    936230400 * Nat.clog 2 k + 117074160 ≤ 2^31*k := by omega
    _ ≤ 2^(9*k)*2^k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.lt_two_pow_self (n := k)).le
    _ = _ := by rw [←pow_add]; congr 1; omega

variable {n : ℕ} (h : Directory n) (hd : 4 ≤ (FixedCandidate.box n).length)

theorem programOfRows_steps (dir : Bool) (out : Fin (tickets n dir).length → Array n → Array n) :
    steps h (programOfRows h hd dir out) = (tickets n dir).length :=
  List.length_map (ticketMatrix h hd)

/-- Exact equality of physical records, throughout the whole tape domain. -/
theorem programOfRows_nextArray (dir : Bool) (out : Fin (tickets n dir).length → Array n → Array n)
    (t : ℕ) (ht : t < (tickets n dir).length) (x : Array n) :
    nextArray h (programOfRows h hd dir out) t x =
      out ⟨(tickets n dir).length - 1 - t, by omega⟩ x := by
  have hcomp : (x ∘ index h) ∘ (index h).symm = x := by funext j; simp
  change (recordStep h dir out t (x ∘ index h)) ∘ (index h).symm = _
  rw [recordStep, dite_eq_left ht, hcomp]
  funext j
  simp [ticketIndex]

/-- Local guarantees in the working range give the forward or adjoint
accuracy certificate used by the fixed multiplication candidate. -/
theorem programOfRows_correct (hk : 1024 ≤ addressBits n) (dir : Bool)
    (out : Fin (tickets n dir).length → Array n → Array n) (err : TicketError h hd dir out) :
    if dir then InverseOK h (programOfRows h hd dir out) else ForwardOK h (programOfRows h hd dir out) := by
  let _ := BoxFin.modulus_neZero h
  let ms := (tickets n dir).map (ticketMatrix h hd)
  have hms : UnitaryFactors ms := unitaryTickets h hd dir
  have prod : ms.prod = if dir then (paddedFourier (FixedCandidate.box n))ᴴ else paddedFourier (FixedCandidate.box n) :=
    (directedPlan_correct h hd (physicalLayout h) dir).1
  let F := programOfRows h hd dir out
  let U := if dir then (FixedCandidate.ideal h).symm.toLinearIsometry else (FixedCandidate.ideal h).toLinearIsometry
  have approx : F.Approximates U := by
    refine ⟨?_, ?_, ?_⟩
    · change steps h (programOfRows h hd dir out) ≤ _
      rw [programOfRows_steps]
      exact ticket_depth hk dir
    · intro x
      change exactLayerPrefix (ProductMatrixLayers.ideal ms hms) x ms.length = U x
      rw [execute, prod]
      cases dir
      · rfl
      · exact (matrixIsometry_symm_apply _ (tensorMatrix_axisPadding_unitary
          (B := fun i => Fin (BoxFin.padding (FixedCandidate.box n) i))
          (fun i => axisMatrix (BoxFin.modulus (FixedCandidate.box n) i))
          (fun i => axisMatrix_unitary (BoxFin.modulus (FixedCandidate.box n) i))) (ofLp x)).symm
    · intro t ht r hr
      have ht' : t < (tickets n dir).length := by
        change t < ((tickets n dir).map (ticketMatrix h hd)).length at ht
        simpa using ht
      let j := ticketIndex t ht'
      let x := r ∘ (index h).symm
      have hx : x ∘ index h = r := by funext z; simp [x]
      have hw : working h x := by change ‖recordArray (x ∘ index h)‖ ≤ _; rw [hx]; exact hr
      have he := err j x hw
      rw [hx] at he
      change ‖recordArray (recordStep h dir out t r) -
        (matrixIsometry (atTick ms t) (unitary_atTick hms t)) (recordArray r)‖ ≤ _
      rw [recordStep, dite_eq_left ht']
      change ‖recordArray (out j x ∘ index h) - toLp 2 (atTick ms t *ᵥ (fun z => recordArray r z))‖ ≤ _
      rw [show atTick ms t = ticketMatrix h hd (tickets n dir)[j.val] from tick_map _ _ t ht']
      exact he
  cases dir <;> exact approx

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective full Fourier and adjoint words

The arithmetic input header is generated by one fixed command. Each candidate
has a computably emitted row dispatcher, repeated over the actual chronological
ticket tape by a fixed finite loop. The numerical programs use the outputs of
precisely these executions throughout their admitted domain.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space FixedLayerTickets
  DigitPacking ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

noncomputable section

variable {P : Type} [Primcodable P] {I : P → Type}

set_option maxHeartbeats 1800000 in
/-- The emitted forward or adjoint, with the concrete finite program and
its Fourier accuracy certificate chosen together. -/
theorem effectiveTransformAt (n : ∀ p : P, I p → ℕ) (hv : ∀ p i, Directory (n p i)) (dir : Bool)
    (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
    (hk : ∀ p i, 1024 ≤ addressBits (n p i)) (arena clock : P → ℕ → ℕ)
    (fit : ∀ p i, n p i ≤ arena p (n p i)) (lin : ∀ p i, arena p (n p i) ≤ clock p (n p i))
    (hl : ∀ p i, phaseClock (n p i) ≤ clock p (n p i))
    (perm : EffectiveImplementsAt n hv (fun _ _ => dir) hd arena clock .permutation)
    (walsh : EffectiveImplementsAt n hv (fun _ _ => dir) hd arena clock .walsh) :
    ∃ F : ∀ p i, Program (hv p i),
      (∀ p i, if dir then InverseOK (hv p i) (F p i) else ForwardOK (hv p i) (F p i)) ∧
      EffectivePassAt n hv arena (fun p => wordClock (clock p)) (fun p i => eval (hv p i) (F p i)) := by
  classical
  let d (p : P) (_ : I p) := dir
  obtain ⟨y,run,err⟩ := effectiveDispatchAt n hv d hd hn arena clock fit lin (fun kind => by
    cases kind
    · exact perm
    · exact effectiveDiagonalAt_q684 n hv d hd hn arena clock fit hl
    · exact walsh)
  let out p (i : I p) (j : Fin (tickets (n p i) dir).length) (x : Array (n p i)) : Array (n p i) :=
    if h : working (hv p i) x then y p ⟨i,j,x,h⟩ else x
  have action p (e : RowInput (n p) (hv p) (d p)) : out p e.instanceIndex e.position e.payload = y p e := by
    cases e with
    | mk i j x h => simp only [out,dite_eq_left h]
  have num p i : TicketError (hv p i) (hd p i) dir (out p i) := by
    intro j x hx
    let e : RowInput (n p) (hv p) (d p) := ⟨i,j,x,hx⟩
    exact (action p e) ▸ err p e
  let F p i := programOfRows (hv p i) (hd p i) dir (out p i)
  have valid p i := programOfRows_correct (hv p i) (hd p i) (hk p i) dir (out p i) (num p i)
  refine ⟨F,valid,?_⟩
  let E (v : Tally) := chronological (dir,v)
  have hp : Poly E := ((IntegerMultiplication.Code.Poly.const dir).pair IntegerMultiplication.Code.Poly.identity).compose chronological_poly
  obtain ⟨K,hK⟩ := headerVolume (fun q : Sigma I => n q.1 q.2) (fun q => hn q.1 q.2) E hp
  let Adm p := Admitted (n p) (hv p)
  have boot : Family (fun p (e : Adm p) => n p e.val.1) (fun p e => n p e.val.1)
      (fun _ e => framed e.val.2) (fun p e => .fork (send (chronological (rowKey (n p) (d p) e.val.1))) (framed e.val.2)) := by
    apply Family.joint
    exact prepareHeader (fun q : Sigma Adm => n q.1 q.2.val.1) (fun q => hn q.1 q.2.val.1)
      E hp (fun q => q.2.val.2)
  have localPrograms := run.conform (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p e => congrArg framed (action p e).symm)
  obtain ⟨row,R,er,_,rows⟩ := localPrograms
  obtain ⟨pre,S,ep,_,pres⟩ := boot
  let B := max 3 (max R S)
  have b₃ : 3 ≤ B := le_max_left ..
  have rB : R ≤ B := (le_max_left R S).trans (le_max_right ..)
  have sB : S ≤ B := (le_max_right R S).trans (le_max_right ..)
  refine ⟨fun p => (pre p).join (sweepCmd (row p)),B,ep.join (effective_sweepCmd er),by omega,fun p => ?_⟩
  refine ⟨⟨RegisterSelect.within_mono sB _ (pres p).1,
    within_sweepCmd b₃ (RegisterSelect.within_mono rB _ (rows p).1)⟩,?_⟩
  apply namedProgramAt (n p) (hv p) (d p) (arena p ∘ n p) (fit p) (hn p) (fun i => by have := hk p i; omega) (F p)
    (fun i => programOfRows_steps ..) _ (out p)
    (fun i j x => programOfRows_nextArray (hv p i) (hd p i) dir (out p i) j.val j.isLt x)
    (clock p) (row p) (pre p) (rows p).2 (pres p).2 K (fun i => hK ⟨p,i⟩)
  intro i
  cases eq : dir with
  | false => exact Or.inl (by simpa only [eq,Bool.false_eq_true,ite_false, if_false] using valid p i)
  | true => exact Or.inr (by simpa only [eq,ite_true, if_true] using valid p i)

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectivePlans
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two effective transforms of a fixed candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking ShortFourier.BatchWord

noncomputable section
set_option maxHeartbeats 1800000

/-- Choose both certified numerical words, together with their finite-register
command families, on the same admitted domain and the same input cutoff. -/
theorem effectivePlansAt_q684_oai {P : Type} [Primcodable P] (K : P → ℕ) (hK : ∀ p, 2 ≤ K p)
    (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
    (hd : ∀ p (i : LargeInput (K p)), 4 ≤ (box i.val.width).length)
    (hk : ∀ p (i : LargeInput (K p)), 1024 ≤ addressBits i.val.width)
    (arena clock : P → ℕ → ℕ)
    (fit : ∀ p (i : LargeInput (K p)), i.val.width ≤ arena p i.val.width)
    (lin : ∀ p (i : LargeInput (K p)), arena p i.val.width ≤ clock p i.val.width) (hl : ∀ p (i : LargeInput (K p)), phaseClock i.val.width ≤ clock p i.val.width)
    (perm : ∀ b : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv
      (fun _ _ => b) hd arena clock .permutation)
    (walsh : ∀ b : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv
      (fun _ _ => b) hd arena clock .walsh) :
    ∃ plans : ∀ p (i : LargeInput (K p)), FixedCandidate.Plan (hv p i),
      FixedCandidate.EffectiveTransformAt K hv arena (fun p => wordClock (clock p))
        (fun p i => eval (hv p i) (plans p i).forward) ∧
      FixedCandidate.EffectiveTransformAt K hv arena (fun p => wordClock (clock p))
        (fun p i => eval (hv p i) (plans p i).inverse) := by
  let n (p : P) (i : LargeInput (K p)) := i.val.width
  have guard p (i : LargeInput (K p)) : 2 ≤ n p i := (hK p).trans i.property
  obtain ⟨f,ef,cf⟩ := effectiveTransformAt n hv false hd guard hk arena clock fit lin hl (perm false) (walsh false)
  obtain ⟨j,ej,cj⟩ := effectiveTransformAt n hv true hd guard hk arena clock fit lin hl (perm true) (walsh true)
  exact ⟨fun p i => ⟨f p i,j p i,ef p i,ej p i⟩,cf,cj⟩

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedLayer.effectivePlansAt_q684_oai := @OAI.Computability.NearSquareRoot.FixedLayer.effectivePlansAt_q684_oai
