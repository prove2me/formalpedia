-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:16.905244+00:00
-- url     : https://prove2.me/submissions/c26e0ccf-766a-4fac-977c-782f5bcd8635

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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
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
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006
import Definitions.hex_3c.hex_29.Def_OAIQ684N025
import Theorems.hex_df.hex_35.Thm_OAI_Computability_NearSquareRoot_FixedPoint_preparedSynchronizedPhasePass_q684

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Phase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators Real
open Complex

theorem phase_neg (n) (i : ℤ) : phase n (-i)=(phase n i)⁻¹ := by rw [phase, Int.cast_neg,neg_div,cis_neg]; rfl

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Keeping the operand-width ruler across a physical layer

Only the short stage header is passed to the local program. The unary operand
width is parked while it runs and is reattached to the resulting array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate

/-- Lift a raw-array stage that uses and returns its small descriptor to a
stage on a framed array. It returns the original operand length even if the
stage permutes the entire array. -/
theorem framedStage {I : Type} (n t : I → ℕ) (hn : ∀ i, 2 ≤ n i) (hnt : ∀ i, n i ≤ t i)
    (header : I → Tree) (K : ℕ) (hh : ∀ i, (header i).count ≤ K*(n i+1))
    (x y : (i : I) → Array (n i))
    (raw : BoundedTask t n (fun i => .fork (header i) (send (records (x i))))
      (fun i => .fork (header i) (send (records (y i))))) :
    BoundedTask t n (fun i => .fork (header i) (framed (x i))) (fun i => framed (y i)) := by
  let pack (v : Tree × Tally × List Dusk.Pair) := ((v.1,v.2.2),v.2.1)
  let unpack (v : (Tree × List Dusk.Pair) × Tally) := (v.2,v.1.2)
  have prep := linearTree pack (by unfold pack; fun_prop)
    (fun i => (header i,tally (n i),records (x i))) (K+75001) hnt (fun i => by
      change (Tree.fork (header i) (framed (x i))).count ≤ _
      have := framed_size (hn i) (x i)
      have := hh i
      simp only [Tree.count,Nat.add_mul]
      omega)
  have core := (raw.left (fun i => send (tally (n i)))).bound (time' := t) (space' := n)
    1 4 (fun _ => by simp) (fun i => by change n i + size (tally (n i))+1 ≤ _; simp [size_tally]; omega)
  have done := linearTree unpack (by unfold unpack; fun_prop)
    (fun i => ((header i,records (y i)),tally (n i))) (K+75001) hnt (fun i => by
      have hb := framed_size (hn i) (y i)
      change size (tally (n i), records (y i)) ≤ _ at hb
      have hh' := hh i
      simp only [size_prod,Nat.add_mul] at hb ⊢
      change size (header i) ≤ K*(n i+1) at hh'
      omega)
  exact sequence (sequence prep core) done

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionInvSqrtWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Downward-rounded reciprocal square roots on the integer multiplier's grid

For a positive axis length `a`, divide the integer square-root numerator at
fractional precision `p` by `a`. Both divisions round down, so the result is
exactly the floor of the target scaled by `2^p`. The setup program uses the
same binary words as the P192 square-root and Euclidean-division routines.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Absolute error below one unit in the last place on the reciprocal grid. -/
theorem invSqrtNumerator_error {a : ℕ} (ha : 0 < a) (p : ℕ) :
    |(invSqrtNumerator a p : ℝ) / (2 : ℝ)^p - (Real.sqrt a)⁻¹| < 1 / (2 : ℝ)^p := by
  have hp : 0 < (2 : ℝ)^p := by positivity
  obtain ⟨hl, hu⟩ := invSqrtNumerator_interval ha p
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).2 hl)), neg_sub, sub_lt_iff_lt_add,
    ← add_div, lt_div_iff₀ hp]
  linarith

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving a rounded matrix pass between address layouts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open Matrix WithLp FixedPoint SynchronizedPadding ProductMatrixLayers
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {k : ℕ}

theorem pull_apply (e : α ≃ β) (x : EuclideanSpace ℂ β) (i : α) :
    pull e x i = x (e i) := rfl

theorem pull_recordArray (e : α ≃ β) (r : β → Record k) :
    pull e (recordArray r) = recordArray (r ∘ e) := rfl

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseNormalization
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational square roots and normalization of local table entries

The local two-coordinate decomposition divides each entry of a Walsh-rotated
pair by its modulus. Table preparation can do this with integer square root
and rational division, with a constant loss in precision on the modulus
range furnished by the decomposition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

theorem sqrtRat_interval (p : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    ((sqrtRat p q : ℚ) : ℝ) ≤ Real.sqrt (q : ℝ) ∧
    Real.sqrt (q : ℝ) < ((sqrtRat p q : ℚ) : ℝ) + 1 / (2 : ℝ) ^ p := by
  let n := ⌊q * ((2 : ℚ) ^ p) ^ 2⌋₊
  let s : ℝ := 2 ^ p
  have hs : 0 < s := by dsimp [s] <;> positivity
  have hnq : (n : ℚ) ≤ q * ((2 : ℚ) ^ p) ^ 2 := Nat.floor_le (by positivity)
  have hqn : q * ((2 : ℚ) ^ p) ^ 2 < (n : ℚ) + 1 := Nat.lt_floor_add_one _
  have hn : (n : ℝ) ≤ (q : ℝ) * s ^ 2 := by
    simpa [s] using (Rat.cast_le (K := ℝ)).mpr hnq
  have hn' : (q : ℝ) * s ^ 2 < (n : ℝ) + 1 := by
    simpa [s] using (Rat.cast_lt (K := ℝ)).mpr hqn
  have hl : (n.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hu : (n : ℝ) + 1 ≤ ((n.sqrt : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n)
  have hr : (Real.sqrt (q : ℝ) * s) ^ 2 = (q : ℝ) * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hq)]
  have hnon : 0 ≤ Real.sqrt (q : ℝ) * s := by positivity
  have hl' : (n.sqrt : ℝ) ≤ Real.sqrt (q : ℝ) * s :=
    (sq_le_sq₀ (by positivity) hnon).mp (by rw [hr]; exact hl.trans hn)
  have hu' : Real.sqrt (q : ℝ) * s < (n.sqrt : ℝ) + 1 :=
    (sq_lt_sq₀ hnon (by positivity)).mp (by rw [hr]; exact hn'.trans_le hu)
  have he : ((sqrtRat p q : ℚ) : ℝ) = (n.sqrt : ℝ) / s := by
    simp [sqrtRat, n, s]
  rw [he, ← add_div]
  exact ⟨(div_le_iff₀ hs).mpr hl', (lt_div_iff₀ hs).mpr hu'⟩

theorem normSqRat_cast (q : ℚ × ℚ) :
    (normSqRat q : ℝ) = ‖toComplex q‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [normSqRat, toComplex, pow_two]

theorem modulus_interval (p : ℕ) (q : ℚ × ℚ) :
    (modulus p q : ℝ) ≤ ‖toComplex q‖ ∧
    ‖toComplex q‖ < (modulus p q : ℝ) + 1 / (2 : ℝ) ^ p := by
  have h := sqrtRat_interval p (normSqRat q) (by unfold normSqRat; positivity)
  rwa [normSqRat_cast, Real.sqrt_sq (norm_nonneg _)] at h

private theorem unitPhase_cast (p : ℕ) (q : ℚ × ℚ) :
    toComplex (unitPhase p q) = toComplex q / ((modulus p q : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [unitPhase, toComplex]
  · simp [unitPhase, toComplex]

/-- Error of rational phase normalization in the uniformly conditioned range
of the pair decomposition. Both the numerator and its computed modulus are
allowed to differ from the ideal values. -/
theorem unitPhase_error (p : ℕ) (q : ℚ × ℚ) (z : ℂ) (ε : ℝ)
    (hz : 1 / 5 ≤ ‖z‖) (hq : ‖toComplex q - z‖ ≤ ε)
    (hε : ε ≤ 1 / 40) (hp : 1 / (2 : ℝ) ^ p ≤ 1 / 40) :
    ‖toComplex (unitPhase p q) - z / (‖z‖ : ℂ)‖ ≤ 10 * (2 * ε + 1 / (2 : ℝ) ^ p) := by
  let r : ℝ := modulus p q
  let γ := z / (‖z‖ : ℂ)
  obtain ⟨hlo, hhi⟩ := modulus_interval p q
  change r ≤ ‖toComplex q‖ at hlo
  change ‖toComplex q‖ < r + _ at hhi
  have hnorm := abs_norm_sub_norm_le (toComplex q) z
  have habs := abs_le.mp (hnorm.trans hq)
  have hr : 1 / 10 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hγ : ‖γ‖ = 1 := by
    simp [γ, div_self hzpos.ne']
  have he : (‖z‖ : ℂ) * γ = z := by
    dsimp [γ]
    field_simp [show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast hzpos.ne']
  have hmod : |‖z‖ - r| ≤ ε + 1 / (2 : ℝ) ^ p := by
    rw [abs_le]
    constructor <;> linarith [one_div_pos.mpr (show 0 < (2 : ℝ) ^ p by positivity)]
  have hnum :
      ‖toComplex q - (r : ℂ) * γ‖ ≤ 2 * ε + 1 / (2 : ℝ) ^ p := calc
    ‖toComplex q - (r : ℂ) * γ‖ = ‖(toComplex q - z) + ((‖z‖ - r : ℝ) : ℂ) * γ‖ := by
      congr 1
      push_cast
      linear_combination -he
    _ ≤ ‖toComplex q - z‖ + ‖((‖z‖ - r : ℝ) : ℂ) * γ‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, hγ, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
  rw [unitPhase_cast]
  change ‖toComplex q / (r : ℂ) - γ‖ ≤ _
  rw [show toComplex q / (r : ℂ) - γ = (toComplex q - (r : ℂ) * γ) / (r : ℂ) by
    field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hrpos.ne'], norm_div,
    Complex.norm_of_nonneg hrpos.le, div_le_iff₀ hrpos]
  have hnon : 0 ≤ 2 * ε + 1 / (2 : ℝ) ^ p := by
    have := (norm_nonneg _).trans hq
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hr hnon]

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRotatedPair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the Walsh-rotated dilation pair

For the chirp multiplier `z`, the top row of the product of the normalized
Walsh matrix and its two-coordinate dilation supplies the phases for all three
Walsh rounds. The following rational computation uses two integer square roots
and has absolute error at most four times the combined input and grid errors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

private theorem cast_rotatedA (p : ℕ) (q : ℚ × ℚ) :
    toComplex (rotatedA p q) =
      (walshRat p : ℂ) * (toComplex q + (dilationTailRat p q : ℂ)) := by
  apply Complex.ext <;> simp [toComplex, rotatedA, Complex.mul_re, Complex.mul_im]

private theorem cast_rotatedB (p : ℕ) (q : ℚ × ℚ) :
    toComplex (rotatedB p q) =
      (walshRat p : ℂ) * ((dilationTailRat p q : ℂ) - star (toComplex q)) := by
  apply Complex.ext <;> simp [toComplex, rotatedB, Complex.mul_re, Complex.mul_im]

private theorem walshRat_error (p : ℕ) :
    0 ≤ (walshRat p : ℝ) ∧ (walshRat p : ℝ) ≤ 1 ∧
    |(walshRat p : ℝ) - (Real.sqrt 2)⁻¹| ≤ 1 / (2 : ℝ) ^ p := by
  obtain ⟨hl, hu⟩ := sqrtRat_interval p 2 (by norm_num)
  simp only [Rat.cast_ofNat] at hl hu
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hrewrite : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  have hwr : (walshRat p : ℝ) = (sqrtRat p 2 : ℝ) / 2 := by simp [walshRat]
  rw [hwr, hrewrite]
  refine ⟨?_, ?_, ?_⟩
  · unfold sqrtRat
    positivity
  · nlinarith [Real.sqrt_nonneg 2]
  · rw [abs_le]
    constructor <;> linarith [show 0 < 1 / (2 : ℝ) ^ p by positivity]

private theorem rotationTail_lipschitz (x y : ℝ) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hx : x ≤ 3 / 4) (hy : y ≤ 3 / 4) :
    |Real.sqrt (1 - x ^ 2) - Real.sqrt (1 - y ^ 2)| ≤ 2 * |x - y| := by
  have lower (z : ℝ) (hz₀ : 0 ≤ z) (hz : z ≤ 3 / 4) :
      (1 / 2 : ℝ) ≤ Real.sqrt (1 - z ^ 2) ∧
        Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := by
    have hz₂ : z ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by gcongr
    have hs := Real.sq_sqrt (show 0 ≤ 1 - z ^ 2 by nlinarith)
    have hn := Real.sqrt_nonneg (1 - z ^ 2)
    exact ⟨by nlinarith, hs⟩
  obtain ⟨hlx, hsx⟩ := lower x hx₀ hx
  obtain ⟨hly, hsy⟩ := lower y hy₀ hy
  let a := Real.sqrt (1 - x ^ 2)
  let b := Real.sqrt (1 - y ^ 2)
  change 1 / 2 ≤ a at hlx
  change 1 / 2 ≤ b at hly
  change a ^ 2 = _ at hsx
  change b ^ 2 = _ at hsy
  calc |a - b| ≤ |a - b| * (a + b) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith)
       _ = |(a - b) * (a + b)| := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ a + b by linarith)]
       _ = |(y - x) * (x + y)| := by congr 1; nlinarith
       _ = |x - y| * (x + y) := by
          rw [abs_mul, abs_sub_comm y x, abs_of_nonneg (add_nonneg hx₀ hy₀)]
       _ ≤ 2 * |x - y| := by
          rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem rotatedPair_error (p : ℕ) (q : ℚ × ℚ) (z : ℂ) (ε : ℝ)
    (hz : ‖z‖ ≤ 1 / 2) (hq : ‖toComplex q - z‖ ≤ ε) (hε : ε ≤ 1 / 4) :
    let t := Real.sqrt (1 - ‖z‖ ^ 2)
    let h := (Real.sqrt 2)⁻¹
    ‖toComplex (rotatedA p q) - (h : ℂ) * (z + t)‖ ≤ 4 * (ε + 1 / (2 : ℝ) ^ p) ∧
    ‖toComplex (rotatedB p q) - (h : ℂ) * ((t : ℂ) - star z)‖ ≤
      4 * (ε + 1 / (2 : ℝ) ^ p) := by
  let δ : ℝ := 1 / (2 : ℝ) ^ p
  let t := Real.sqrt (1 - ‖z‖ ^ 2)
  let h := (Real.sqrt 2)⁻¹
  let r : ℝ := dilationTailRat p q
  let g : ℝ := walshRat p
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  have hε₀ := (norm_nonneg _).trans hq
  have hdiff := (abs_norm_sub_norm_le (toComplex q) z).trans hq
  have hqmag : ‖toComplex q‖ ≤ 3 / 4 := by linarith [(abs_le.mp hdiff).2]
  have hqrad : 0 ≤ 1 - normSqRat q := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [Rat.cast_sub, Rat.cast_one, normSqRat_cast]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hqmag]
  obtain ⟨hrlo, hrhi⟩ := sqrtRat_interval p (1 - normSqRat q) hqrad
  rw [Rat.cast_sub, Rat.cast_one, normSqRat_cast] at hrlo hrhi
  change r ≤ _ at hrlo
  change _ < r + δ at hrhi
  have hrad := rotationTail_lipschitz ‖toComplex q‖ ‖z‖ (norm_nonneg _) (norm_nonneg _) hqmag
    (by linarith)
  change |Real.sqrt (1 - ‖toComplex q‖ ^ 2) - t| ≤ _ at hrad
  have hrt : |r - t| ≤ 2 * ε + δ := by
    rw [abs_le] at hrad ⊢
    constructor <;> linarith [hrad.1, hrad.2]
  have hrtC : ‖(r : ℂ) - (t : ℂ)‖ ≤ 2 * ε + δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hrt
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [sq_nonneg ‖z‖]⟩
  have htC : ‖(t : ℂ)‖ ≤ 1 := by rwa [Complex.norm_of_nonneg ht₀]
  obtain ⟨hg₀, hg₁, hgh⟩ := walshRat_error p
  change 0 ≤ g at hg₀
  change g ≤ 1 at hg₁
  change |g - h| ≤ δ at hgh
  have common (W V : ℂ) (hW : ‖W‖ ≤ 2) (he : ‖V - W‖ ≤ 3 * ε + δ) :
      ‖(g : ℂ) * V - (h : ℂ) * W‖ ≤ 4 * (ε + δ) := calc
    _ = ‖(g : ℂ) * (V - W) + ((g - h : ℝ) : ℂ) * W‖ := by
      congr 1; push_cast <;> ring
    _ ≤ ‖(g : ℂ) * (V - W)‖ + ‖((g - h : ℝ) : ℂ) * W‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hg₀, Complex.norm_real, Real.norm_eq_abs]
      have hp := mul_le_mul hg₁ he (norm_nonneg _) zero_le_one
      have hs := mul_le_mul hgh hW (norm_nonneg _) hδ.le
      linarith
  simp only [cast_rotatedA, cast_rotatedB]
  change ‖(g : ℂ) * (toComplex q + r) - (h : ℂ) * (z + t)‖ ≤ 4 * (ε + δ) ∧
    ‖(g : ℂ) * ((r : ℂ) - star (toComplex q)) - (h : ℂ) * ((t : ℂ) - star z)‖ ≤
      4 * (ε + δ)
  constructor
  · apply common
    · linarith [norm_add_le z (t : ℂ)]
    · rw [show toComplex q + (r : ℂ) - (z + (t : ℂ)) =
          (toComplex q - z) + ((r : ℂ) - (t : ℂ)) by ring]
      linarith [norm_add_le (toComplex q - z) ((r : ℂ) - (t : ℂ))]
  · apply common
    · have hstar : ‖star z‖ = ‖z‖ := by simp
      linarith [norm_sub_le (t : ℂ) (star z)]
    · rw [show (r : ℂ) - star (toComplex q) - ((t : ℂ) - star z) =
          ((r : ℂ) - (t : ℂ)) - star (toComplex q - z) by rw [star_sub]; ring]
      have hs : ‖star (toComplex q - z)‖ = ‖toComplex q - z‖ := norm_star _
      linarith [norm_sub_le ((r : ℂ) - (t : ℂ)) (star (toComplex q - z))]

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local phase tables of the synchronized two-coordinate factors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open ComplexConjugate

private theorem norm_mul_error {x y x' y' : ℂ} {E : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h₁ : ‖x' - x‖ ≤ E) (h₂ : ‖y' - y‖ ≤ E) (hE : E ≤ 1) :
    ‖x' * y' - x * y‖ ≤ 3 * E := by
  have h : ‖y'‖ ≤ 2 := by
    have h := norm_add_le (y' - y) y
    rw [sub_add_cancel, hy] at h
    linarith
  calc
    _ = ‖(x' - x) * y' + x * (y' - y)‖ := by congr 1; ring
    _ ≤ ‖(x' - x) * y'‖ + ‖x * (y' - y)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, hx, one_mul]
      linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (x' - x))]

private theorem table_values (p : ℕ) (a b : ℚ × ℚ) (i : Fin 6) :
    let u := toComplex (unitPhase p a)
    let v := toComplex (unitPhase p b)
    let r : ℂ := (modulus p a : ℝ)
    let s : ℂ := (modulus p b : ℝ)
    toComplex (rationalTable p a b i) =
      ![u, Complex.I * conj v, r + Complex.I * s, r - Complex.I * s, 1,
        -Complex.I * conj u * v] i := by
  fin_cases i <;> apply Complex.ext <;>
    simp [rationalTable, toComplex, Complex.mul_re, Complex.mul_im]
  all_goals ring

private theorem middle_error (r s x y : ℝ) (E : ℝ)
    (hr : |r - x| ≤ E) (hs : |s - y| ≤ E) :
    ‖((r:ℂ) + Complex.I * s) - ((x:ℂ) + Complex.I * y)‖ ≤ 2 * E ∧
    ‖((r:ℂ) - Complex.I * s) - ((x:ℂ) - Complex.I * y)‖ ≤ 2 * E := by
  constructor <;> refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_ <;>
    simp [Complex.mul_re, Complex.mul_im] <;>
    first | linarith | (rw [show -s + y = -(s - y) by ring, abs_neg]; linarith)

private theorem modulus_error (p : ℕ) (q : ℚ × ℚ) (z : ℂ) (ε : ℝ)
    (hq : ‖toComplex q - z‖ ≤ ε) :
    |(modulus p q : ℝ) - ‖z‖| ≤ ε + 1 / (2 : ℝ) ^ p := by
  obtain ⟨hl, hh⟩ := modulus_interval p q
  obtain ⟨hli, hhi⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hq)
  rw [abs_le]
  constructor <;> linarith [one_div_pos.mpr (show (0:ℝ) < 2 ^ p by positivity)]

private theorem rationalTable_error (p : ℕ) (qa qb : ℚ × ℚ) (a b : ℂ) (ε : ℝ)
    (ha : 1 / 5 ≤ ‖a‖) (hb : 1 / 5 ≤ ‖b‖)
    (hqa : ‖toComplex qa - a‖ ≤ ε) (hqb : ‖toComplex qb - b‖ ≤ ε)
    (hε : ε ≤ 1 / 40) (hp : 1 / (2 : ℝ) ^ p ≤ 1 / 40) (i : Fin 6) :
    let u := a / (‖a‖ : ℂ)
    let v := b / (‖b‖ : ℂ)
    let r := (‖a‖ : ℂ)
    let s := (‖b‖ : ℂ)
    ‖toComplex (rationalTable p qa qb i) -
      ![u, Complex.I * conj v, r + Complex.I * s, r - Complex.I * s, 1,
        -Complex.I * conj u * v] i‖ ≤ 90 * (ε + 1 / (2 : ℝ) ^ p) := by
  let U := toComplex (unitPhase p qa)
  let V := toComplex (unitPhase p qb)
  let u := a / (‖a‖ : ℂ)
  let v := b / (‖b‖ : ℂ)
  let δ := 1 / (2 : ℝ) ^ p
  let E := 10 * (2 * ε + δ)
  have hε' := (norm_nonneg _).trans hqa
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hE : E ≤ 1 := by dsimp [E, δ] <;> linarith
  have hU : ‖U - u‖ ≤ E := unitPhase_error p qa a ε ha hqa hε hp
  have hV : ‖V - v‖ ≤ E := unitPhase_error p qb b ε hb hqb hε hp
  have hMul := norm_mul_error (x' := conj U) (y' := V) (x := conj u) (y := v)
    (by simp [u, div_self (show ‖a‖ ≠ 0 by linarith)])
    (by simp [v, div_self (show ‖b‖ ≠ 0 by linarith)])
    (by simpa only [← map_sub, Complex.norm_conj] using hU) hV hE
  have hprod : ‖-Complex.I * conj U * V - -Complex.I * conj u * v‖ ≤ 3 * E := by
    simpa only [mul_assoc, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul] using hMul
  have hIm : ‖Complex.I * conj V - Complex.I * conj v‖ ≤ E := by
    simpa only [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← map_sub, Complex.norm_conj]
      using hV
  obtain ⟨h₁, h₂⟩ := middle_error (modulus p qa) (modulus p qb) ‖a‖ ‖b‖ (ε + δ)
    (modulus_error p qa a ε hqa) (modulus_error p qb b ε hqb)
  dsimp only
  rw [table_values]
  fin_cases i <;> change _ ≤ 90 * (ε + δ)
  · exact hU.trans (by dsimp [E] <;> linarith)
  · exact hIm.trans (by dsimp [E] <;> linarith)
  · exact h₁.trans (by linarith)
  · exact h₂.trans (by linarith)
  · change ‖(1 : ℂ) - 1‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · exact hprod.trans (by dsimp [E] <;> linarith)

/-- The computed coefficients approximate the six explicit factors of the
Walsh-rotated chirp pair. -/
theorem chirpPairTable_approximates (bits : ℕ) (q : ℚ × ℚ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2)
    (hq : ‖toComplex q - z‖ ≤ 1 / (2 : ℝ) ^ (bits + 10)) (i : Fin 6) :
    let t : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℝ)
    let a := (SynchronizedPair.w : ℂ) * (z + t)
    let b := (SynchronizedPair.w : ℂ) * (t - conj z)
    ‖toComplex (chirpPairTable bits q i) - SynchronizedPair.tableEntry a b i‖ ≤
      1 / (2 : ℝ) ^ bits := by
  let p := bits + 10
  let δ : ℝ := 1 / 2 ^ p
  let t : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℝ)
  let a := (SynchronizedPair.w : ℂ) * (z + t)
  let b := (SynchronizedPair.w : ℂ) * (t - conj z)
  have hm : 1 ≤ (2 : ℝ) ^ bits := one_le_pow₀ (by norm_num)
  have hδ : δ ≤ 1 / 1024 := by
    dsimp [δ, p]
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    linarith
  obtain ⟨ha,hb,_⟩ := synchronizedPair_bounds z hz
  obtain ⟨hA,hB⟩ := rotatedPair_error p q z δ hz hq (by linarith)
  have he := rationalTable_error p (rotatedA p q) (rotatedB p q) a b (4 * (δ + δ))
    ha hb hA hB (by linarith) (by change δ ≤ _; linarith) i
  refine he.trans ?_
  dsimp [δ, p]
  rw [pow_add]
  field_simp
  norm_num

/-- The same six ideal entries synthesize the two-coordinate unitary through
three identical normalized Walsh rounds. -/
theorem chirpPairTable_error (bits : ℕ) (q : ℚ × ℚ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2)
    (hq : ‖toComplex q - z‖ ≤ 1 / (2 : ℝ) ^ (bits + 10)) :
    ∃ e : Fin 6 → ℂ, (∀ i, ‖e i‖ = 1) ∧
      (∀ i, ‖toComplex (chirpPairTable bits q i) - e i‖ ≤ 1 / (2 : ℝ) ^ bits) ∧
      SynchronizedPair.pair z = SynchronizedPair.walsh * SynchronizedPair.diag (e 0) (e 1) *
        SynchronizedPair.walsh * SynchronizedPair.diag (e 2) (e 3) *
        SynchronizedPair.walsh * SynchronizedPair.diag (e 4) (e 5) :=
  ⟨_, (SynchronizedPair.pair_eq_table hz).1,
    chirpPairTable_approximates bits q z hz hq, (SynchronizedPair.pair_eq_table hz).2⟩

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairRealization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-tape implementation of the rational local phase tables

P192's binary integer programs evaluate rational expressions while retaining
a positive denominator. The scaled square root adds a binary integer division
and one call to the P192 integer square root before the final rescaling.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication IntegerMultiplication.Brief IntegerMultiplication.Strip
  IntegerMultiplication.Staff IntegerMultiplication.Carry

variable {J : Type} {r : Regime J}

namespace RatRealized

variable {x y : J → ℚ}

theorem natConst (n : ℕ) : RatRealized r (fun _ ↦ n) := by
  simpa only [RatRealized, Rat.cast_natCast] using Blot.natural (Figure.natural (r := r) n)

theorem add (h : RatRealized r x) (k : RatRealized r y) :
    RatRealized r (fun j ↦ x j + y j) := by
  simpa only [RatRealized, Rat.cast_add] using h.adding k

theorem subtr (h : RatRealized r x) (k : RatRealized r y) :
    RatRealized r (fun j ↦ x j - y j) := by
  simpa only [RatRealized, Rat.cast_sub] using h.sub k

theorem neg (h : RatRealized r x) : RatRealized r (fun j ↦ -x j) := by
  simpa only [RatRealized, Rat.cast_neg] using h.minus

theorem mul (h : RatRealized r x) (k : RatRealized r y) :
    RatRealized r (fun j ↦ x j * y j) := by
  simpa only [RatRealized, Rat.cast_mul] using h.times k

theorem positiveDiv (h : RatRealized r x) (k : RatRealized r y) (hy : ∀ j, 0 < y j) :
    RatRealized r (fun j ↦ x j / y j) := by
  simpa only [RatRealized, Rat.cast_div] using h.ratio k (fun j ↦ by exact_mod_cast hy j)

/-- Return zero at a zero denominator; all nonzero denominators are positive. -/
theorem nonnegDiv (h : RatRealized r x) (k : RatRealized r y) (hy : ∀ j, 0 ≤ y j) :
    RatRealized r (fun j ↦ x j / y j) := by
  classical
  have zero : RatRealized r (fun _ ↦ 0) := natConst 0
  have one : RatRealized r (fun _ ↦ 1) := natConst 1
  have test : Classified r (fun j ↦ (0 : ℝ) < (y j : ℝ)) := by
    simpa only [Rat.cast_zero] using zero.compared k
  have guarded := k.choice one test
  have num := h.choice zero test
  have pos j : 0 < (if (0 : ℝ) < (y j : ℝ) then (y j : ℝ) else ((1 : ℚ) : ℝ)) := by
    split <;> first | assumption | norm_num
  have result := num.ratio guarded pos
  have eqn (j : J) :
      (if (0 : ℝ) < (y j : ℝ) then (x j : ℝ) else ((0:ℚ):ℝ)) /
      (if (0 : ℝ) < (y j : ℝ) then (y j : ℝ) else ((1:ℚ):ℝ)) = ((x j / y j : ℚ) : ℝ) := by
    by_cases hpos : (0 : ℝ) < (y j : ℝ)
    · simp [hpos]
    · have hz : (y j : ℝ) = 0 := le_antisymm (le_of_not_gt hpos) (by exact_mod_cast hy j)
      simp [hz]
  simpa only [eqn] using result

theorem powTwo (p : J → ℕ) (hp : Realizes r p) : RatRealized r (fun j ↦ 2 ^ p j) := by
  simpa only [RatRealized, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    Blot.natural ((Figure.natural (r := r) 2).repeated hp)

theorem floor (h : RatRealized r x) : Figure r (fun j ↦ ⌊x j⌋₊) := by
  obtain ⟨a,b,ha,hb,_,he⟩ := h
  dsimp only at he
  have eqn (j : J) : ⌊x j⌋₊ = (a j).toNat / b j := by
    calc
      ⌊x j⌋₊ = ⌊(x j : ℝ)⌋₊ := by rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]
      _ = ⌊(a j : ℝ)⌋₊ / b j := by rw [he, Nat.floor_div_natCast]
      _ = _ := by rw [← Int.floor_toNat, Int.floor_intCast]
  simp_rw [eqn]
  exact ha.toNat.quotients hb

theorem squareRoot {p : J → ℕ} (hp : Realizes r p) (h : RatRealized r x) :
    RatRealized r (fun j ↦ sqrtRat (p j) (x j)) := by
  have s := powTwo p hp
  have scaled : RatRealized r (fun j ↦ x j * (2 ^ p j) ^ 2) := by
    simpa only [pow_two] using mul h (mul s s)
  have root := (floor scaled).rooted
  have frac : RatRealized r (fun j ↦ (Nat.sqrt ⌊x j * (2 ^ p j) ^ 2⌋₊ : ℚ)) := by
    simpa only [RatRealized, Rat.cast_natCast] using Blot.natural root
  exact positiveDiv frac s (fun _ ↦ by positivity)

end RatRealized

private theorem normSqRealized {q : J → ℚ × ℚ} (hq : PairRealized r q) :
    RatRealized r (fun j ↦ normSqRat (q j)) := by
  simpa only [normSqRat, pow_two] using RatRealized.add
    (RatRealized.mul hq.1 hq.1) (RatRealized.mul hq.2 hq.2)

private theorem unitPhaseRealized {p : J → ℕ} (hp : Realizes r p) {q : J → ℚ × ℚ}
    (hq : PairRealized r q) : PairRealized r (fun j ↦ unitPhase (p j) (q j)) := by
  have hm : RatRealized r (fun j ↦ modulus (p j) (q j)) :=
    RatRealized.squareRoot hp (normSqRealized hq)
  have nonneg j : 0 ≤ modulus (p j) (q j) := by unfold modulus sqrtRat; positivity
  exact ⟨RatRealized.nonnegDiv hq.1 hm nonneg, RatRealized.nonnegDiv hq.2 hm nonneg⟩

private theorem rotatedPairRealized {p : J → ℕ} (hp : Realizes r p) {q : J → ℚ × ℚ}
    (hq : PairRealized r q) :
    PairRealized r (fun j ↦ rotatedA (p j) (q j)) ∧
    PairRealized r (fun j ↦ rotatedB (p j) (q j)) := by
  have two : RatRealized r (fun _ ↦ 2) := RatRealized.natConst 2
  have h : RatRealized r (fun j ↦ walshRat (p j)) :=
    RatRealized.positiveDiv (RatRealized.squareRoot hp two) two (by norm_num)
  have t : RatRealized r (fun j ↦ dilationTailRat (p j) (q j)) :=
    RatRealized.squareRoot hp (RatRealized.subtr (RatRealized.natConst 1) (normSqRealized hq))
  exact ⟨⟨RatRealized.mul h (RatRealized.add hq.1 t), RatRealized.mul h hq.2⟩,
    ⟨RatRealized.mul h (RatRealized.subtr t hq.1), RatRealized.mul h hq.2⟩⟩

private theorem tableRealized {p : J → ℕ} (hp : Realizes r p) {a b : J → ℚ × ℚ}
    (ha : PairRealized r a) (hb : PairRealized r b) (i : Fin 6) :
    PairRealized r (fun j ↦ rationalTable (p j) (a j) (b j) i) := by
  have hu := unitPhaseRealized hp ha
  have hv := unitPhaseRealized hp hb
  have hr : RatRealized r (fun j ↦ modulus (p j) (a j)) :=
    RatRealized.squareRoot hp (normSqRealized ha)
  have hs : RatRealized r (fun j ↦ modulus (p j) (b j)) :=
    RatRealized.squareRoot hp (normSqRealized hb)
  fin_cases i
  · exact hu
  · exact ⟨hv.2, hv.1⟩
  · exact ⟨hr, hs⟩
  · exact ⟨hr, RatRealized.neg hs⟩
  · exact ⟨RatRealized.natConst 1, RatRealized.natConst 0⟩
  · exact ⟨RatRealized.subtr (RatRealized.mul hu.1 hv.2) (RatRealized.mul hu.2 hv.1),
      RatRealized.neg (RatRealized.add (RatRealized.mul hu.1 hv.1) (RatRealized.mul hu.2 hv.2))⟩

/-- Every computed table entry is realized by a fixed polynomial P192 program
on the original input, including integer square root, all divisions, products
and signed components. This assertion also covers a zero computed modulus. -/
theorem chirpPairTable_realizable (bits : J → ℕ) (p : Realizes r bits) (q : J → ℚ × ℚ)
    (hq : PairRealized r q) (i : Fin 6) :
    PairRealized r (fun j ↦ chirpPairTable (bits j) (q j) i) := by
  have hp : Realizes r (fun j ↦ bits j + 10) := p.plus (.fix 10)
  obtain ⟨ha,hb⟩ := rotatedPairRealized hp hq
  exact tableRealized hp ha hb i

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-tape setup for all six phases of a dilation pair

A query gives both signed components of a dyadic approximation to the scaled
chirp multiplier. Polynomial setup produces the six coefficients in order,
each in the same finite record format as the main arithmetic passes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Bits Grid Strip Staff Carry Dusk Brief Star

private theorem collectFixed {J X : Type} [Codec X] {r : Regime J} {n : ℕ}
    {f : Fin n → J → X} (hf : ∀ i, r.Has (f i)) :
    r.Has (fun j => List.ofFn (fun i => f i j)) := by
  induction n with
  | zero => simpa using (Regime.fixed (r := r) ([] : List X))
  | succ n ih =>
    have tail := ih (f := fun i => f i.succ) (fun i => hf i.succ)
    have both := ((hf 0).pair tail).ez Easy.cons
    simpa only [List.ofFn_succ] using both

/-- Generate all six records in one polynomial stack task. The precision of
each stored complex coefficient is two fractional guard bits beyond the
requested output accuracy. The ideal multiplier is used only for the proof. -/
theorem computePairTableAt {J : Type} {r : Regime J} (bits : J → ℕ) (hp : Realizes r bits)
    (q : J → ℚ × ℚ) (hq : PairRealized r q)
    (valid : ∀ j, ∃ z : ℂ, ‖z‖ ≤ 1 / 2 ∧
      ‖toComplex (q j) - z‖ ≤ 1 / (2 : ℝ) ^ (bits j + 11)) :
    ∃ output : (j : J) → Fin 6 → Grain (bits j + 5),
      r.Has (fun j => List.ofFn (fun i => mark (output j i))) ∧
      ∀ (j : J) (z : ℂ), ‖z‖ ≤ 1 / 2 →
        ‖toComplex (q j) - z‖ ≤ 1 / (2 : ℝ) ^ (bits j + 11) →
        ∀ i, ‖meaning (bits j + 2) (bits j + 5) (output j i) -
          ShortFourier.dilationTable z i‖ ≤ 1 / (2 : ℝ) ^ bits j := by
  let c (j : J) (i : Fin 6) := toComplex (chirpPairTable (bits j + 1) (q j) i)
  have approx (j : J) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2)
      (h : ‖toComplex (q j) - z‖ ≤ 1 / (2 : ℝ) ^ (bits j + 11)) :=
    chirpPairTable_error (bits j + 1) (q j) z hz h
  have bounded (j : J) (i : Fin 6) : ‖c j i‖ ≤ 2 := by
    obtain ⟨z, hz, hqz⟩ := valid j
    obtain ⟨e, unit, err, _⟩ := approx j z hz hqz
    have add := norm_add_le (c j i - e i) (e i)
    rw [sub_add_cancel, unit] at add
    have small : 1 / (2 : ℝ) ^ (bits j + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    exact add.trans (by linarith [show ‖c j i - e i‖ ≤ _ from err i])
  have make (i : Fin 6) :
      ∃ b : (j : J) → Grain (bits j + 5), Satisfactory (fun j => bits j + 5) r b ∧
        ∀ j, ‖meaning (bits j + 2) (bits j + 5) (b j) - c j i‖ ≤
          2 * Star.drop_ (bits j + 2) := by
    have hc : Curve r (fun j => c j i) :=
      chirpPairTable_realizable (fun j => bits j + 1) (hp.plus (.fix 1)) q hq i
    apply Star.stroke _ _ _ (hp.plus (.fix 2)) (hp.plus (.fix 5)) hc
    intro j
    have h := mul_le_mul_of_nonneg_right (bounded j i)
      (show 0 ≤ (2 : ℝ)^(bits j + 2) by positivity)
    change ‖c j i‖ * _ + 2 < _
    rw [pow_add, pow_add]
    rw [pow_add] at h
    norm_num only [Nat.reducePow, OfNat.ofNat, Nat.cast_ofNat] at h ⊢
    linarith [show 1 ≤ (2 : ℝ) ^ bits j from one_le_pow₀ (by norm_num)]
  choose out ready err using make
  refine ⟨fun j i => out i j, collectFixed ready, ?_⟩
  intro j z hz hqz i
  have he : ‖c j i - ShortFourier.dilationTable z i‖ ≤ 1 / (2 : ℝ) ^ (bits j + 1) :=
    chirpPairTable_approximates (bits j + 1) (q j) z hz hqz i
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ (c j i) _).trans
    (add_le_add (err i j) he)
  refine hh.trans ?_
  simp only [Star.drop_, one_div, inv_pow, pow_add]
  ring_nf
  norm_num

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseSelection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape selection from a table of generated local coefficients -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry

/-- Read one record from a finite table produced on the setup tapes. The index
may depend on the header. Both the list scan and unary index conversion are
charged to the original regime. -/
theorem selectTable {J X : Type} [Codec X] [Inhabited X] {r : Regime J} {n : J → ℕ}
    (entries : (j : J) → Fin (n j) → X)
    (built : r.Has (fun j ↦ List.ofFn (entries j)))
    (index : (j : J) → Fin (n j)) (known : Figure r (fun j ↦ (index j).val))
    (budget : Dom r.scale n) : r.Has (fun j ↦ entries j (index j)) := by
  have unary : Realizes r (fun j ↦ (index j).val) := known.pay (budget.mono (fun j ↦ (index j).isLt.le))
  have inputs : r.Has (fun j ↦ (List.ofFn (entries j), tally (index j).val)) :=
    Regime.Has.pair built unary
  have result := inputs.ez (Iter.facile (default : X))
  simpa only [Iter.entry] using result

/-- A six-entry Walsh pair table only requires the index in binary. -/
theorem selectSix {J X : Type} [Codec X] [Inhabited X] {r : Regime J}
    (entries : J → Fin 6 → X)
    (built : r.Has (fun j ↦ List.ofFn (entries j)))
    (index : J → Fin 6) (known : Figure r (fun j ↦ (index j).val)) :
    r.Has (fun j ↦ entries j (index j)) := selectTable entries built index known (.const _ 6)

/-- A fixed finite table of signed constants can be fetched with a binary
index. In particular this prepares the six eighth-root exponents of an idle
Walsh pair from its slot number. -/
theorem signedLookup {J : Type} {s : Regime J} {n : ℕ}
    (f : Fin n → ℤ) (index : J → Fin n) (known : Figure s (fun j ↦ (index j).val)) :
    Brief.Signed s (fun j ↦ f (index j)) := by
  let entry (i : Fin n) : Grid.S := (decide (f i < 0), Carry.born (f i).natAbs)
  have ready : s.Has (fun _ ↦ List.ofFn entry) := Regime.fixed _
  refine ⟨_, selectTable (fun _ ↦ entry) ready index known (.const _ n), fun j ↦ ?_⟩
  simp only [entry, Grid.whole, Carry.birthValue]
  by_cases hn : f (index j) < 0
  · simp [hn, Grid.tag, abs_of_neg hn]
  · simp [hn, Grid.tag, abs_of_nonneg (le_of_not_gt hn)]

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-program generation of rational-angle phases

A query contains the requested fractional precision in unary, a signed binary
numerator, and a positive binary denominator. P192's polynomial setup language
computes the reduced residue, approximates the rational angle by its Taylor
program, and writes two rounded binary components. The time bound below is in
the encoded query length, uniformly in all three inputs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable
open IntegerMultiplication Code Bits Grid Strip Staff Carry Dusk Brief Star

/-- An arbitrary signed numerator and positive denominator available on the
setup stacks can be used without any bound on their ratio. -/
theorem computeAngleAt {I : Type} {r : Regime I} (frac width : I → ℕ)
    (hf : Realizes r frac) (hw : Realizes r width)
    (guard : ∀ i, 2 * (2 : ℝ) ^ frac i + 2 < 2 ^ width i)
    (z : I → ℤ) (hz : Signed r z) (m : I → ℕ) (hm : Figure r m) (pos : ∀ i, 0 < m i) :
    ∃ B : (i : I) → Grain (width i), Satisfactory width r B ∧
      ∀ i, ‖meaning (frac i) (width i) (B i) - Fourier.phase (m i) (z i)‖ ≤
        3 * (1 / 2 : ℝ) ^ frac i := by
  let a (i : I) := (z i % (m i : ℤ)).toNat
  have ha : Figure r a := hz.modulo hm pos
  have hrem (i : I) : 0 ≤ z i % (m i : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt (pos i))
  have ha_le (i : I) : a i ≤ m i := by
    have := Int.emod_lt_of_pos (z i) (by exact_mod_cast pos i : 0 < (m i : ℤ))
    dsimp [a]
    omega
  obtain ⟨B, run, hB⟩ := Star.direction frac width hf hw guard ha hm pos ha_le
  refine ⟨B, run, fun i => ?_⟩
  have : NeZero (m i) := ⟨Nat.ne_of_gt (pos i)⟩
  have heq : Fourier.phase (m i) (a i : ℕ) = Fourier.phase (m i) (z i) := by
    apply (Fourier.phase_inj ..).2
    dsimp [a]
    rw [Int.toNat_of_nonneg (hrem i)]
    exact Int.dvd_emod_sub_self
  rw [← heq]
  exact hB i

/-- Two fractional guard bits suffice for any requested precision. -/
theorem computeAngle {I : Type} {r : Regime I} (bits : I → ℕ) (hp : Realizes r bits)
    (z : I → ℤ) (hz : Signed r z) (m : I → ℕ) (hm : Figure r m) (pos : ∀ i, 0 < m i) :
    ∃ B : (i : I) → Grain (bits i + 4), Satisfactory (fun i => bits i + 4) r B ∧
      ∀ i, ‖meaning (bits i + 2) (bits i + 4) (B i) - Fourier.phase (m i) (z i)‖ ≤
        (1 / 2 : ℝ) ^ bits i := by
  have guard (i : I) : 2 * (2 : ℝ) ^ (bits i + 2) + 2 < 2 ^ (bits i + 4) := by
    have : 1 ≤ (2 : ℝ) ^ bits i := one_le_pow₀ (by norm_num)
    rw [pow_add, pow_add]
    norm_num
    linarith
  obtain ⟨B, run, hB⟩ := computeAngleAt (fun i => bits i + 2) (fun i => bits i + 4)
    (hp.plus (.fix 2)) (hp.plus (.fix 4)) guard z hz m hm pos
  refine ⟨B, run, fun i => (hB i).trans ?_⟩
  rw [pow_add]
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ bits i := by positivity
  nlinarith

/-- Enumerating a polynomial-length table of generated signed rational angles
produces the encoded dyadics in index order under the same setup budget. -/
theorem computeAngleTable {I : Type} {r : Regime I} (n : I → ℕ) (hn : Realizes r n)
    (bits : Across n → ℕ) (hp : Realizes (Staff.signal n hn) bits)
    (z : Across n → ℤ) (hz : Signed (Staff.signal n hn) z)
    (m : Across n → ℕ) (hm : Figure (Staff.signal n hn) m) (pos : ∀ q, 0 < m q) :
    ∃ B : (q : Across n) → Grain (bits q + 4),
      r.Has (fun i => List.ofFn (fun j : Fin (n i) => mark (B ⟨i, j⟩))) ∧
        ∀ q, ‖meaning (bits q + 2) (bits q + 4) (B q) - Fourier.phase (m q) (z q)‖ ≤
          (1 / 2 : ℝ) ^ bits q := by
  obtain ⟨B, run, accuracy⟩ := computeAngle bits hp z hz m hm pos
  exact ⟨B, harvest n hn (fun i j => mark (B ⟨i, j⟩)) run, accuracy⟩

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionScaledChirp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the scaled chirp multiplier as a rational pair

The scalar compression factor is the imaginary part of the primitive root of
order 516. The normalized Bluestein sum and this one fixed-angle root can
both be passed as finite dyadic records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Strip Staff Carry Dusk Brief

theorem grainRat_value (p : ℕ) {w : ℕ} (x : Grain w) :
    toComplex (grainRat p x) = meaning p w x := by
  have h : (2 : ℂ) ^ p = (((2 : ℝ)^p : ℝ) : ℂ) := by push_cast; rfl
  rw [meaning, h]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]; simp [grainRat, toComplex, toC]
  · rw [Complex.div_ofReal_im]; simp [grainRat, toComplex, toC]

theorem grainRat_realized {J : Type} {s : Regime J} {p w : J → ℕ} (P : Realizes s p)
    (x : (i : J) → Grain (w i)) (built : s.Has (fun i ↦ mark (x i))) :
    PairRealized s (fun i ↦ grainRat (p i) (x i)) := by
  let c (i : J) := Grid.disp (mark (x i))
  have C : s.Has c := built.ez Grid.disp_easy
  have re : Signed s (fun i ↦ (aspect (x i)).re) :=
    ⟨fun i ↦ (c i).1, C.ez Easy.fst, fun i ↦ congrArg QuadraticAlgebra.re (pullG (x i))⟩
  have im : Signed s (fun i ↦ (aspect (x i)).im) :=
    ⟨fun i ↦ (c i).2, C.ez Easy.snd, fun i ↦ congrArg QuadraticAlgebra.im (pullG (x i))⟩
  have ratio (f : J → ℤ) (hf : Signed s f) :
      RatRealized s (fun i ↦ (f i : ℚ) / 2 ^ p i) := by
    apply RatRealized.positiveDiv _ (RatRealized.powTwo p P) (fun _ ↦ by positivity)
    simpa only [RatRealized, Rat.cast_intCast] using Blot.integer hf
  exact ⟨ratio _ re, ratio _ im⟩

theorem phase516_im : (Fourier.phase 516 1).im = Real.sin (Real.pi / 258) := by
  unfold Fourier.phase Fourier.cis
  rw [Complex.exp_ofReal_mul_I_im]
  congr 1
  push_cast
  ring

theorem scaleByImaginary_realized {J : Type} {s : Regime J} {x y : J → ℚ × ℚ}
    (hx : PairRealized s x) (hy : PairRealized s y) :
    PairRealized s (fun j ↦ scaleByImaginary (x j) (y j)) :=
  ⟨RatRealized.mul hx.2 hy.1, RatRealized.mul hx.2 hy.2⟩

private theorem scaleByImaginary_value (x y : ℚ × ℚ) :
    toComplex (scaleByImaginary x y) = (((x.2 : ℝ) : ℂ)) * toComplex y := by
  apply Complex.ext <;> simp [toComplex, scaleByImaginary, Complex.mul_re, Complex.mul_im]

/-- Six guard bits absorb both errors, even for the largest bounded
Bluestein multiplier. -/
theorem scaleByImaginary_error (target : ℕ) (root coeff : ℚ × ℚ) (coeffExact : ℂ)
    (hCoeffNorm : ‖coeffExact‖ ≤ 40)
    (hcoeff : ‖toComplex coeff - coeffExact‖ ≤ 1 / (2 : ℝ) ^ (target + 6))
    (hroot : ‖toComplex root - Fourier.phase 516 1‖ ≤ 1 / (2 : ℝ) ^ (target + 6)) :
    ‖toComplex (scaleByImaginary root coeff) - Real.sin (Real.pi / 258) • coeffExact‖ ≤
      1 / (2 : ℝ) ^ target := by
  let σ := Real.sin (Real.pi / 258)
  let σ' : ℝ := root.2
  let u := 1 / (2 : ℝ) ^ (target + 6)
  have hu : u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hσ : |σ' - σ| ≤ u := by
    have h := (Complex.abs_im_le_norm (toComplex root - Fourier.phase 516 1)).trans hroot
    simpa only [Complex.sub_im, phase516_im, toComplex, σ, σ', u] using h
  have hσ' : |σ'| ≤ 2 := by
    have h := abs_add_le (σ' - σ) σ
    rw [sub_add_cancel] at h
    linarith [Real.abs_sin_le_one (Real.pi / 258)]
  rw [scaleByImaginary_value, Complex.real_smul]
  change ‖(σ' : ℂ) * toComplex coeff - (σ : ℂ) * coeffExact‖ ≤ _
  calc
    _ = ‖(σ' : ℂ) * (toComplex coeff - coeffExact) + ((σ' - σ : ℝ) : ℂ) * coeffExact‖ := by
      congr 1; push_cast <;> ring
    _ ≤ ‖(σ' : ℂ) * (toComplex coeff - coeffExact)‖ + ‖((σ' - σ : ℝ) : ℂ) * coeffExact‖ := norm_add_le _ _
    _ ≤ 2 * u + u * 40 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul hσ' hcoeff (norm_nonneg _) (by norm_num))
        (mul_le_mul hσ hCoeffNorm (norm_nonneg _) (by dsimp [u] <;> positivity))
    _ ≤ _ := by
      unfold u
      rw [pow_add]
      field_simp
      norm_num

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDilation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the six dilation coefficients of a padded chirp

The setup stack receives a finite word for the normalized Bluestein sum,
generates the fixed order-516 root for the amplitude scale, and computes the
six coefficients of the actual bounded dilation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Strip Staff Carry Dusk Brief Star ShortFourier

/-- Prepare a three-Walsh factorization of the true calibrated multiplier,
starting from the computed Bluestein word at this frequency. -/
theorem prepareDilationFromMultiplier {J : Type} {s : Regime J} {a r p w bits : J → ℕ}
    (ξ : (j : J) → Fin (r j)) (ha : ∀ j, 0 < a j)
    (hp : Realizes s p) (hb : Realizes s bits)
    (b : (j : J) → Grain (w j)) (computed : s.Has (fun j ↦ mark (b j)))
    (happrox : ∀ j, ‖meaning (p j) (w j) (b j) -
      Chirp.bluesteinMultiplier (a j) ((ξ j).val / (r j : ℝ))‖ ≤ 1 / (2 : ℝ) ^ (bits j + 17)) :
    ∃ v : (j : J) → Fin 6 → Grain (bits j + 5),
      s.Has (fun j ↦ List.ofFn fun i ↦ mark (v j i)) ∧
      ∀ j i, ‖meaning (bits j + 2) (bits j + 5) (v j i) -
        dilationTable (calibratedMultiplier (a j) (r j) (ξ j)) i‖ ≤ 1 / (2 : ℝ) ^ bits j := by
  let work j := bits j + 17
  have hw : Realizes s work := hb.plus (.fix 17)
  obtain ⟨rt, hrt, er⟩ := computeAngle work hw (fun _ ↦ 1) (.fixed 1)
    (fun _ ↦ 516) (.natural 516) (fun _ ↦ by decide)
  let input j := scaleByImaginary (grainRat (work j + 2) (rt j)) (grainRat (p j) (b j))
  have hinput : PairRealized s input := scaleByImaginary_realized
    (grainRat_realized (hw.plus (.fix 2)) rt hrt) (grainRat_realized hp b computed)
  have approx j : ‖toComplex (input j) - calibratedMultiplier (a j) (r j) (ξ j)‖ ≤
      1 / (2 : ℝ) ^ (bits j + 11) := by
    apply scaleByImaginary_error
    · apply Chirp.bluesteinMultiplier_bound (ha j)
    · rw [grainRat_value]
      exact happrox j
    · rw [grainRat_value]
      simpa [work, one_div, inv_pow] using er j
  obtain ⟨out, build, close⟩ := computePairTableAt bits hb input hinput
    (fun j ↦ ⟨_, (calibratedMultiplier_lt_half (ha j) (ξ j)).le, approx j⟩)
  exact ⟨out, build, fun j ↦ close j _ (calibratedMultiplier_lt_half (ha j) (ξ j)).le (approx j)⟩

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordAdjoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boolean-controlled conjugation of a fixed-point phase record

P192 uses the odd modulus `2^(w+1)-1` for each component. The signed lift
is symmetric, including the two extreme representable values. Consequently
conjugation can keep the existing width and introduces no rounding error.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Dusk Grid Star Strip
open ComplexConjugate

private theorem lift_neg {w : ℕ} (x : day w) : Grid.lift (-x) = -Grid.lift x := by
  have h : abs (-Grid.lift x) < (2 : ℤ)^w := by simpa only [abs_neg] using lift_limit x
  simpa only [Int.cast_neg, lift_congr] using send_lift h

/-- The stored record represents the conjugate even at the extreme signed
values of either word. -/
theorem meaning_adjointGrain (p w : ℕ) (b : Bool) (x : Grain w) :
    meaning p w (adjointGrain b x) = adjointValue b (meaning p w x) := by
  cases b with
  | false => rfl
  | true =>
    simp [adjointGrain, adjointValue, meaning, aspect, toC, lift_neg, map_ofNat]

/-- Concrete fixed program on two encoded words and an orientation bit. -/
theorem adjointWord_easy : Easy adjointWord := by
  unfold adjointWord
  exact Grid.easy_bool _ _ _ Easy.fst (by have := shade_easy; fun_prop) Easy.snd

theorem adjointWord_mark {w : ℕ} (b : Bool) (x : Grain w) :
    adjointWord (b, mark x) = mark (adjointGrain b x) := by
  cases b <;> simp [adjointWord, adjointGrain, mark, shaded]

/-- Apply conjugation to any previously computed record, using the supplied
orientation flag on the setup stacks. -/
theorem computeAdjoint {I : Type} {s : Regime I} {b : I → Bool} {w : I → ℕ}
    {B : (i : I) → Grain (w i)} (hb : s.Has b) (hB : Satisfactory w s B) :
    Satisfactory w s (fun i => adjointGrain (b i) (B i)) := by
  have h : s.Has (fun i => (b i, mark (B i))) := hb.pair hB
  have t := Regime.Has.ez (f := adjointWord) h adjointWord_easy
  simpa only [Function.comp_def, adjointWord_mark] using t

/-- A uniform error estimate for forward entries also applies to the
conjugated entries, with exactly the same error constant. -/
theorem adjoint_error (p w : ℕ) (b : Bool) (x : Grain w) (z : ℂ) :
    ‖meaning p w (adjointGrain b x) - adjointValue b z‖ = ‖meaning p w x - z‖ := by
  rw [meaning_adjointGrain]
  cases b with
  | false => rfl
  | true => simp [adjointValue, ← map_sub]

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPreparedPhase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common output format for polynomial-time local phase setup -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Dusk Strip Staff Brief Star Carry

variable {J : Type} {s : Regime J} {bits : J → ℕ} {z : J → ℂ}

/-- Re-encode a represented phase at the required working precision and width.
The output scaling and signed truncation run in the setup language. -/
theorem reencodePhase {p w goalP goalW : J → ℕ}
    (P : Realizes s p) (P' : Realizes s goalP) (W' : Realizes s goalW)
    (hp : ∀ j, bits j + 2 ≤ goalP j) (hw : ∀ j, goalP j + 3 ≤ goalW j)
    (input : (j : J) → Grain (w j)) (built : s.Has (fun j ↦ mark (input j)))
    (hz : ∀ j, ‖z j‖ = 1)
    (herr : ∀ j, ‖meaning (p j) (w j) (input j) - z j‖ ≤ 1 / (2 : ℝ) ^ (bits j + 1)) :
    ∃ output : (j : J) → Grain (goalW j), s.Has (fun j ↦ mark (output j)) ∧
      ∀ j, ‖meaning (goalP j) (goalW j) (output j) - z j‖ ≤ 1 / (2 : ℝ) ^ bits j := by
  let value j := meaning (p j) (w j) (input j)
  have hc : Curve s value := by
    have hr := grainRat_realized P input built
    have hreal : Curve s (fun j ↦ toComplex (grainRat (p j) (input j))) := hr
    simpa only [grainRat_value] using hreal
  have bound j : ‖value j‖ ≤ 2 := by
    have h := norm_add_le (value j - z j) (z j)
    rw [sub_add_cancel, hz] at h
    have h1 : 1 / (2 : ℝ) ^ (bits j + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    linarith [show ‖value j - z j‖ ≤ _ from herr j]
  obtain ⟨out, ready, err⟩ := Star.stroke value goalP goalW P' W' hc (fun j ↦ by
    have ha : 1 ≤ (2 : ℝ) ^ goalP j := one_le_pow₀ (by norm_num)
    have hc := mul_le_mul_of_nonneg_right (bound j) (ha.trans' (by norm_num : (0:ℝ) ≤ 1))
    have hw' : (2 : ℝ) ^ (goalP j + 3) ≤ 2 ^ goalW j :=
      pow_le_pow_right₀ (by norm_num) (hw j)
    rw [pow_add] at hw'
    norm_num at hw'
    nlinarith)
  refine ⟨out, ready, fun j ↦ ?_⟩
  have small := Star.drop_le (hp j)
  have hsum := (norm_sub_le_norm_sub_add_norm_sub _ (value j) _).trans
    (add_le_add (err j) (herr j))
  refine hsum.trans ?_
  calc _ ≤ 2 * Star.drop_ (bits j + 2) + 1 / (2 : ℝ) ^ (bits j + 1) := by gcongr
       _ = _ := by simp only [Star.drop_, one_div, inv_pow, pow_add] <;> ring

/-- Normalize an already generated coefficient to the common phase record. -/
theorem Prepared.ofGrain {p w : J → ℕ} (P : Realizes s p) (B : Realizes s bits)
    (input : (j : J) → Grain (w j)) (built : s.Has (fun j ↦ mark (input j)))
    (hz : ∀ j, ‖z j‖ = 1)
    (herr : ∀ j, ‖meaning (p j) (w j) (input j) - z j‖ ≤ 1 / (2 : ℝ) ^ (bits j + 1)) :
    Prepared s bits z := reencodePhase P (B.plus (.fix 2)) (B.plus (.fix 5))
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) input built hz herr

/-- Roots of unity with an arbitrary signed numerator and positive binary
denominator, written immediately in the common record format. -/
theorem Prepared.root (B : Realizes s bits) {numer : J → ℤ} {denom : J → ℕ}
    (N : Signed s numer) (D : Figure s denom) (pos : ∀ j, 0 < denom j) :
    Prepared s bits (fun j ↦ Fourier.phase (denom j) (numer j)) := by
  obtain ⟨out,ready,err⟩ := computeAngleAt (fun j ↦ bits j + 2) (fun j ↦ bits j + 5)
    (B.plus (.fix 2)) (B.plus (.fix 5)) (fun j ↦ by
      rw [pow_add, pow_add]; norm_num
      linarith [show 1 ≤ (2 : ℝ) ^ bits j from one_le_pow₀ (by norm_num)])
    numer N denom D pos
  refine ⟨out, ready, fun j ↦ (err j).trans ?_⟩
  simp only [one_div, inv_pow, pow_add]
  norm_num
  nlinarith [inv_nonneg.mpr (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (bits j))]

theorem Prepared.adjoint {flag : J → Bool} (F : s.Has flag) (h : Prepared s bits z) :
    Prepared s bits (fun j ↦ adjointValue (flag j) (z j)) := by
  obtain ⟨v, h, err⟩ := h
  exact ⟨_, computeAdjoint F h, fun j ↦ (adjoint_error _ _ _ _ _).le.trans (err j)⟩

/-- Dispatch a finite tag by a branch evaluated from the setup header. -/
theorem Prepared.branch {flag : J → Bool} {x y : J → ℂ} (F : s.Has flag)
    (hx : Prepared s bits x) (hy : Prepared s bits y) :
    Prepared s bits (fun j ↦ bif flag j then x j else y j) := by
  obtain ⟨A, hA, eA⟩ := hx
  obtain ⟨B, hB, eB⟩ := hy
  refine ⟨fun j ↦ bif flag j then A j else B j, ?_, ?_⟩
  · have pair := F.pair (hA.pair hB)
    let choose (x : Bool × Dusk.Pair × Dusk.Pair) := bif x.1 then x.2.1 else x.2.2
    have hchoose : Easy choose := Grid.easy_bool _ _ _ Easy.fst (by fun_prop) (by fun_prop)
    have res := pair.ez hchoose
    have eqn j : choose (flag j, mark (A j), mark (B j)) =
        mark (bif flag j then A j else B j) := by cases h : flag j <;> rfl
    simpa only [Function.comp_def, eqn] using res
  · intro j
    cases h : flag j
    · simpa [h] using eB j
    · simpa [h] using eA j

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpRoots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fourier.wrap_phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer root addresses of the two chirp coefficient tables

The angle reductions use Euclidean remainders so every root index is valid
even for the negative indices in the zero-extended convolution kernel.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication.Fourier Finset ComplexConjugate

theorem residue_lt {d : ℕ} (hd : 0 < d) (x : ℤ) : residue d x < d := by
  have hpos : (0 : ℤ) < d := by exact_mod_cast hd
  have hn := Int.emod_nonneg x hpos.ne'
  have hl := Int.emod_lt_of_pos x hpos
  unfold residue
  omega

theorem phase_residue {d : ℕ} (hd : 0 < d) (x : ℤ) :
    phase d (residue d x : ℤ) = phase d x := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [phase_inj, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd.ne'))]
  refine ⟨-(x / (d : ℤ)), ?_⟩
  rw [Int.emod_def]
  ring

theorem bluesteinIndex_lt {a r : ℕ} (ha : 0 < a) (hr : 0 < r) (ξ : ℕ) (h : ℤ) :
    bluesteinIndex a r ξ h < 2*a*r := residue_lt (by positivity) _

theorem spectrumIndex_lt {a : ℕ} (ha : 0 < a) (ξ h : ℕ) :
    spectrumIndex a ξ h < 2*a := residue_lt (by positivity) _

private theorem chirp_phase_cis (t : ℝ) : Chirp.phase t = cis t := by
  unfold Chirp.phase cis
  push_cast
  congr 1
  ring

theorem short_phase_cis (t : ℝ) : ShortFourier.phase t = cis t := by
  unfold ShortFourier.phase cis
  push_cast
  congr 1
  ring

/-- The `2a-1` samples in the Bluestein multiplier use roots of a single
order `2ar`, independently of the signs of their integer displacements. -/
theorem bluestein_ordered_sum {a r : ℕ} (ha : 0 < a) (hr : 0 < r) (ξ : ℕ) :
    Chirp.bluesteinMultiplier a ((ξ : ℝ) / r) =
      (Real.sqrt a : ℂ)⁻¹ * ∑ h ∈ Ioo (-(a : ℤ)) (a : ℤ),
        phase (2*a*r) (bluesteinIndex a r ξ h : ℤ) := by
  unfold Chirp.bluesteinMultiplier
  congr 1
  apply sum_congr rfl
  intro h _
  rw [bluesteinIndex, phase_residue (by positivity), chirp_phase_cis, phase]
  congr 1
  push_cast
  field_simp

/-- The `a` samples of the spectral phase diagonal use roots of order `2a`.
The index includes the linear parity term of the periodic chirp. -/
theorem spectrum_ordered_sum {a : ℕ} [NeZero a] (j : Fin a) :
    ShortFourier.chirpSpectrum a j =
      (Real.sqrt a : ℂ)⁻¹ * ∑ h : Fin a, phase (2*a) (spectrumIndex a j.val h.val : ℤ) := by
  have ha := NeZero.pos a
  rw [ShortFourier.chirpSpectrum, ShortFourier.circulantSpectrum, mul_sum]
  apply sum_congr rfl
  intro h _
  rw [ShortFourier.chirpKernel, mul_assoc, ShortFourier.chirp, ShortFourier.phase_conj,
    short_phase_cis, short_phase_cis, ← cis_neg, ← cis_add,
    spectrumIndex, phase_residue (by positivity), phase]
  congr 2
  unfold ShortFourier.chirpAngle
  push_cast [-Int.natCast_mod]
  field_simp
  have hm : (((a : ℤ) % 2 : ℤ) : ℝ) = ((a % 2 : ℕ) : ℝ) := by
    change (((a % 2 : ℕ) : ℤ) : ℝ) = _
    exact Int.cast_natCast _
  rw [hm]
  ring


/-- Enumerating a chirp row left to right uses unsigned loop indices. -/
theorem bluestein_fin_sum {a r : ℕ} (ha : 0 < a) (hr : 0 < r) (ξ : ℕ) :
    Chirp.bluesteinMultiplier a ((ξ : ℝ) / r) = (Real.sqrt a : ℂ)⁻¹ *
      ∑ k : Fin (2*a-1), phase (2*a*r) (bluesteinIndex a r ξ ((k.val : ℤ) + 1 - a) : ℤ) := by
  rw [bluestein_ordered_sum ha hr]
  congr 1
  symm
  apply sum_bij (fun (k : Fin (2*a-1)) _ => (k.val : ℤ) + 1 - a)
  · intro k _
    simp only [mem_Ioo]
    have := k.isLt
    omega
  · intro i _ j _ h
    apply Fin.ext
    omega
  · intro h hh
    simp only [mem_Ioo] at hh
    refine ⟨⟨(h + a - 1).toNat, by omega⟩, mem_univ _, ?_⟩
    simp only
    omega
  · intros
    rfl

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpIndexWords
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing complete rows of chirp-root words

Each row is constructed by the fixed-tape setup operations of P192, including
signed multiplication, Euclidean reduction and generation of complex roots
at the requested precision. The Bluestein loop traverses its displacements
from `1-a` to `a-1`; the spectrum loop traverses the occupied fiber.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication
open Code Strip Staff Carry Brief
open Dusk Grid

variable {J : Type} {s : Regime J}

theorem bluesteinIndex_figure {a r ξ : J → ℕ} {h : J → ℤ}
    (A : Figure s a) (R : Figure s r) (F : Figure s ξ) (H : Signed s h)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) :
    Figure s (fun i => bluesteinIndex (a i) (r i) (ξ i) (h i)) := by
  let den := (((Figure.natural (r := s) 2).multiplied A).multiplied R)
  have left := ((H.multiplying H).negative.multiplying (Signed.up R))
  have right := (((Signed.fixed 2).multiplying (Signed.up A)).multiplying (Signed.up F)).multiplying H
  simpa only [bluesteinIndex, residue, pow_two] using
    (left.adding right).modulo den (fun i => by positivity [ha i, hr i])

theorem spectrumIndex_figure {a ξ h : J → ℕ}
    (A : Figure s a) (F : Figure s ξ) (H : Figure s h) (ha : ∀ i, 0 < a i) :
    Figure s (fun i => spectrumIndex (a i) (ξ i) (h i)) := by
  let den := (Figure.natural (r := s) 2).multiplied A
  have first := ((Signed.fixed 2).multiplying (Signed.up F)).multiplying (Signed.up H)
  have sq := (Signed.up H).multiplying (Signed.up H)
  have last := (Signed.up (A.modded (Figure.natural 2))).multiplying (Signed.up H)
  simpa only [spectrumIndex, residue, pow_two] using
    ((first.subtraction sq).subtraction last).modulo den (fun i => by positivity [ha i])

private theorem figure_landing {m u : J → ℕ} (M : Realizes s m) (U : Figure s u) :
    Figure (_root_.OAI.Computability.IntegerMultiplication.Staff.signal m M) (u ∘ at_ m) := by
  obtain ⟨x, hx, he⟩ := U
  exact ⟨x ∘ at_ m, sendRoof m M _ hx, fun i => he i.1⟩

/-- All fixed-precision complex phase words needed for one zero-extended
Bluestein multiplier. `Has` supplies a single P192 polynomial-time setup
program for the whole list in its loop order. -/
theorem bluesteinRows {a r ξ frac w : J → ℕ}
    (A : Realizes s a) (R : Figure s r) (F : Figure s ξ)
    (P : Realizes s frac) (W : Realizes s w)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (guard : ∀ i, (2:ℝ)*2^(frac i)+2 < 2^(w i)) :
    ∃ B : (i : J) → Fin (2*a i-1) → Grain (w i),
      s.Has (fun i => List.ofFn (fun j => mark (B i j))) ∧
      ∀ i j, ‖meaning (frac i) (w i) (B i j) -
        Fourier.phase (2*a i*r i) (bluesteinIndex (a i) (r i) (ξ i) ((j.val : ℤ)+1-a i) : ℤ)‖
          ≤ 3 * Star.drop_ (frac i) := by
  let m i := 2*a i-1
  have M : Realizes s m := ((Realizes.fix 2).times A).minused (.fix 1)
  let E := _root_.OAI.Computability.IntegerMultiplication.Staff.signal m M
  have A' := figure_landing M (Figure.of_spoken A)
  have R' := figure_landing M R
  have F' := figure_landing M F
  have signedH : Signed E (fun t : Across m => (t.2.val : ℤ) + 1 - a t.1) :=
    (((Signed.up (Figure.of_spoken (floor_ m M))).adding (.fixed 1)).subtraction (Signed.up A'))
  have hidx := bluesteinIndex_figure A' R' F' signedH (fun t => ha t.1) (fun t => hr t.1)
  have hden := ((Figure.natural (r := E) 2).multiplied A').multiplied R'
  obtain ⟨v, built, approx⟩ := Star.direction (frac ∘ at_ m) (w ∘ at_ m)
    (landing m M _ P) (landing m M _ W) (fun t => guard t.1) hidx hden
    (fun t => by positivity [ha t.1, hr t.1])
    (fun t => (bluesteinIndex_lt (ha t.1) (hr t.1) _ _).le)
  exact ⟨fun i j => v ⟨i,j⟩, harvest m M (fun i j => mark (v ⟨i,j⟩)) built,
    fun i j => approx ⟨i,j⟩⟩

/-- All phase words needed by the spectral diagonal at one frequency. -/
theorem spectrumRows {a ξ frac w : J → ℕ}
    (A : Realizes s a) (F : Figure s ξ) (P : Realizes s frac) (W : Realizes s w)
    (ha : ∀ i, 0 < a i) (guard : ∀ i, (2:ℝ)*2^(frac i)+2 < 2^(w i)) :
    ∃ B : (i : J) → Fin (a i) → Grain (w i),
      s.Has (fun i => List.ofFn (fun j => mark (B i j))) ∧
      ∀ i j, ‖meaning (frac i) (w i) (B i j) -
        Fourier.phase (2*a i) (spectrumIndex (a i) (ξ i) j.val : ℤ)‖
          ≤ 3 * Star.drop_ (frac i) := by
  have A' := figure_landing A (Figure.of_spoken A)
  have F' := figure_landing A F
  have H := Figure.of_spoken (floor_ a A)
  have hidx := spectrumIndex_figure A' F' H (fun t => ha t.1)
  have hden := (Figure.natural (r := _root_.OAI.Computability.IntegerMultiplication.Staff.signal a A) 2).multiplied A'
  obtain ⟨v, built, approx⟩ := Star.direction (frac ∘ at_ a) (w ∘ at_ a)
    (landing a A _ P) (landing a A _ W) (fun t => guard t.1) hidx hden
    (fun t => by positivity [ha t.1])
    (fun t => (spectrumIndex_lt (ha t.1) _ _).le)
  exact ⟨fun i j => v ⟨i,j⟩, harvest a A (fun i j => mark (v ⟨i,j⟩)) built,
    fun i j => approx ⟨i,j⟩⟩

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpAccumulator
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing scaled sums of quantized roots

The chirp table setup uses one common dyadic denominator for the root records.
The numerator of their sum is formed exactly on signed binary words. Multiplying
both components by the integer numerator of the reciprocal square root leaves
all rounding until the output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- A polynomial-time stack program for the encoded sum and subsequent scale. -/
theorem scaledRootWords_poly : Poly scaledRootWords := by
  have decode := Grid.disp_easy.poly
  have hf : Poly (Prod.fst : Grid.Coef → Grid.S) := Easy.fst.poly
  have hs : Poly (Prod.snd : Grid.Coef → Grid.S) := Easy.snd.poly
  unfold scaledRootWords
  fun_prop

private theorem sum_of_decoded (xs : List Grid.Coef) :
    ((xs.map Grid.content).sum).re = ((xs.map Prod.fst).map Grid.whole).sum ∧
    ((xs.map Grid.content).sum).im = ((xs.map Prod.snd).map Grid.whole).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Grid.content, ih] at *

/-- Exact Gaussian integer numerator of the scaled row, for any list of marked
input grains, including the empty list. -/
theorem scaledRootWords_content {w : ℕ} (s : Word) (rows : List (Dusk.Grain w)) :
    Grid.content (scaledRootWords (s, rows.map Dusk.mark)) =
      (_root_.OAI.Computability.IntegerMultiplication.Bits.value s : Grid.Cell) * (rows.map Grid.aspect).sum := by
  let xs := (rows.map Dusk.mark).map Grid.disp
  have h : xs.map Grid.content = rows.map Grid.aspect := by
    simp [xs, List.map_map, Function.comp_def, Grid.pullG]
  obtain ⟨hr, hi⟩ := sum_of_decoded xs
  rw [h] at hr hi
  apply QuadraticAlgebra.ext
  · change Grid.whole (Brief.times (Brief.register s, Brief.wave (xs.map Prod.fst))) = _
    simp [Brief.regV, Brief.waveV, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, hr]
  · change Grid.whole (Brief.times (Brief.register s, Brief.wave (xs.map Prod.snd))) = _
    simp [Brief.regV, Brief.waveV, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, hi]

/-- After interpreting the root records with `p` fractional bits and the
scalar with `q` fractional bits, the encoded numerator needs `p + q`
fractional bits and represents the exact scaled complex sum. -/
theorem scaledRootWords_meaning {w : ℕ} (p q : ℕ) (s : Word) (rows : List (Dusk.Grain w)) :
    Grid.toC (Grid.content (scaledRootWords (s, rows.map Dusk.mark))) / (2 : ℂ)^(p+q) =
      ((_root_.OAI.Computability.IntegerMultiplication.Bits.value s : ℂ) / 2^q) * (rows.map (Grid.meaning p w)).sum := by
  rw [scaledRootWords_content, map_mul, map_natCast, map_list_sum]
  have hs : (rows.map (Grid.meaning p w)).sum = (List.map (fun x => Grid.toC (Grid.aspect x)) rows).sum / 2^p := by
    induction rows with
    | nil => simp
    | cons a l ih => simp [ih, Grid.meaning, add_div]
  rw [hs, List.map_map, pow_add]
  simp only [Function.comp_def]
  ring

theorem shiftedRootWords_poly : Poly shiftedRootWords :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose scaledRootWords_poly)).compose Grid.rest_easy.poly

/-- Truncation by `q` bits leaves the computed sum on the original root grid,
with absolute complex error bounded by two units in its last place. -/
theorem shiftedRootWords_error {w : ℕ} (p q : ℕ) (s : Word) (rows : List (Dusk.Grain w)) :
    ‖Grid.toC (Grid.content (shiftedRootWords (tally q, s, rows.map Dusk.mark))) / (2 : ℂ)^p -
      ((_root_.OAI.Computability.IntegerMultiplication.Bits.value s : ℂ) / 2^q) * (rows.map (Grid.meaning p w)).sum‖ ≤ (2 : ℝ) / 2^p := by
  rw [← scaledRootWords_meaning, shiftedRootWords, Grid.rest_r, pow_add, mul_comm ((2 : ℂ)^p),
    ← div_div, ← sub_div, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right (Grid.embedded ..) (by positivity)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fourier.wrap_phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guard bits for the normalized chirp sums

Each Bluestein multiplier and each restoration diagonal entry is one normalized
sum of at most `2 * a` phases. The integer accumulator adds the real and
imaginary numerators exactly before multiplying by one integer approximation
to the inverse square root. The error accounts for both input approximations
and a final rounding to the working grid.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open Finset

/-- Error of a finite sum when each input phase is accurate to three units in
the last place, as supplied by `Star.direction`. -/
private theorem sum_error {ι : Type*} (s : Finset ι) (v f : ι → ℂ) (u : ℝ)
    (hv : ∀ i ∈ s, ‖v i - f i‖ ≤ 3*u) :
    ‖(∑ i ∈ s, v i) - ∑ i ∈ s, f i‖ ≤ s.card * (3*u) := by
  rw [← Finset.sum_sub_distrib]
  simpa using norm_sum_le_of_le s (fun i hi => hv i hi)

private theorem sum_norm {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ = 1) :
    ‖∑ i ∈ s, f i‖ ≤ s.card := by
  simpa using norm_sum_le_of_le s (fun i hi => (hf i hi).le)

/-- Guarded error budget for the two normalized short-transform tables.
`stored` is the accumulated output after a possible final rounding. -/
theorem normalized_sum_guarded {ι : Type*} (s : Finset ι) (ideal represented : ι → ℂ)
    (a target : ℕ) (ha : 0 < a) (hcard : s.card ≤ 2*a) (q : ℝ) (stored : ℂ)
    (hunit : ∀ i ∈ s, ‖ideal i‖ = 1)
    (hphase : ∀ i ∈ s, ‖represented i - ideal i‖ ≤ 3 / (2 : ℝ) ^ sumPrecision a target)
    (hscale : |q - (Real.sqrt a)⁻¹| ≤ 1 / (2 : ℝ) ^ sumPrecision a target)
    (hfinal : ‖stored - (q : ℂ) * ∑ i ∈ s, represented i‖ ≤ 2 / (2 : ℝ) ^ sumPrecision a target) :
    ‖stored - (Real.sqrt a : ℂ)⁻¹ * ∑ i ∈ s, ideal i‖ ≤ 1 / (2 : ℝ) ^ target := by
  let u := 1 / (2 : ℝ) ^ sumPrecision a target
  have hu : 0 ≤ u := by dsimp [u] <;> positivity
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hs1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
  have hs0 : 0 ≤ (Real.sqrt a)⁻¹ := by positivity
  have hs : (Real.sqrt a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hq : ‖(q : ℂ)‖ ≤ 2 := by
    have e : |q - (Real.sqrt a)⁻¹| ≤ u := hscale
    rw [abs_le] at e
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hq' : ‖(q : ℂ) - (Real.sqrt a : ℂ)⁻¹‖ ≤ u := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hscale
  have hsum := sum_error s represented ideal u (fun i hi => by
    simpa [u, div_eq_mul_inv] using hphase i hi)
  have hf := sum_norm s ideal hunit
  have hn := (norm_sub_le_norm_sub_add_norm_sub stored
    ((q : ℂ) * ∑ i ∈ s, represented i) ((Real.sqrt a : ℂ)⁻¹ * ∑ i ∈ s, ideal i))
  have hm : (q : ℂ) * (∑ i ∈ s, represented i) - (Real.sqrt a : ℂ)⁻¹ * (∑ i ∈ s, ideal i) =
      q * ((∑ i ∈ s, represented i) - (∑ i ∈ s, ideal i)) +
      ((q : ℂ) - (Real.sqrt a : ℂ)⁻¹) * ∑ i ∈ s, ideal i := by ring
  rw [hm] at hn
  have hcost : ‖stored - (Real.sqrt a : ℂ)⁻¹ * ∑ i ∈ s, ideal i‖ ≤ (2 + 7*(s.card:ℝ))*u := by
    refine hn.trans ?_
    apply (add_le_add_right (norm_add_le _ _) _).trans
    rw [norm_mul, norm_mul]
    have hfinal' : ‖stored - (q : ℂ) * ∑ i ∈ s, represented i‖ ≤ 2*u := by
      simpa [u, div_eq_mul_inv] using hfinal
    nlinarith [mul_le_mul hq hsum (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_mul hq' hf (norm_nonneg _) hu]
  apply hcost.trans
  have hclog : (a : ℝ) ≤ (2:ℝ) ^ Nat.clog 2 a := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a
  have hc : (s.card : ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hcard
  dsimp [u, sumPrecision]
  rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    pow_add, pow_add]
  nlinarith [mul_le_mul_of_nonneg_right
    (show (2:ℝ) + 7*s.card ≤ 2 ^ Nat.clog 2 a * 32 by linarith) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) target)]

/-- Specialization to a row of the zero-extended Bluestein chirp. The coefficient
errors on the input side are exactly those returned by `Star.direction`. -/
theorem bluestein_guarded {a r : ℕ} (ha : 0 < a) (hr : 0 < r) (ξ target : ℕ)
    (represented : Fin (2*a-1) → ℂ) (q : ℝ) (stored : ℂ)
    (hphase : ∀ i, ‖represented i - IntegerMultiplication.Fourier.phase (2*a*r)
        (bluesteinIndex a r ξ (displacement a i) : ℤ)‖ ≤ 3 / (2:ℝ)^sumPrecision a target)
    (hscale : |q - (Real.sqrt a)⁻¹| ≤ 1 / (2 : ℝ) ^ sumPrecision a target)
    (hfinal : ‖stored - (q:ℂ) * ∑ i, represented i‖ ≤ 2 / (2 : ℝ) ^ sumPrecision a target) :
    ‖stored - Chirp.bluesteinMultiplier a ((ξ : ℝ) / r)‖ ≤ 1 / (2:ℝ)^target := by
  rw [bluestein_fin_sum ha hr]
  exact normalized_sum_guarded _ _ _ a target ha (by simp) _ _
    (fun _ _ => IntegerMultiplication.Fourier.phase_norm _ _) (fun i _ => hphase i) hscale hfinal

/-- Specialization to a row of the restoration diagonal, including the parity
correction at odd transform lengths. -/
theorem spectrum_guarded {a : ℕ} [NeZero a] (ξ : Fin a) (target : ℕ)
    (represented : Fin a → ℂ) (q : ℝ) (stored : ℂ)
    (hphase : ∀ i, ‖represented i - IntegerMultiplication.Fourier.phase (2*a)
        (spectrumIndex a ξ.val i.val : ℤ)‖ ≤ 3 / (2:ℝ)^sumPrecision a target)
    (hscale : |q - (Real.sqrt a)⁻¹| ≤ 1 / (2 : ℝ) ^ sumPrecision a target)
    (hfinal : ‖stored - (q:ℂ) * ∑ i, represented i‖ ≤ 2 / (2 : ℝ) ^ sumPrecision a target) :
    ‖stored - ShortFourier.chirpSpectrum a ξ‖ ≤ 1 / (2:ℝ)^target := by
  rw [spectrum_ordered_sum]
  exact normalized_sum_guarded _ _ _ a target (NeZero.pos a) (by simp; omega) _ _
    (fun _ _ => IntegerMultiplication.Fourier.phase_norm _ _) (fun i _ => hphase i) hscale hfinal

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpSumProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Summation and scaling of fixed-point chirp rows

The P192 regime supplies each local parameter on a descriptor tape. The setup
programs below enumerate all the root words for one coefficient, sum their
signed numerators, compute a reciprocal square root, and multiply and truncate
before storing a finite output record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication Code Strip Staff Carry Dusk Grid FixedPoint

attribute [local irreducible] Nat.clog

set_option maxHeartbeats 2000000

variable {J : Type} {s : Regime J} {a target : J → ℕ}

theorem sumPrecision_realizes (A : Realizes s a) (P : Realizes s target) :
    Realizes s (fun i => sumPrecision (a i) (target i)) :=
  (P.plus (Figure.of_spoken A).short_log).plus (.fix 5)

theorem sumWidth_realizes (A : Realizes s a) (P : Realizes s target) :
    Realizes s (fun i => sumWidth (a i) (target i)) :=
  (sumPrecision_realizes A P).plus (.fix 6)

theorem root_headroom (a target : ℕ) :
    (2:ℝ)*2^sumPrecision a target+2 < 2^sumWidth a target := by
  unfold sumWidth
  rw [pow_add]
  have h : (1 : ℝ) ≤ 2^sumPrecision a target := one_le_pow₀ (by norm_num)
  nlinarith

attribute [local irreducible] sumWidth sumPrecision

private theorem packageWords {p w : J → ℕ} (W : Realizes s w)
    (x : J → Grid.Coef) (X : s.Has x) (z : J → ℂ) (δ : J → ℝ)
    (approx : ∀ i, ‖toC (content (x i)) / 2^p i - z i‖ ≤ δ i)
    (headroom : ∀ i, (‖z i‖ + δ i) * 2^p i < 2^w i) :
    ∃ v : (i : J) → Grain (w i), s.Has (fun i => mark (k := w i) (v i)) ∧
      ∀ i, ‖meaning (p i) (w i) (v i) - z i‖ ≤ δ i := by
  have hfit (i) : focus (w i) (content (x i)) := by
    apply short _ (into _)
    have h := norm_add_le (toC (content (x i)) / (2:ℂ)^p i - z i) (z i)
    rw [sub_add_cancel, norm_div, norm_pow, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at h
    have hp : (0:ℝ) < 2^p i := by positivity
    apply lt_of_le_of_lt _ (headroom i)
    apply (div_le_iff₀ hp).mp
    linarith [approx i]
  have hfit' (i) : focus (w i + 1) (content (x i)) := by
    have h : (2 : ℤ)^w i ≤ 2^(w i+1) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨(hfit i).1.trans_le h, (hfit i).2.trans_le h⟩
  let v (i : J) := wrapMap (w i) (content (x i))
  refine ⟨v, ?_, ?_⟩
  · have eq (i) : mark (v i) = Grid.spell (Grid.fit (tally (w i+1), x i)) := by
      rw [Grid.spellG _ (Grid.fit_r ..), Grid.fit_small _ _ (hfit' i)]
    simp_rw [eq]
    exact (Regime.Has.pair (g:=fun i=>tally (w i+1)) (W.plus (.fix 1)) X).ez
      (Grid.fit_easy.compose Grid.spell_easy)
  · intro i
    simpa [meaning, v, recovers _ (hfit i)] using approx i

/-- Compose the short root generator with exact signed summation and dyadic
inverse-square-root scaling. A single P192 `Has` witness computes every value
of the resulting family from its finite descriptor. -/
theorem prepareNormalizedSum {n : J → ℕ} (A : Realizes s a) (P : Realizes s target)
    (ha : ∀ i, 0 < a i)
    (B : (i : J) → Fin (n i) → Grain (sumWidth (a i) (target i)))
    (built : s.Has (fun i => List.ofFn fun j => mark (k := sumWidth (a i) (target i)) (B i j)))
    (z : J → ℂ) (zbound : ∀ i, ‖z i‖ ≤ 40)
    (recover : ∀ i (q : ℝ) (output : ℂ),
      |q - (Real.sqrt (a i))⁻¹| ≤ 1/(2:ℝ)^sumPrecision (a i) (target i) →
      ‖output - (q:ℂ) * ∑ j, meaning (sumPrecision (a i) (target i)) (sumWidth (a i) (target i)) (B i j)‖ ≤
        2/(2:ℝ)^sumPrecision (a i) (target i) →
      ‖output - z i‖ ≤ 1/(2:ℝ)^target i) :
    ∃ v : (i : J) → Grain (sumWidth (a i) (target i)), s.Has (fun i => mark (k := sumWidth (a i) (target i)) (v i)) ∧
      ∀ i, ‖meaning (sumPrecision (a i) (target i)) (sumWidth (a i) (target i)) (v i) - z i‖ ≤ 1/(2:ℝ)^target i := by
  let p i := sumPrecision (a i) (target i)
  let w i := sumWidth (a i) (target i)
  have hp : Realizes s p := sumPrecision_realizes A P
  have hw : Realizes s w := sumWidth_realizes A P
  obtain ⟨aw,haw,aeq⟩ := Figure.of_spoken A
  let sw i := invSqrtNumeratorWord (tally (p i), aw i)
  have hsw : s.Has sw := (Regime.Has.pair (g:=fun i => tally (p i)) hp haw).thenDo invSqrtNumeratorWord_poly
  have hsval (i) : Bits.value (sw i) = invSqrtNumerator (a i) (p i) := by
    simpa [sw,aeq] using (invSqrtNumeratorWord_spec (tally (p i)) (aw i)).2
  let out i := shiftedRootWords (tally (p i), sw i, List.ofFn (fun j => mark (k := sumWidth (a i) (target i)) (B i j)))
  have hout : s.Has out := (Regime.Has.pair (g:=fun i => tally (p i)) hp (hsw.pair built)).thenDo
    shiftedRootWords_poly
  have hacc (i) : ‖toC (content (out i)) / (2:ℂ)^p i - z i‖ ≤ 1/(2:ℝ)^target i := by
    refine recover i ((Bits.value (sw i):ℝ) / 2^p i) _ ?_ ?_
    · rw [hsval]
      exact (invSqrtNumerator_error (ha i) (p i)).le
    · have he := shiftedRootWords_error (p i) (p i) (sw i) (List.ofFn (B i))
      simpa [out, List.map_ofFn, List.sum_ofFn, Function.comp_def, Complex.ofReal_div] using he
  have room (i) : (‖z i‖ + 1/(2:ℝ)^target i) * (2:ℝ)^p i < 2^w i := by
    have hδ : (1:ℝ)/2^target i ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have he : ‖z i‖ + 1/(2:ℝ)^target i < 2^6 := by linarith [zbound i]
    rw [show w i = p i + 6 by unfold w sumWidth; rfl]
    rw [pow_add, mul_comm]
    exact mul_lt_mul_of_pos_left he (by positivity)
  exact packageWords (s:=s) (p := p) (w := w) hw out hout z (fun i => 1/(2:ℝ)^target i) hacc room

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionChirpSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape polynomial setup of the two normalized chirp tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication Code Strip Staff Carry Dusk Grid

attribute [local irreducible] Nat.clog sumWidth sumPrecision

set_option maxHeartbeats 2000000

variable {J : Type} {s : Regime J} {a target : J → ℕ}

/-- All padded-chirp multipliers at the supplied frequencies, with the cost of
direction generation and finite-record preparation included in `Has`. -/
theorem prepareBluestein {r ξ : J → ℕ} (A : Realizes s a) (P : Realizes s target)
    (R : Figure s r) (F : Figure s ξ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) :
    ∃ v : (i : J) → Grain (sumWidth (a i) (target i)), s.Has (fun i => mark (k := sumWidth (a i) (target i)) (v i)) ∧
      ∀ i, ‖meaning (sumPrecision (a i) (target i)) (sumWidth (a i) (target i)) (v i) -
        Chirp.bluesteinMultiplier (a i) ((ξ i : ℝ) / r i)‖ ≤ 1/(2:ℝ)^target i := by
  obtain ⟨B,built,approx⟩ := bluesteinRows A R F (sumPrecision_realizes A P) (sumWidth_realizes A P)
    ha hr (fun i => root_headroom ..)
  refine prepareNormalizedSum A P ha B built _ (fun i => Chirp.bluesteinMultiplier_bound (ha i) _) ?_
  intro i q output
  exact bluestein_guarded (ha i) (hr i) (ξ i) (target i) _ _ _ (fun j => by
    simpa [Star.drop_, displacement, one_div, inv_pow, div_eq_mul_inv] using approx i j)

/-- Entries of the restoration diagonal generated from the common axis
descriptor, with the parity correction at odd lengths. -/
theorem prepareSpectrum (A : Realizes s a) (P : Realizes s target)
    (ξ : (i : J) → Fin (a i)) (F : Figure s (fun i => (ξ i).val)) [∀ i, NeZero (a i)] :
    ∃ v : (i : J) → Grain (sumWidth (a i) (target i)), s.Has (fun i => mark (k := sumWidth (a i) (target i)) (v i)) ∧
      ∀ i, ‖meaning (sumPrecision (a i) (target i)) (sumWidth (a i) (target i)) (v i) -
        ShortFourier.chirpSpectrum (a i) (ξ i)‖ ≤ 1/(2:ℝ)^target i := by
  have ha i := NeZero.pos (a i)
  obtain ⟨B,built,approx⟩ := spectrumRows A F (sumPrecision_realizes A P) (sumWidth_realizes A P)
    ha (fun i => root_headroom ..)
  refine prepareNormalizedSum A P ha B built _ (fun i => by rw [ShortFourier.chirpSpectrum_norm]; norm_num) ?_
  intro i q output
  exact spectrum_guarded (ξ i) (target i) _ _ _ (fun j => by
    simpa [Star.drop_, one_div, inv_pow, div_eq_mul_inv] using approx i j)

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionOuterChirp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time setup for the three outer chirp diagonals

A short Fourier axis uses a positive quadratic phase at both ends of its
padded convolution. Restoring the borrowed coordinates uses the two
parity-corrected phases. Each entire row is generated in coordinate order,
including signed angle reduction and fixed-point rounding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication Code Strip Staff Carry Brief Dusk Grid

private theorem outer_angle (kind : OuterChirp) {a : ℕ} (j : Fin a) :
    Fourier.phase (2*a) (kind.numerator a j.val) = kind.entry j := by
  have hm : (((a : ℤ) % 2 : ℤ) : ℝ) = ((a % 2 : ℕ) : ℝ) := Int.cast_natCast _
  cases kind <;>
    simp only [OuterChirp.numerator, OuterChirp.entry, ShortFourier.bluesteinDiagonal,
      Matrix.diagonal_apply_eq, ShortFourier.chirp, ShortFourier.chirpAngle,
      short_phase_cis, Fourier.phase] <;>
    congr 1 <;> push_cast [-Int.natCast_mod] <;> (try rw [hm]) <;> ring

private theorem signed_angle (kind : OuterChirp) (adjoint : Bool) {a : ℕ} (j : Fin a) :
    Fourier.phase (2*a) (if adjoint then -kind.numerator a j.val else kind.numerator a j.val) =
      kind.oriented adjoint j := by
  cases adjoint with
  | false => exact outer_angle kind j
  | true =>
    simp only [OuterChirp.oriented, ite_true, if_true, Fourier.phase_neg]
    rw [← outer_angle kind j, Fourier.phase, ← short_phase_cis, ShortFourier.phase_conj]

/-- On a setup stack with unary axis length and precision, one fixed program
generates the entire row for the requested diagonal. Its numerical error is
uniform over the row. -/
theorem outerChirpRow {J : Type} {s : Regime J} (kind : OuterChirp)
    {a bits : J → ℕ} (A : Realizes s a) (P : Realizes s bits)
    {adjoint : J → Bool} (D : s.Has adjoint) :
    ∃ B : (i : J) → Fin (a i) → Grain (bits i + 4),
      s.Has (fun i => List.ofFn (fun j => mark (B i j))) ∧
      ∀ i j, ‖meaning (bits i + 2) (bits i + 4) (B i j) - kind.oriented (adjoint i) j‖ ≤
        (1 / 2 : ℝ) ^ bits i := by
  let E := _root_.OAI.Computability.IntegerMultiplication.Staff.signal a A
  let H := Figure.of_spoken (floor_ a A)
  let L := Figure.of_spoken (landing a A a A)
  have t := Signed.up H
  have sq := t.multiplying t
  have lin := (Signed.up (L.modded (Figure.natural 2))).multiplying t
  have hnum : Signed E (fun x : Across a => kind.numerator (a x.1) x.2.val) := by
    cases kind <;> simp only [OuterChirp.numerator, pow_two]
    · exact sq
    · exact sq.adding lin
    · exact sq.subtraction lin
  have hflag : E.Has (adjoint ∘ at_ a) := sendRoof a A (send ∘ adjoint) D
  have signedNum := hnum.negative.choose hnum (Classified.learn _ hflag)
  have hden : Figure E (fun x : Across a => 2*a x.1) :=
    (Figure.natural 2).multiplied L
  obtain ⟨B, built, error⟩ := PhaseTable.computeAngleTable a A (bits ∘ at_ a)
    (landing a A bits P) _ signedNum _ hden (fun x => by have := x.2.isLt; omega)
  exact ⟨fun i j => B ⟨i,j⟩, built, fun i j => (signed_angle kind (adjoint i) j) ▸ error ⟨i,j⟩⟩

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedIdleWalsh
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fourier.wrap_phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit phase table for an idle Walsh pair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open SynchronizedPair Complex

noncomputable section

theorem identityTable_phase (i : Fin 6) :
    identityTable i = IntegerMultiplication.Fourier.phase 8 (identityExponent i) := by
  have angle (n : ℤ) : IntegerMultiplication.Fourier.phase 8 n =
      ((Real.cos (n * Real.pi / 4) : ℝ) : ℂ) +
        ((Real.sin (n * Real.pi / 4) : ℝ) : ℂ) * I := by
    rw [IntegerMultiplication.Fourier.phase, IntegerMultiplication.Fourier.cis,
      show (n : ℝ) / (8 : ℕ) * (2 * Real.pi) = n * Real.pi / 4 by push_cast; ring,
      exp_mul_I, ofReal_sin, ofReal_cos]
  have hw : Real.sqrt 2 / 2 = w := by
    unfold w
    field_simp
    simp
  have hm : IntegerMultiplication.Fourier.phase 8 (-2) = -I := by
    rw [angle, show ((-2 : ℤ) : ℝ) * Real.pi / 4 = -(Real.pi / 2) by push_cast; ring]
    simp
  fin_cases i <;> first
    | exact hm.symm
    | (rw [angle]; norm_num [identityExponent, identityTable, neg_div, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hw] <;> ring)

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionLocalTables
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prepared coefficients for the restored short Fourier transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry Dusk Grid ShortFourier ChirpTable

attribute [local irreducible] Nat.clog

variable {J : Type} {s : Regime J} {a r bits : J → ℕ}

/-- The original header supplies the axis, frequency, and output precision.
The one polynomial-time program computes all six finite phase records, including
the normalized Bluestein sum and the fixed amplitude calibration factor. -/
theorem prepareDilation (A : Realizes s a) (P : Realizes s bits) (R : Figure s r)
    (ξ : (j : J) → Fin (r j)) (F : Figure s (fun j ↦ (ξ j).val)) (ha : ∀ j, 0 < a j) :
    ∃ v : (j : J) → Fin 6 → Grain (bits j + 5),
      s.Has (fun j ↦ List.ofFn fun i ↦ mark (v j i)) ∧
      ∀ j i, ‖meaning (bits j + 2) (bits j + 5) (v j i) -
        dilationTable (calibratedMultiplier (a j) (r j) (ξ j)) i‖ ≤ 1 / (2 : ℝ) ^ bits j := by
  let b j := bits j + 17
  have B : Realizes s b := P.plus (.fix 17)
  have W : Realizes s (fun j ↦ sumPrecision (a j) (b j)) :=
    (B.plus (Figure.of_spoken A).short_log).plus (.fix 5)
  have hr j : 0 < r j := Nat.zero_lt_of_lt (ξ j).isLt
  obtain ⟨val,built,err⟩ := prepareBluestein A B R F ha hr
  exact prepareDilationFromMultiplier ξ ha W P val built err

/-- One of the six pair-table entries selected by its actual gate/address
index. Both the query and all table generation run in the same regime. -/
theorem Prepared.dilation (A : Realizes s a) (P : Realizes s bits) (R : Figure s r)
    (ξ : (j : J) → Fin (r j)) (F : Figure s (fun j ↦ (ξ j).val)) (ha : ∀ j, 0 < a j)
    (e : J → Fin 6) (E : Figure s (fun j ↦ (e j).val)) :
    Prepared s bits (fun j ↦ dilationTable (calibratedMultiplier (a j) (r j) (ξ j)) (e j)) := by
  obtain ⟨v, h, err⟩ := prepareDilation A P R ξ F ha
  exact ⟨fun j ↦ v j (e j), selectSix (fun j i ↦ mark (v j i)) h e E, fun j ↦ err j (e j)⟩

/-- Generate the diagonal of the restored chirp convolution and convert the
summation record to the same format used by the dilation and twiddle tables. -/
theorem Prepared.spectrum [∀ j, NeZero (a j)] (A : Realizes s a) (P : Realizes s bits)
    (ξ : (j : J) → Fin (a j)) (F : Figure s (fun j ↦ (ξ j).val)) :
    Prepared s bits (fun j ↦ chirpSpectrum (a j) (ξ j)) := by
  let b j := bits j + 1
  have B : Realizes s b := P.plus (.fix 1)
  have W : Realizes s (fun j ↦ sumPrecision (a j) (b j)) :=
    (B.plus (Figure.of_spoken A).short_log).plus (.fix 5)
  obtain ⟨v, h, err⟩ := prepareSpectrum A B ξ F
  exact Prepared.ofGrain W P v h (fun j ↦ chirpSpectrum_norm (ξ j)) err

/-- Prepare any of the three quadratic chirp diagonals, in either orientation.
The requested coordinate is selected on the setup stacks. -/
theorem Prepared.outer (kind : OuterChirp) (A : Realizes s a) (P : Realizes s bits)
    {adj : J → Bool} (Adj : s.Has adj) (index : (j : J) → Fin (a j))
    (I : Figure s (fun j ↦ (index j).val)) :
    Prepared s bits (fun j ↦ kind.oriented (adj j) (index j)) := by
  have B : Realizes s (fun j ↦ bits j + 1) := P.plus (.fix 1)
  obtain ⟨out, ready, err⟩ := outerChirpRow kind A B Adj
  have got := selectTable (fun j i ↦ mark (out j i)) ready index I (diameter a A)
  have hentry (j : J) : ‖kind.entry (index j)‖ = 1 := by
    cases kind <;> simp [OuterChirp.entry, bluesteinDiagonal, chirp, short_phase_cis]
  apply Prepared.ofGrain (B.plus (.fix 2)) P (fun j ↦ out j (index j)) got
  · intro j
    cases h : adj j <;> simpa [OuterChirp.oriented, h] using hentry j
  · intro j
    simpa only [one_div, inv_pow] using err j (index j)

/-- Polynomial setup for the idle half of a controlled Walsh butterfly uses
a fixed lookup of signed eighth-root exponents. -/
theorem Prepared.idleWalsh (P : Realizes s bits)
    (slot : J → Fin 6) (Slot : Figure s (fun j ↦ (slot j).val)) :
    Prepared s bits (fun j ↦ identityTable (slot j)) := by
  simp_rw [identityTable_phase]
  exact Prepared.root P (signedLookup identityExponent slot Slot) (.natural 8) (fun _ ↦ by decide)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients actually addressed by the expanded short-axis word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication Matrix ChirpTable
open scoped Matrix
noncomputable section
variable {a k : ℕ} [NeZero a]

theorem slotPhase_matrix_oriented (har : a ≤ 2^k) (x : Inst) (ht : x.1.length ∈ phaseTags) :
    evalSlot har x = diagonal (fun j =>
      if x.2.2 then star (slotPhase a k x.1.length x.2.1.length j)
      else slotPhase a k x.1.length x.2.1.length j) := by
  rw [evalSlot, slotPhase_matrix har ht]
  cases x.2.2 <;> simp only [Bool.false_eq_true, ite_false, if_false, ite_true, if_true, Matrix.diagonal_conjTranspose]
  rfl

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical coefficient selection for the compiled local Fourier word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry Dusk Grid ShortFourier ChirpTable AxisWord

variable {J : Type} {s : Regime J} {bits : J → ℕ} {q : J → SlotQuery}

theorem Prepared.conditional {cond : J → Prop} [DecidablePred cond]
    {x y : J → ℂ} (C : Classified s cond) (X : Prepared s bits x) (Y : Prepared s bits y) :
    Prepared s bits (fun j ↦ if cond j then x j else y j) := by
  obtain ⟨f,h,eq⟩ := C
  convert Prepared.branch h X Y using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases hf : f j <;> simp [eq j, hf]

theorem Prepared.one (P : Realizes s bits) : Prepared s bits (fun _ ↦ 1) := by
  simpa [Fourier.phase] using Prepared.root P (Brief.Signed.fixed 0) (.natural 1) (fun _ ↦ by decide)

private theorem preparedNegOne (P : Realizes s bits) : Prepared s bits (fun _ ↦ -1) := by
  have eq : Fourier.phase 2 1 = -1 := by
    unfold Fourier.phase Fourier.cis
    norm_num
    rw [show (1 / 2 : ℂ) * (2 * (Real.pi : ℂ)) = (Real.pi : ℂ) by ring,
      Complex.exp_pi_mul_I]
  simpa only [eq] using Prepared.root P (Brief.Signed.fixed 1) (.natural 2) (fun _ ↦ by decide)

private theorem preparedFiniteSwitch {t : J → ℕ} (T : Figure s t) (n : ℕ)
    (zs : ℕ → J → ℂ) (d : J → ℂ) (D : Prepared s bits d)
    (Z : ∀ i < n, Prepared s bits (zs i)) :
    Prepared s bits (fun j ↦ if t j < n then zs (t j) j else d j) := by
  induction n generalizing t zs with
  | zero => simpa using D
  | succ n ih =>
    have rest := ih (T.subtracted (.natural 1)) (fun i ↦ zs (i+1))
      (fun i hi ↦ Z (i+1) (by omega))
    have ans := Prepared.conditional (T.compare_ (.natural 1)) (Z 0 (by omega)) rest
    convert ans using 2
    all_goals try with_reducible_and_instances rfl
    rename_i j
    by_cases ht : t j = 0
    · simp [ht]
    · have hn : ¬ t j < 1 := by omega
      have he : t j - 1 + 1 = t j := by omega
      have hl : t j - 1 < n ↔ t j < n+1 := by omega
      simp [hn, he, hl]

private theorem prepareFiber (H : SlotQuery.Available s q)
    (f : (j : J) → Fin (q j).axis → ℂ) (d : J → ℂ)
    (F : Prepared s bits (fun j ↦ f j (innerRank (q j)))) (D : Prepared s bits d) :
    Prepared s bits (fun j ↦ fiberEntries (f j) (d j) (q j).address) := by
  have active := Prepared.conditional (H.rank.compare_ (Figure.of_spoken H.axis)) F D
  have result := Prepared.branch H.half D active
  convert result using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases hh : (q j).half <;> by_cases ha : (q j).rank.val < (q j).axis <;>
    simp [SlotQuery.address, fiberEntries,hh,ha, innerRank,Nat.mod_eq_of_lt]

private theorem prepareOuter (H : SlotQuery.Available s q) (kind : OuterChirp) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ fiberEntries (kind.entry (a := (q j).axis)) 1 (q j).address) := by
  apply prepareFiber H _ _ _ (Prepared.one H.bits)
  have inn := Prepared.outer kind H.axis H.bits (Regime.fixed false)
    (fun j ↦ innerRank (q j)) (H.rank.modded (Figure.of_spoken H.axis))
  simpa [OuterChirp.oriented] using inn

private theorem preparePair (H : SlotQuery.Available s q) (a b : Fin 6) :
    Prepared s (fun j ↦ (q j).bits) (fun j ↦ physicalDilationPhase
      (calibratedMultiplier (q j).axis (2^(q j).width)) a b (q j).address) := by
  have prep (c : Fin 6) := Prepared.dilation H.axis H.bits ((Figure.natural 2).repeated H.width)
    (fun j ↦ (q j).rank) H.rank (fun j ↦ (q j).axis_pos) (fun _ ↦ c) (.natural c.val)
  have res := Prepared.branch H.half (prep b) (prep a)
  convert res using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases hh : (q j).half <;> simp only [SlotQuery.address, hh, Bool.cond_false,Bool.cond_true] <;> rfl

private theorem rankBitClass (H : SlotQuery.Available s q) :
    Classified s (fun j ↦ (q j).rank.val.testBit (revPos (q j)) = true) := by
  have R : Realizes s (fun j ↦ revPos (q j)) := H.width.minused (H.arg.plus (.fix 1))
  have B := (H.rank.quotients ((Figure.natural 2).repeated R)).modded (.natural 2)
  obtain ⟨f,h,e⟩ := (Figure.natural 0).compare_ B
  refine ⟨f,h,fun j ↦ ?_⟩
  rw [← e]
  dsimp only
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  omega

private theorem prepareControlled (H : SlotQuery.Available s q) (a b : Fin 6) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ bitPhase (q j).arg (fun i ↦ controlledPhase i a b) (q j).address) := by
  have tab (i : Fin 6) := Prepared.idleWalsh H.bits (fun _ ↦ i) (.natural i.val)
  have idle := Prepared.conditional (rankBitClass H) (tab b) (tab a)
  have half := Prepared.branch H.half idle (Prepared.one H.bits)
  have res := Prepared.conditional (H.arg.below H.width) half (Prepared.one H.bits)
  convert res using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases hh : (q j).half <;> by_cases h : (q j).arg < (q j).width <;>
    cases hb : (q j).rank.val.testBit (revPos (q j)) <;>
    simp [bitPhase,h,SlotQuery.address,hh,controlledPhase, rankBits, Fin.rev,
      revPos] at hb ⊢ <;> simp [hb]

private theorem prepareTwiddle (H : SlotQuery.Available s q) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ slotPhase (q j).axis (q j).width 1 (q j).arg (q j).address) := by
  have R : Realizes s (fun j ↦ revPos (q j)) := H.width.minused (H.arg.plus (.fix 1))
  have N := (H.rank.modded ((Figure.natural 2).repeated R)).variant (.natural 0) (rankBitClass H)
  have D := (Figure.natural 2).repeated (H.width.minused H.arg)
  have active := Prepared.root H.bits (Brief.Signed.up N) D (fun _ ↦ Nat.two_pow_pos _)
  have half := Prepared.branch H.half (Prepared.one H.bits) active
  have res := Prepared.conditional (H.arg.below H.width) half (Prepared.one H.bits)
  convert res using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases hh : (q j).half <;> by_cases h : (q j).arg < (q j).width <;>
    cases hb : (q j).rank.val.testBit (revPos (q j)) <;>
    simp [slotPhase,bitPhase,h,SlotQuery.address,hh,twiddleNumerator,Fin.rev,
      revPos] at hb ⊢ <;> simp [hb]

private theorem prepareTag (H : SlotQuery.Available s q) (t : ℕ) (ht : t < 18) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ slotPhase (q j).axis (q j).width t (q j).arg (q j).address) := by
  have one := Prepared.one H.bits
  have neg := preparedNegOne H.bits
  interval_cases t
  · exact one
  · exact prepareTwiddle H
  · exact one
  · exact one
  · exact prepareOuter H .bluestein
  · exact prepareFiber H (fun _ _ ↦ 1) _ one neg
  · exact prepareFiber H (fun _ _ ↦ -1) _ neg one
  · exact prepareOuter H .periodic
  · exact prepareFiber H (fun j ↦ chirpSpectrum (q j).axis) _ (Prepared.spectrum H.axis H.bits
      (fun j ↦ innerRank (q j)) (H.rank.modded (Figure.of_spoken H.axis))) one
  · exact prepareOuter H .reflected
  · exact one
  · exact preparePair H 0 1
  · exact preparePair H 2 3
  · exact preparePair H 4 5
  · exact one
  · exact prepareControlled H 0 1
  · exact prepareControlled H 2 3
  · exact prepareControlled H 4 5

/-- A single setup program dispatches the opcode and operand in the physical
stage descriptor, computes its scalar, and applies the stored orientation. -/
theorem prepareSlot (H : SlotQuery.Available s q) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ adjointValue (q j).adj
        (slotPhase (q j).axis (q j).width (q j).tag (q j).arg (q j).address)) := by
  have ans := preparedFiniteSwitch H.tag 18
    (fun t j ↦ slotPhase (q j).axis (q j).width t (q j).arg (q j).address)
    (fun _ ↦ 1) (Prepared.one H.bits) (prepareTag H)
  apply Prepared.adjoint H.adj
  convert ans using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  by_cases ht : (q j).tag < 18
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    generalize hu : (q j).tag = t at *
    obtain ⟨m,rfl⟩ : ∃ m, t = m + 18 := ⟨t-18, by omega⟩
    rfl

/-- Every dispatch branch, including idle and out-of-range operands, denotes
a phase of norm one. -/
theorem slotPhase_unit (a k t arg : ℕ) [NeZero a] (x : Ambient k) :
    ‖slotPhase a k t arg x‖ = 1 := slotPhase_norm a k t arg x

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRoutedWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite phase records for a routed batch Walsh

The first active-pair-count labels in the completed physical route receive
unit phase. The remaining labels select one of six fixed eighth roots by the
phase round and designated address bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry Dusk Grid ShortFourier FixedPoint

variable {J : Type} {s : Regime J} {n m bits : J → ℕ}

/-- The header computes a routed Walsh phase using a binary comparison
against the active prefix length and a six-entry lookup on idle pairs. -/
theorem Prepared.routedWalsh (P : Realizes s bits) (round : J → Fin 3) (bit : J → Fin 2)
    (pair : (j : J) → Fin (n j))
    (R : Figure s (fun j => (round j).val)) (B : Figure s (fun j => (bit j).val))
    (Q : Figure s (fun j => (pair j).val)) (M : Figure s m) :
    Prepared s bits (fun j => RoutedWalsh.table (fun p : Fin (n j) => decide (p.val < m j))
      (round j) (bit j, pair j)) := by
  let i (j : J) : Fin 6 := ⟨2 * (round j).val + (bit j).val, by have := (round j).isLt; have := (bit j).isLt; omega⟩
  have I : Figure s (fun j => (i j).val) := ((Figure.natural 2).multiplied R).added B
  have h := Prepared.conditional (Q.compare_ M) (Prepared.one P) (Prepared.idleWalsh P i I)
  simpa only [RoutedWalsh.table, decide_eq_true_eq, i] using h

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of routed opcodes on the physical half selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open Matrix SynchronizedLayers SynchronizedPair IntegerMultiplication.Code
open scoped Matrix
noncomputable section

variable {k a : ℕ} [NeZero a]

/-- Every emitted phase instruction is the oriented entrywise phase table. -/
theorem fixedSlot_phase (har : a ≤ 2^k) (x : Inst) (h : x.1.length ∈ phaseTags) :
    (fixedSlot a k x).matrix dilationAddress = diagonal (fun y =>
      if x.2.2 then star (slotPhase a k x.1.length x.2.1.length y)
      else slotPhase a k x.1.length x.2.1.length y) := by
  rw [← slotPhase_matrix_oriented har x h, fixedSlot, orient_matrix, base_sound har _ _ (.inl h)]
  rfl

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a lowered instruction from the prepared physical block word

A direct descriptor acts on its placed phase or permutation. The eight
microinstructions of a placed butterfly use the endpoint routing tables
and the three explicit phase tables for active and idle pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram AxisWord

noncomputable section

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
  (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2)) (he : Even (Fintype.card (Address a c)))

/-- The routed diagonal coefficients are exactly the phase-table queries
prepared for active and idle pairs. -/
theorem decode_routed_phase (g : Fin m × Fin 15 × Inst) (j : Fin 3) :
    (decodeSlot a c k spectator har hborrow bits he (encode g,tally (2*j.val+3))).matrix bits =
      diagonal (fun p => RoutedWalsh.table
        (fun s => decide (s.val < SynchronizedBorrowing.size (fiberCount a c g.1) g.2.1 * 2 ^ k g.1)) j (bits p)) := by
  rw [decode_encode]
  fin_cases j <;> rfl

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete opcode-indexed phase rows on the guarded convolution grid -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry Dusk ShortFourier AxisWord FixedPoint

theorem SlotQuery.coefficient_unit (q : SlotQuery) : ‖q.coefficient‖ = 1 := by
  unfold SlotQuery.coefficient adjointValue
  cases h : q.adj <;> simpa using slotPhase_unit q.axis q.width q.tag q.arg q.address

theorem classifiedBool {J : Type} {s : Regime J} {p : J → Prop}
    [DecidablePred p] (C : Classified s p) : s.Has (fun j ↦ decide (p j)) := by
  obtain ⟨f,h,e⟩ := C
  convert h using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases hf : f j <;> simp [e j,hf]

attribute [local irreducible] componentBits fractionBits guardedK Prepared

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacementTape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape evaluation of borrowing-batch addresses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing
open IntegerMultiplication Code Strip Staff

variable {J : Type} {s : Regime J} {start v a r i flat phys : J → ℕ}

private theorem select_has {X : Type} [Codec X] {p : J → Prop} [DecidablePred p]
    {f g : J → X} (P : Classified s p) (F : s.Has f) (G : s.Has g) :
    s.Has (fun j => if p j then f j else g j) := by
  obtain ⟨b, B, hb⟩ := P
  have result := (B.pair (G.pair F)).ez (Easy.ifst Easy.fst Easy.snd)
  convert result using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  cases h : b j <;> simp [h, hb j]

/-- Compute a local fiber number and flat rank on occupied cells, and emit
`none` at every unused physical rank. -/
theorem lookupRank_has (S : Realizes s start) (V : Realizes s v)
    (A : Realizes s a) (R : Realizes s r) (X : Realizes s phys) :
    s.Has (fun j => encodeLookup (lookupRank (start j) (v j) (a j) (r j) (phys j))) := by
  let z := fun j => if phys j < start j * a j then phys j else phys j - v j * a j
  let c := fun j => 2 * r j - a j
  have Z : Realizes s z := X.select (X.minused (V.times A)) (X.below (S.times A))
  have C : Realizes s c := ((Realizes.fix 2).times R).minused A
  have primary := (Regime.Has.pair ((X.dividing A).minused S) (X.rem A)).ez Easy.some
  have borrowed := (Regime.Has.pair (Z.dividing C) (A.plus (Z.rem C))).ez Easy.some
  have outside := select_has (Z.below (V.times C)) borrowed (Regime.fixed none)
  have output := select_has (X.below (S.times A)) outside
    (select_has (X.below ((S.plus V).times A)) primary outside)
  convert output using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  by_cases h₁ : phys j < start j * a j <;> by_cases h₂ : phys j < (start j + v j) * a j <;>
    simp [lookupRank, encodeLookup, z, c, h₁, h₂, Nat.le_of_not_gt, Nat.not_le.mpr, apply_ite]

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlacedSlot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase queries in a borrowing batch on a padded physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Code.Task Strip Staff Carry Grid Dusk ShortFourier AxisWord SynchronizedBorrowing

theorem placedCoefficient_unit (q : SlotQuery) (start count row col : ℕ) :
    ‖placedCoefficient q start count row col‖ = 1 := by
  unfold placedCoefficient
  split
  · cases lookupRank start count q.axis (2^q.width) (row*q.axis+col) with
    | none => simp
    | some p => exact SlotQuery.coefficient_unit _
  · simp

/-- The borrowing inverse, both address halves and the padded/unused masks
are executed in the same polynomial-time setup as the scalar generator. -/
theorem preparePlacedSlot {J : Type} {s : Regime J} {q : J → SlotQuery}
    (H : SlotQuery.Available s q) {start count row col : J → ℕ}
    (S : Realizes s start) (V : Realizes s count) (Y : Realizes s row) (X : Realizes s col)
    (R : Realizes s (fun j ↦ 2^(q j).width)) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ placedCoefficient (q j) (start j) (count j) (row j) (col j)) := by
  let o j := lookupRank (start j) (count j) (q j).axis (2^(q j).width) (row j*(q j).axis+col j)
  have O : s.Has (fun j ↦ encodeLookup (o j)) :=
    lookupRank_has S V H.axis R ((Y.times H.axis).plus X)
  let f j := (o j).elim 0 Prod.snd
  have F : Realizes s f := by
    have found := O.ez (easyOption ([] : Tally) (fun p : Tally × Tally ↦ p.2) Easy.snd)
    change s.Has (fun j ↦ tally (f j))
    convert found using 2
    all_goals try with_reducible_and_instances rfl
    rename_i j
    cases h : o j <;> simp [f,encodeLookup,h,tally]
  have enabled : s.Has (fun j ↦ (o j).isSome) := by
    have found := O.ez (easyOption false (fun _ : Tally × Tally ↦ true) (Easy.const _))
    convert found using 2
    all_goals try with_reducible_and_instances rfl
    rename_i j
    cases o j <;> simp [encodeLookup]
  have known : SlotQuery.Available s (fun j ↦ (q j).atFlat (f j)) :=
    ⟨H.axis,H.width,H.bits,H.arg,H.tag,
      (Figure.of_spoken F).modded (Figure.of_spoken R),
      classifiedBool (R.below (F.plus (.fix 1))),H.adj⟩
  have loc : Prepared s (fun j ↦ (q j).bits) (fun j ↦ ((q j).atFlat (f j)).coefficient) :=
    prepareSlot known
  have both := Prepared.conditional (X.below H.axis)
    (Prepared.branch enabled loc (Prepared.one H.bits)) (Prepared.one H.bits)
  convert both using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  change (if col j < (q j).axis then (o j).elim _ _ else _) = _
  by_cases hc : col j < (q j).axis
  · simp only [hc, ite_true, if_true]
    have selected (v : Option (ℕ × ℕ)) :
        v.elim 1 (fun t ↦ ((q j).atFlat t.2).coefficient) =
          (bif v.isSome then ((q j).atFlat (v.elim 0 Prod.snd)).coefficient else 1) := by
      cases v <;> rfl
    exact selected (o j)
  · simp [hc]

/-- For the short Fourier padding chosen from the occupied length, a unary
loop through the full half-array is polynomial in the original descriptor. -/
theorem paddedLengthAvailable {J : Type} {s : Regime J} {q : J → SlotQuery}
    (H : SlotQuery.Available s q) (width : ∀ j, (q j).width = paddedLog (q j).axis) :
    Realizes s (fun j ↦ 2^(q j).width) := by
  apply ((Figure.natural 2).repeated H.width).pay
  have b := diameter _ ((Realizes.fix 4).times H.axis)
  apply b.mono
  intro j
  rw [width]
  have h := doubled_pad_lt (q j).axis_pos
  omega

/-- The start and count for each of the fifteen borrowing batches are
computed from the spectator count and its batch number. -/
theorem prepareShortBatchSlot {J : Type} {s : Regime J} {q : J → SlotQuery}
    (H : SlotQuery.Available s q) (width : ∀ j, (q j).width = paddedLog (q j).axis)
    {b row col : J → ℕ} {batch : J → Fin 15}
    (B : Realizes s b) (T : Realizes s (fun j ↦ (batch j).val))
    (Y : Realizes s row) (X : Realizes s col) :
    Prepared s (fun j ↦ (q j).bits)
      (fun j ↦ placedCoefficient (q j) (first (b j) (batch j))
        (SynchronizedBorrowing.size (b j) (batch j)) (row j) (col j)) :=
  preparePlacedSlot H (first_realizes B T) (size_realizes B T) Y X (paddedLengthAvailable H width)

/-- The instruction comes directly from the setup word. Its tag, operand and
orientation are read by tape projections; padding depth is computed from the
axis length. The placement supplies the address at which it will be run. -/
theorem prepareInstructionBatch {J : Type} {s : Regime J}
    {a bits b row col : J → ℕ} {op : J → Inst} {batch : J → Fin 15}
    (A : Realizes s a) (ha : ∀ j, 0 < a j) (P : Realizes s bits) (Op : s.Has op)
    (B : Realizes s b) (T : Realizes s (fun j ↦ (batch j).val))
    (Y : Realizes s row) (X : Realizes s col) :
    Prepared s bits (fun j ↦ placedCoefficient (SlotQuery.ofInstruction (a j) (bits j) (op j) (ha j))
      (first (b j) (batch j)) (SynchronizedBorrowing.size (b j) (batch j)) (row j) (col j)) := by
  let q j := SlotQuery.ofInstruction (a j) (bits j) (op j) (ha j)
  have W : Realizes s (fun j ↦ paddedLog (a j)) :=
    (Figure.of_spoken (((Realizes.fix 2).times A).minused (.fix 1))).short_log
  have tag : Realizes s (fun j ↦ (op j).1.length) := by
    simpa only [Realizes, Function.comp_def, _root_.OAI.Computability.IntegerMultiplication.Staff.box, recover_tally] using Op.ez Easy.fst
  have arg : Realizes s (fun j ↦ (op j).2.1.length) := by
    simpa only [Realizes, Function.comp_def, _root_.OAI.Computability.IntegerMultiplication.Staff.box, recover_tally] using (Op.ez Easy.snd).ez Easy.fst
  have known : SlotQuery.Available s q :=
    ⟨A,W,P,arg,Figure.of_spoken tag, Figure.natural 0, Regime.fixed false, (Op.ez Easy.snd).ez Easy.snd⟩
  exact prepareShortBatchSlot known (fun _ ↦ rfl) B T Y X

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tables on physical cells of a borrowing batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing
noncomputable section
variable {a b c r : ℕ}

theorem placedPhase_diagonal (ha : 0 < a) (har : a ≤ r) (hr : 2*r ≤ 8*a) (j : Fin 15)
    (d : ℕ → ℂ) :
    batchMatrix (b := b) (c := c) hr j (diagonal (fun t => d (finSumFinEquiv t).val)) =
      diagonal (placedPhase r j d) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  change placeHom (fullBatchCells hr j) _ *ᵥ x = _
  rw [placeHom_mulVec]
  funext p
  by_cases h : p ∈ Set.range (fullBatchCells hr j)
  · obtain ⟨q,rfl⟩ := h
    rw [(fullBatchCells hr j).injective.extend_apply]
    simp [mulVec_diagonal, placedPhase, cellLookup_placed ha har]
  · rw [Function.extend_apply' _ _ _ h]
    simp [mulVec_diagonal, placedPhase, (cellLookup_eq_none_iff ha har hr j p).mpr h]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchPhases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computed phase entries are the entries of the exact block instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open Matrix ShortFourier AxisWord SynchronizedBorrowing
noncomputable section

theorem SlotQuery.atFlat_address (q : SlotQuery) (x : Ambient q.width) :
    (q.atFlat (finSumFinEquiv x).val).address = x := by
  cases x with
  | inl i =>
    have h : ¬ 2^q.width < i.val+1 := by have := i.isLt; omega
    simp [SlotQuery.atFlat, SlotQuery.address, h, Nat.mod_eq_of_lt i.isLt]
  | inr i =>
    simp [SlotQuery.atFlat, SlotQuery.address, Nat.mod_eq_of_lt i.isLt]

private theorem placedCoefficient_eq (q : SlotQuery) {b c : ℕ} (j : Fin 15)
    (p : Fin b × (Fin q.axis ⊕ Fin c)) :
    placedPhase (2^q.width) j (fun flat => (q.atFlat flat).coefficient) p =
      placedCoefficient q (first b j) (size b j) p.1.val (finSumFinEquiv p.2).val := by
  by_cases h : (finSumFinEquiv p.2).val < q.axis
  · simp only [placedPhase, cellLookup, placedCoefficient, h, ite_true, if_true]
    cases lookupRank _ _ _ _ _ <;> rfl
  · simp [placedPhase, cellLookup, placedCoefficient, h]

theorem placed_fixed_phase {a k b c : ℕ} [NeZero a] (har : a ≤ 2^k)
    (hr : 2*2^k ≤ 8*a) (j : Fin 15) (op : Inst) (ht : op.1.length ∈ phaseTags) (bits : ℕ) :
    let q := SlotQuery.fromInst a k bits op
    let u := auxiliaryLayout har
    batchMatrix (c := c) (b := b) hr j
        (((fixedSlot a k op).matrix dilationAddress).submatrix u.symm u.symm) =
      diagonal (fun p => placedCoefficient q (first b j) (size b j) p.1.val (finSumFinEquiv p.2).val) := by
  let q := SlotQuery.fromInst a k bits op
  let u := auxiliaryLayout har
  let f (x : Ambient k) :=
    if op.2.2 then star (slotPhase a k op.1.length op.2.1.length x) else slotPhase a k op.1.length op.2.1.length x
  have hflat (t : Fin a ⊕ Fin (2*2^k-a)) :
      (finSumFinEquiv (u.symm t)).val = (finSumFinEquiv t).val := by simp [u, auxiliaryLayout]
  have hlookup (t : Fin a ⊕ Fin (2*2^k-a)) :
      f (u.symm t) = (q.atFlat (finSumFinEquiv t).val).coefficient := by
    rw [← hflat t]
    have he := SlotQuery.atFlat_address q (u.symm t)
    let g (y : Ambient k) := adjointValue op.2.2 (slotPhase a k op.1.length op.2.1.length y)
    have hh : f (u.symm t) = g (u.symm t) := by
      cases ho : op.2.2 <;> simp [f, g, adjointValue, ho]
    exact hh.trans (congrArg g he.symm)
  change batchMatrix hr j _ = diagonal _
  rw [fixedSlot_phase har op ht]
  change batchMatrix hr j ((diagonal f).submatrix u.symm u.symm) = _
  rw [submatrix_diagonal_equiv]
  change batchMatrix hr j (diagonal (fun t => f (u.symm t))) = _
  simp_rw [hlookup]
  exact (placedPhase_diagonal (b := b) (c := c) (NeZero.pos a) har hr j
    (fun flat => (q.atFlat flat).coefficient)).trans (congrArg diagonal (funext (placedCoefficient_eq q j)))

/-- The physical computation of a directly placed phase agrees with the
phase instruction of the axis- and batch-tagged block program. -/
theorem gateMatrix_phase {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
    (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
    (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
    (i : Fin m) (j : Fin 15) (op : Inst) (ht : op.1.length ∈ phaseTags) (bits : ℕ) :
    let b := Fintype.card (Spectators a c i)
    let q := SlotQuery.fromInst (a i) (k i) bits op
    let addr := BatchWord.axisLayout a c spectator i
    BatchWord.gateMatrix a c k spectator har hborrow (i,j,op) =
      diagonal (fun p => placedCoefficient q (first b j) (size b j)
        (addr p).1.val (finSumFinEquiv (addr p).2).val) := by
  dsimp only
  rw [BatchWord.gateMatrix, placed_fixed_phase (har i) (hborrow i) j op ht bits, submatrix_diagonal_equiv]
  rfl

end
end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchPhaseRead
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading phase coefficients from actual emitted slot descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram
  AxisWord SynchronizedBorrowing PhaseTable

noncomputable section

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2))

theorem phaseAt_encode (precision : ℕ) (i : Fin m) (b : Fin 15) (x : Inst) (t : Tally) (p : Address a c) :
    let B := fiberCount a c i
    let pos := axisLayout a c spectator i p
    phaseAt a c k spectator bits precision (encode (i,b,x),t) p =
      phaseField t.length (size B b * 2^k i) (bits p).1 (bits p).2
        (placedCoefficient (SlotQuery.fromInst (a i) (k i) precision x) (first B b) (size B b)
          pos.1.val (finSumFinEquiv pos.2).val) := by
  change phaseAt a c k spectator bits precision (encode (i,b,x),t) p =
    typedPhase a c k spectator bits precision i b x t p
  simp [phaseAt, encode, i.isLt, b.isLt]

variable (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
  (he : Even (Fintype.card (Address a c)))

private theorem lower_phaseAt (precision : ℕ) (i : Fin m) (b : Fin 15) (x : Inst)
    (hx : x ∈ fixedWord (tally (k i))) (z : SlotDescriptor)
    (hz : z ∈ lower (encode (i,b,x))) (hk : slotKind z = .diagonal) :
    (decodeSlot a c k spectator har hborrow bits he z).matrix bits =
      diagonal (phaseAt a c k spectator bits precision z) := by
  by_cases h10 : x.1.length = 10
  · have hL : lower (encode (i,b,x)) = microcode.map (fun t => (encode (i,b,x),t)) := by
      simp [lower, encode, h10]
    rw [hL] at hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have H (j : Fin 3) :
        (decodeSlot a c k spectator har hborrow bits he (encode (i,b,x),tally (2*j.val+3))).matrix bits =
          diagonal (phaseAt a c k spectator bits precision (encode (i,b,x),tally (2*j.val+3))) := by
      rw [decode_routed_phase]
      apply congrArg diagonal
      funext p
      rw [phaseAt_encode]
      fin_cases j <;> rfl
    simp only [microcode, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h <;> subst t
    all_goals first | contradiction | exact H 0 | exact H 1 | exact H 2
  · have hL : lower (encode (i,b,x)) = [(encode (i,b,x),[])] := by simp [lower, encode, h10]
    rw [hL,List.mem_singleton] at hz
    subst z
    have hphase : x.1.length ∈ phaseTags := by
      obtain h | h | h | h := fixedWord_tag _ hx
      · exact h
      all_goals simp [slotKind, encode, instructionKind, h] at hk
    rw [decode_direct_matrix _ _ _ _ _ _ _ _ _ h10, PhaseTable.gateMatrix_phase _ _ _ _ _ _ _ _ _ hphase precision]
    congr 1
    funext p
    rw [phaseAt_encode]
    rfl

/-- Every actual local diagonal descriptor agrees at every address with the
numeric phase lookup. -/
theorem decode_phaseAt (precision : ℕ) (z : SlotDescriptor)
    (hz : z ∈ localSlots (block (List.ofFn fun i => tally (k i)))) (hk : slotKind z = .diagonal) :
    (decodeSlot a c k spectator har hborrow bits he z).matrix bits =
      diagonal (phaseAt a c k spectator bits precision z) := by
  rw [localSlots,block_eq_typed] at hz
  obtain ⟨d,hd,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨⟨i,b,x⟩,hg,rfl⟩ := List.mem_map.mp hd
  obtain ⟨i',_,hi⟩ := List.mem_flatMap.mp hg
  obtain ⟨b',_,hb⟩ := List.mem_flatMap.mp hi
  obtain ⟨x',hx,h⟩ := List.mem_map.mp hb
  cases h
  exact lower_phaseAt a c k spectator bits har hborrow he precision i b x hx z hz hk

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionBatchPhaseRead
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the scalar coefficient selected by a physical microinstruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Staff Strip Carry ShortFourier.BatchWord

variable {J : Type} {s : Regime J} {precision micro activeCount n : J → ℕ}

private theorem eqMicro (M : Realizes s micro) (t : ℕ) : Classified s (fun j => micro j = t) := by
  have D := (M.minused (.fix t)).plus ((Realizes.fix t).minused M)
  have H := D.below (.fix 1)
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  apply propext
  omega

/-- Compute the round of the addressed routed phase from the microinstruction number. -/
theorem phaseRound_figure (M : Realizes s micro) :
    Figure s (fun j => (phaseRound (micro j)).val) := by
  have R := (Figure.natural 0).variant ((Figure.natural 1).variant (.natural 2) (eqMicro M 5)) (eqMicro M 3)
  convert R using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  by_cases h : micro j = 3 <;> by_cases h' : micro j = 5 <;> simp [phaseRound, h, h']

/-- Dispatch directly from the stream's microinstruction field. The direct
case uses the placed table; routed diagonal slots use the active/idle coefficients. -/
theorem Prepared.phaseField (P : Realizes s precision) (M : Realizes s micro) (V : Figure s activeCount)
    (bit : J → Fin 2) (pair : (j : J) → Fin (n j))
    (B : Figure s (fun j => (bit j).val)) (Q : Figure s (fun j => (pair j).val))
    {placed : J → ℂ} (Z : Prepared s precision placed) :
    Prepared s precision (fun j => phaseField (micro j) (activeCount j) (bit j) (pair j) (placed j)) :=
  Prepared.conditional (eqMicro M 0) Z
    (Prepared.routedWalsh P (fun j => phaseRound (micro j)) bit pair (phaseRound_figure M) B Q V)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridLocalRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting a local block field from a phase-table rank

The box header contains unary axis widths and cyclic orders. Its density
bounds each unary padded axis size by twice its order, and every synchronized
block has at most seven axes. Thus local radix products below are produced in
polynomial setup time on these headers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Carry Staff Strip SynchronizedBlocks BoxFin

variable {I : Type} {s : Regime I}

/-- Compute the actual padded radix of every field, grouped into the precise
four-to-seven-axis blocks in the synchronized descriptor. -/
theorem groupedRadices {k l : I → ℕ} {b : I → List (ℕ × ℕ)} (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i))
    (header : s.Has (fun i => (b i).map (fun p => (tally p.1, tally p.2)))) :
    s.Has (fun i => List.ofFn (fun j : Fin ((b i).length/4) => List.ofFn
      (fun t : Fin (count j) => tally (2^((b i).get (axis j t)).1)))) := by
  have cells := header.thenDo (Poly.maps _ CRTTable.padded_poly)
  have rows := cells.thenDo (ShortFourier.BatchWord.group_poly (X := Tally))
  convert rows using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  have cellEq : List.map CRTTable.padded ((b i).map (fun p => (tally p.1, tally p.2))) =
      List.ofFn (fun j => tally (2^((b i).get j).1)) := by
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem, CRTTable.padded, tally_length]
      rw [min_eq_left (CRTTable.axis_half_full (hb i) (List.getElem_mem (l := b i) (n := j) (by simpa using hj)))]
  rw [cellEq, ShortFourier.BatchWord.group_eq]

/-- Select the active block, compute the product of all preceding local
radices, and read its selected axis radix. The prefix product is the
place value used when extracting the selected field in LSF tape order. -/
theorem blockExtractionRulers {k l : I → ℕ} {b : I → List (ℕ × ℕ)}
    (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i))
    (header : s.Has (fun i => (b i).map (fun p => (tally p.1,tally p.2))))
    (j : ∀ i, Fin ((b i).length/4)) (t : ∀ i, Fin (count (j i)))
    (J : Realizes s (fun i => (j i).val)) (T : Realizes s (fun i => (t i).val)) :
    let rad i (u : Fin (count (j i))) := 2^((b i).get (axis (j i) u)).1
    Realizes s (fun i => ((List.ofFn (rad i)).take (t i).val).prod) ∧
      Realizes s (fun i => rad i (t i)) ∧ Realizes s (fun i => blockRadix (b i) (j i)) := by
  let rad i (u : Fin (count (j i))) := 2^((b i).get (axis (j i) u)).1
  let row i := List.ofFn (fun u => tally (rad i u))
  have rows := groupedRadices hb header
  have block : s.Has row := by
    have h := (Regime.Has.pair rows J).ez (Iter.facile ([] : List Tally))
    simpa only [Realizes, Function.comp_apply, Staff.box, Iter.entry] using h
  have pre : s.Has (fun i => (row i).take (t i).val) := by
    have h := (Regime.Has.pair T block).ez (easy_cut Easy.identity).fstCompose
    simpa [cutLists,Staff.box] using h
  have bound i : (row i).length ≤ 7 := by simpa [row] using (count_bounds (j i)).2
  have all_eq i : (row i).map List.length = List.ofFn (rad i) := by
    simp [row,List.map_ofFn,Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · have h := boundedProduct 7 pre
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    have hlen : ((row i).take (t i).val).length ≤ 7 :=
      (List.length_take_le ..).trans ((t i).isLt.le.trans (count_bounds (j i)).2)
    rw [List.take_of_length_le hlen, List.map_take, all_eq]
  · have h := (Regime.Has.pair block T).ez (Iter.facile ([] : Tally))
    change s.Has (fun i => tally (rad i (t i)))
    simpa only [Function.comp_apply, Staff.box, row, Iter.entry] using h
  · have h := boundedProduct 7 block
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    simp [List.take_of_length_le (bound i), all_eq, Fin.prod_ofFn, rad, blockRadix]

/-- The cyclic order read from the same field is the occupied range used by
the borrowing lookup and the short-transform opcode. -/
theorem selectedAxisOrder {b : I → List (ℕ × ℕ)}
    (header : s.Has (fun i => (b i).map (fun p => (tally p.1,tally p.2))))
    (j : ∀ i, Fin ((b i).length/4)) (t : ∀ i, Fin (count (j i)))
    (J : Realizes s (fun i => (j i).val)) (T : Realizes s (fun i => (t i).val)) :
    Realizes s (fun i => ((b i).get (axis (j i) (t i))).2) := by
  have a : Realizes s (fun i => (axis (j i) (t i)).val) := ((Realizes.fix 4).times J).plus T
  have read := (Regime.Has.pair header a).ez (Iter.facile (([],[]) : Tally × Tally))
  have lookup := read.ez Easy.snd
  change s.Has (fun i => tally ((b i).get (axis (j i) (t i))).2)
  convert lookup using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  change tally ((b i).get (axis (j i) (t i))).2 =
    (Iter.pick (([],[]) : Tally × Tally) ((b i).map (fun p => (tally p.1,tally p.2)), tally (axis (j i) (t i)).val)).2
  rw [Iter.search _ _ _ (by simp), List.getElem_map]
  rfl

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridInstruction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a given synchronized phase gate on its physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff BoxFin SynchronizedBlocks SynchronizedBorrowing
open ShortFourier ShortFourier.BatchWord ShortFourier.AxisWord

variable {k l : ℕ} {b : List (ℕ × ℕ)}

/-- A single setup program produces the phase at the chosen physical block
rank from unary box, instruction and rank data. -/
theorem prepareBlockInstruction {I : Type} {s : Regime I} {k l bits : I → ℕ} {b : I → List (ℕ × ℕ)}
    (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i))
    (header : s.Has (fun i => (b i).map (fun p => (tally p.1, tally p.2))))
    (j : ∀ i, Fin ((b i).length/4)) (t : ∀ i, Fin (count (j i))) (batch : I → Fin 15)
    (op : I → Inst) (q : ∀ i, Fin (blockRadix (b i) (j i)))
    (J : Realizes s (fun i => (j i).val)) (T : Realizes s (fun i => (t i).val))
    (B : Realizes s (fun i => (batch i).val)) (P : Realizes s bits) (Op : s.Has op)
    (Q : Realizes s (fun i => (q i).val)) :
    Prepared s bits (fun i =>
      letI := modulus_neZero (hb i)
      instructionPhase (hb i) (j i) (t i) (batch i) (op i) (bits i)
        ((blockAddressRank (hb i) (j i)).symm (q i))) := by
  let rad i := blockFieldRadix (b i) (j i)
  let a i := BoxFin.modulus (b i) (axis (j i) (t i))
  let p i := CRT.«prefix» (rad i) (t i)
  obtain ⟨pr,axisRad,total⟩ := blockExtractionRulers hb header j t J T
  have pre : Realizes s p := by
    simp only [p,FieldSplit.prefix_take]
    exact pr
  have ar : Realizes s (fun i => rad i (t i)) := axisRad
  have occ : Realizes s a := selectedAxisOrder header j t J T
  have prog := prepareInstructionBatch occ (fun i => selectedPos (hb i) (j i) (t i))
    P Op (total.dividing ar) B (FieldSplit.row_realizes pre ar Q) (FieldSplit.col_realizes pre ar Q)
  convert prog using 2
  all_goals try with_reducible_and_instances rfl
  rename_i i
  let _ := modulus_neZero (hb i)
  let x := (blockAddressRank (hb i) (j i)).symm (q i)
  obtain ⟨hf,hg⟩ := blockAxisLayout_fields (hb i) (j i) (t i) x
  rw [show blockAddressRank (hb i) (j i) x = q i from Equiv.apply_symm_apply ..] at hf hg
  dsimp only [x] at hf hg
  dsimp only [instructionPhase]
  rw [hf, hg, blockSpectatorQuotient (hb i) (j i) (t i)]

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualBlockPhase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a phase for an actual local descriptor and packed address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Carry BoxFin SynchronizedBlocks ShortFourier ShortFourier.BatchWord

theorem actualBlockPhase_unit {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
    (j : Fin (box.length/4)) (precision : ℕ) (z : SlotDescriptor) (x : BlockAddress (BoxAxis box) j) :
    ‖actualBlockPhase hb j precision z x‖ = 1 := by
  dsimp only [actualBlockPhase, phaseAt]
  split
  · split
    · unfold typedPhase phaseField
      split
      · exact placedCoefficient_unit ..
      · exact RoutedWalsh.table_norm ..
    · simp
  · simp

variable {I : Type} {s : Regime I} {k l precision : I → ℕ} {box : I → List (ℕ × ℕ)}
    (hb : ∀ i, BoxShape.Valid (k i) (l i) (box i))
    (header : s.Has (fun i => (box i).map (fun p => (tally p.1,tally p.2))))
    (j : ∀ i, Fin ((box i).length/4)) (J : Realizes s (fun i => (j i).val))

private theorem hasLength {u : I → Tally} (U : s.Has u) : Realizes s (fun i => (u i).length) := by
  simpa only [Realizes, Function.comp_def, Staff.box, recover_tally] using U

include hb header J in
private theorem count_realizes : Realizes s (fun i => count (j i)) := by
  have picks := (Regime.Has.pair (groupedRadices hb header) J).ez (Iter.facile ([] : List Tally))
  let row (i : I) := List.ofFn (fun t : Fin (count (j i)) => tally (2 ^ ((box i).get (axis (j i) t)).1))
  have rows : s.Has row := by simpa only [Realizes, Function.comp_apply, Staff.box, Iter.entry] using picks
  have C := hasLength (rows.ez (Easy.ruler Easy.identity))
  simpa [Function.comp_def, row] using C

include header J in
/-- The physical selector and remaining pair number are direct mixed-radix
readouts of the same packed rank used to enumerate the block on tape. -/
private theorem numbered_realizes (q : ∀ i, Fin (blockRadix (box i) (j i)))
    (Q : Realizes s (fun i => (q i).val)) :
    let physical i :=
      letI := modulus_neZero (hb i)
      numberedBits (hb i) (j i) ((blockAddressRank (hb i) (j i)).symm (q i))
    Realizes s (fun i => (physical i).1.val) ∧ Realizes s (fun i => (physical i).2.val) := by
  let _ (i : I) := modulus_neZero (hb i)
  let low i := lowRadix (box := box i) (j i)
  have f := (blockExtractionRulers hb header j (fun i => firstAxis (j i)) J (Realizes.fix 0)).2.1
  have L := f.dividing (Realizes.fix 2)
  have H (i : I) : 2 ^ ((box i).get (axis (j i) (firstAxis (j i)))).1 / 2 = low i := by
    change blockFieldRadix (box i) (j i) (firstAxis (j i)) / 2 = _
    rw [firstRadix_eq (hb i), Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have Low : Realizes s low := by simpa only [H] using L
  have hbq i := numberedBits_fields (hb i) (j i) ((blockAddressRank (hb i) (j i)).symm (q i))
  dsimp only
  constructor
  · convert FieldSplit.col_realizes Low (Realizes.fix 2) Q using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    simpa only [Equiv.apply_symm_apply, low] using (hbq i).1
  · convert FieldSplit.row_realizes Low (Realizes.fix 2) Q using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    simpa only [Equiv.apply_symm_apply, low] using (hbq i).2

include header J in
/-- Prepare the scalar from the actual box header, block number, descriptor
and packed local address. Malformed fields require only the unit coefficient. -/
theorem prepareActualBlockPhase (z : I → SlotDescriptor) (q : ∀ i, Fin (blockRadix (box i) (j i)))
    (Z : s.Has z) (Q : Realizes s (fun i => (q i).val)) (P : Realizes s precision) :
    Prepared s precision (fun i =>
      letI := modulus_neZero (hb i)
      actualBlockPhase (hb i) (j i) (precision i) (z i) ((blockAddressRank (hb i) (j i)).symm (q i))) := by
  let I₀ i := (z i).1.1.length
  let B₀ i := (z i).1.2.1.length
  let op i := (z i).1.2.2
  let T₀ i := (z i).2.length
  have A : Realizes s I₀ := hasLength ((Z.ez Easy.fst).ez Easy.fst)
  have B : Realizes s B₀ := hasLength (((Z.ez Easy.fst).ez Easy.snd).ez Easy.fst)
  have O : s.Has op := ((Z.ez Easy.fst).ez Easy.snd).ez Easy.snd
  have M : Realizes s T₀ := hasLength (Z.ez Easy.snd)
  let t (i : I) : Fin (count (j i)) := ⟨I₀ i % count (j i), Nat.mod_lt _ (by have := (count_bounds (j i)).1; omega)⟩
  let batch (i : I) : Fin 15 := ⟨B₀ i % 15,Nat.mod_lt _ (by decide)⟩
  have dims := count_realizes hb header j J
  have T : Realizes s (fun i => (t i).val) := A.rem dims
  have batchN : Realizes s (fun i => (batch i).val) := B.rem (.fix 15)
  have direct := prepareBlockInstruction hb header j t batch op q J T batchN P O Q
  let _ (i : I) := modulus_neZero (hb i)
  let axisSize (i : I) := BoxFin.modulus (box i) (axis (j i) (t i))
  let rows (i : I) := Fintype.card (Spectators (fun x => BoxFin.modulus (box i) (axis (j i) x))
    (fun x => padding (box i) (axis (j i) x)) (t i))
  have occ : Realizes s axisSize := selectedAxisOrder header j t J T
  have widths : Realizes s (fun i => paddedLog (axisSize i)) :=
    (Figure.of_spoken (((Realizes.fix 2).times occ).minused (.fix 1))).short_log
  have EX := blockExtractionRulers hb header j t J T
  have C : Realizes s rows := by
    have hrows (i : I) := blockSpectatorQuotient (hb i) (j i) (t i)
    simp only [rows, hrows]
    exact EX.2.2.dividing EX.2.1
  have activeCount := (Figure.of_spoken (SynchronizedBorrowing.size_realizes C batchN)).multiplied
    ((Figure.natural 2).repeated widths)
  let addr i := (blockAddressRank (hb i) (j i)).symm (q i)
  let pairBits i := numberedBits (hb i) (j i) (addr i)
  have fields := numbered_realizes hb header j J q Q
  have inside := Prepared.phaseField P M activeCount (fun i => (pairBits i).1) (fun i => (pairBits i).2)
    (Figure.of_spoken fields.1) (Figure.of_spoken fields.2) direct
  have full := Prepared.conditional (A.below dims) (Prepared.conditional (B.below (.fix 15)) inside (Prepared.one P)) (Prepared.one P)
  convert full using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  by_cases ha : I₀ i < count (j i)
  · by_cases hbatch : B₀ i < 15
    · have ht : t i = ⟨I₀ i,ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
      have hB : batch i = ⟨B₀ i,hbatch⟩ := Fin.ext (Nat.mod_eq_of_lt hbatch)
      simp only [ha,hbatch,ite_true, if_true]
      unfold actualBlockPhase phaseAt
      simp only [show (z i).1.1.length < count (j i) from ha, dite_true,
        show (z i).1.2.1.length < 15 from hbatch]
      rw [← ht, ← hB]
      rfl
    · change (z i).1.1.length < count (j i) at ha
      change ¬ (z i).1.2.1.length < 15 at hbatch
      simp [actualBlockPhase, phaseAt, I₀, B₀, ha, hbatch]
  · change ¬ (z i).1.1.length < count (j i) at ha
    simp [actualBlockPhase, phaseAt, I₀, ha]

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionBoxPhaseInputs
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the finite iteration domains used by a canonical box phase pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Staff Strip BoxFin SynchronizedBlocks

variable {I : Type} {s : Regime I} {k l : I → ℕ} {b : I → List (ℕ × ℕ)}

/-- The unary global width produces the physical width and order of every
axis of the canonical box through its uniform coprime-parameter algorithm. -/
theorem generatedBoxHeader (K : Realizes s k) :
    s.Has (fun i ↦ (CoprimeBox.box (k i)).map (fun p ↦ (tally p.1,tally p.2))) := by
  have h := K.thenDo BoxProgram.encoded_poly
  simpa only [BoxProgram.encoded, Function.comp_def, Staff.box,tally_length] using h

/-- Counting the descriptor entries gives the number of synchronized blocks. -/
theorem blockCountAvailable (H : s.Has (fun i ↦ (b i).map (fun p ↦ (tally p.1,tally p.2)))) :
    Realizes s (fun i ↦ (b i).length/4) := by
  have e : Easy (fun x : List (Tally × Tally) ↦ x.map (fun _ ↦ ())) := by fun_prop
  have ready := H.ez e
  have L : Realizes s (fun i ↦ (b i).length) := by
    simpa only [Realizes,Function.comp_def,Staff.box,tally,List.map_const',List.length_map] using ready
  exact L.dividing (.fix 4)

/-- At the block-enumeration header the length of its local phase table is
the computed product of at most seven unary padded radices. -/
theorem blockRadixAvailable (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i))
    (H : s.Has (fun i ↦ (b i).map (fun p ↦ (tally p.1,tally p.2))))
    (D : Realizes s (fun i ↦ (b i).length/4)) :
    Realizes (signal _ D) (fun t : Across (fun i ↦ (b i).length/4) ↦ blockRadix (b t.1) t.2) := by
  let n i := (b i).length/4
  have lifted := sendRoof n D _ H
  exact (blockExtractionRulers (s := signal n D) (fun t : Across n ↦ hb t.1) lifted
    (fun t ↦ t.2) (fun t ↦ firstAxis t.2) (floor_ n D) (.fix 0)).2.2

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotSchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading scalar actions from physical synchronized instruction rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff SynchronizedLayers.ScheduleProgram

variable {I X : Type} [Codec X] {s : Regime I} {bits : I → ℕ}

/-- A synchronized block with no instruction acts by a unit coefficient.
The construction reads the encoded option and runs the corresponding scalar
evaluation for any payload actually supplied by the stage. -/
theorem Prepared.optional (P : Realizes s bits) (default : X) {op : I → Option X} (O : s.Has op)
    (f : I → X → ℂ)
    (phase : ∀ (v : I → X), s.Has v → Prepared s bits (fun j ↦ f j (v j))) :
    Prepared s bits (fun j ↦ (op j).elim 1 (f j)) := by
  have flag : s.Has (fun j ↦ (op j).isSome) := by
    have found := O.ez (easyOption false (fun _ : X ↦ true) (Easy.const _))
    convert found using 2
    all_goals try with_reducible_and_instances rfl
    rename_i j
    cases op j <;> rfl
  have operand := O.ez (easyOption default id Easy.identity)
  have result := Prepared.branch flag (phase _ operand) (Prepared.one P)
  convert result using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  cases op j <;> rfl

/-- Both the selected action and the orientation can be supplied to local
phase setup by scanning the very schedule that is executed. -/
theorem directedQueryAvailable {plan : I → List (Bool × Row X)} {stage block : I → ℕ}
    (H : s.Has plan) (T : Realizes s stage) (B : Realizes s block) :
    s.Has (fun j ↦ directedQuery (plan j) (stage j) (block j)) := by
  have row := headerElement (false, (false,false), []) H T
  exact (row.ez Easy.fst).pair (readBlockAvailable (row.ez Easy.snd) B)

/-- The global orientation on the schedule conjugates the chosen local
coefficient; empty block fields and missing rows are identity phases. -/
theorem prepareDirectedQuery {plan : I → List (Bool × Row X)} {stage block : I → ℕ}
    (P : Realizes s bits) (d : X) (H : s.Has plan) (T : Realizes s stage) (B : Realizes s block)
    (f : I → X → ℂ)
    (phase : ∀ (v : I → X), s.Has v → Prepared s bits (fun j ↦ f j (v j))) :
    Prepared s bits (fun j ↦
      let query := directedQuery (plan j) (stage j) (block j)
      adjointValue query.1 (query.2.elim 1 (f j))) := by
  have result := directedQueryAvailable H T B
  exact Prepared.adjoint (result.ez Easy.fst) (Prepared.optional P d (result.ez Easy.snd) f phase)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDirectedSlot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase queries from the generated forward or inverse block schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff ShortFourier.BatchWord

/-- The serialized physical schedule is generated from just the global address
width and its direction bit in the same setup regime as its coefficient rows. -/
theorem prepareScheduledBlock {I : Type} {s : Regime I} {k stage block bits : I → ℕ}
    {inverse : I → Bool} (K : Realizes s k) (F : s.Has inverse)
    (P : Realizes s bits) (T : Realizes s stage) (B : Realizes s block)
    (f : I → SlotDescriptor → ℂ)
    (payload : ∀ (v : I → SlotDescriptor), s.Has v → Prepared s bits (fun j ↦ f j (v j))) :
    Prepared s bits (fun j ↦
      let query := directedQuery (directedPlan (inverse j,tally (k j))) (stage j) (block j)
      adjointValue query.1 (query.2.elim 1 (f j))) := by
  have H := (Regime.Has.pair F K).thenDo directedPlan_poly
  exact prepareDirectedQuery P (([],[],ShortFourier.AxisWord.inst 0),[]) H T B f payload

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualPhasePass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of a generated synchronized phase row on the canonical full array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin SynchronizedBlocks PhaseTable ShortFourier
  ShortFourier.BatchWord

theorem scheduledBlockPhase_unit {k : ℕ} (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (inverse : Bool) (stage : ℕ) (j : Fin ((CoprimeBox.box k).length/4))
    (x : BlockAddress (BoxAxis (CoprimeBox.box k)) j) :
    ‖scheduledBlockPhase h inverse stage j x‖ = 1 := by
  unfold scheduledBlockPhase
  obtain ⟨b,o⟩ := directedQuery (directedPlan (inverse,tally k)) stage j.val
  cases b <;> cases o <;> simp [adjointValue, actualBlockPhase_unit]

attribute [local irreducible] componentBits fractionBits guardedK Prepared Nat.clog

/-- One framed program computes the chosen row of the forward or inverse
canonical box schedule, builds every local coefficient and its tensor
products, and applies this diagonal to the full fixed-point array. The only
setup inputs are the address width, direction and stage. -/
theorem actualBoxPhasePass {I : Type} {s : Regime I} {k stage : I → ℕ} {inverse : I → Bool}
    (K : Realizes s k) (F : s.Has inverse) (T : Realizes s stage)
    (hb : ∀ i, BoxShape.Valid (k i) (BoxScale.width (k i)) (CoprimeBox.box (k i)))
    (hd : ∀ i, 4 ≤ (CoprimeBox.box (k i)).length)
    (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2:ℝ)^(13*k i)) :
    ∃ (setup : I → ℕ) (out : (i : I) → Fin (2^k i) → Record (k i))
      (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (scheduledBlockPhase (hb i) (inverse i) (stage i)) z‖ = 1),
      Dom s.scale setup ∧
      Space.BoundedTask (fun i ↦ setup i+(2^k i+1)*GridTask.recordCost (k i))
        (fun i ↦ setup i+(2^k i+1)*(k i+1))
        (fun i ↦ .fork (s.header i) (send (List.ofFn fun z ↦ Dusk.mark (x i z))))
        (fun i ↦ .fork (s.header i) (send (List.ofFn fun z ↦ Dusk.mark (out i z)))) ∧
      ∀ i, ‖recordArray (out i) - phaseLayerIsometry
        (blockCoefficient (hb i) (hd i) (scheduledBlockPhase (hb i) (inverse i) (stage i)))
        (hu i) (recordArray (x i))‖ ≤ 1/(2:ℝ)^(50*k i) := by
  let b i := CoprimeBox.box (k i)
  let d i := (b i).length/4
  have H := generatedBoxHeader K
  have D : Realizes s d := blockCountAvailable H
  let n (i : Across d) := blockRadix (b i.1) i.2
  have N : Realizes (signal d D) n := blockRadixAvailable hb H D
  apply preparedSynchronizedPhasePass_q684 s k _ b hb hd
    (fun i ↦ scheduledBlockPhase (hb i) (inverse i) (stage i))
    (fun i ↦ scheduledBlockPhase_unit (hb i) (inverse i) (stage i)) K D N _ x hk hx
  let r := signal n N
  let p (i : Across n) := 70*guardedK (k i.1.1)+3
  have K' := landing n N _ (landing d D _ K)
  have G : Realizes r (fun i : Across n ↦ guardedK (k i.1.1)) := by
    unfold guardedK
    exact ((Realizes.fix 2).times K').plus (.fix 1)
  have P : Realizes r p := ((Realizes.fix 70).times G).plus (.fix 3)
  have F' := sendRoof n N _ (sendRoof d D _ F)
  have T' := landing n N _ (landing d D _ T)
  have B := landing n N _ (floor_ d D)
  let phase (i : Across n) (z : SlotDescriptor) :=
    letI := modulus_neZero (hb i.1.1)
    actualBlockPhase (hb i.1.1) i.1.2 (p i) z ((blockAddressRank (hb i.1.1) i.1.2).symm i.2)
  apply prepareScheduledBlock (s := r) K' F' P T' B phase
  intro v V
  exact prepareActualBlockPhase (fun i : Across n ↦ hb i.1.1)
    (sendRoof n N _ (sendRoof d D _ H)) (fun i ↦ i.1.2) B v (fun i ↦ i.2) V (floor_ n N) P

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualPhaseClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and visited cells of the released canonical phase pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin SynchronizedBlocks PhaseTable ShortFourier PhysicalWalsh
open Filter

/-- Charge a polynomial descriptor computation to one full-array pass without
changing its framed register program or its linear-space estimate. -/
theorem absorbArraySetup {I : Type} {k setup time space : I → ℕ} {input output : I → Tree}
    (poly : Dom k setup) (ht : ∀ i, 2^k i ≤ time i) (hs : ∀ i, 2^k i ≤ space i)
    (run : Space.BoundedTask (fun i ↦ setup i+time i) (fun i ↦ setup i+space i) input output) :
    Space.BoundedTask time space input output := by
  obtain ⟨A,cap⟩ := setup_le_array poly
  have cover (i : I) (b : ℕ) (hb : 2^k i ≤ b) : setup i+b+1 ≤ (A+1)*(b+1) := by
    have he := (cap i).trans (Nat.mul_le_mul_left A hb)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  exact run.bound (A+1) (A+1) (fun i ↦ cover i (time i) (ht i))
    (fun i ↦ cover i (space i) (hs i))

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution from the phase ticket used by the layer interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin PhaseTable ShortFourier.BatchWord

/-- Given only the physical row ticket and a flat array, one framed program
retains the ticket and returns the phase-transformed array. All setup and
all copies are included in the stated clock and space. -/
theorem phaseTicketPass {I : Type} (k stage : I → ℕ) (inverse : I → Bool)
    (inside : ∀ i, stage i < (directedPlan (inverse i,tally (k i))).length)
    (hb : ∀ i, BoxShape.Valid (k i) (BoxScale.width (k i)) (CoprimeBox.box (k i)))
    (hd : ∀ i, 4 ≤ (CoprimeBox.box (k i)).length)
    (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2:ℝ)^(13*k i)) :
    ∃ (out : (i : I) → Fin (2^k i) → Record (k i))
      (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (scheduledBlockPhase (hb i) (inverse i) (stage i)) z‖ = 1),
      Space.BoundedTask (fun i ↦ (2^k i+1)*GridTask.recordCost (k i))
        (fun i ↦ (2^k i+1)*(k i+1))
        (fun i ↦ .fork (send (phaseStageTicket (k i) (inverse i) (stage i) (inside i)))
          (send (List.ofFn fun z ↦ Dusk.mark (x i z))))
        (fun i ↦ .fork (send (phaseStageTicket (k i) (inverse i) (stage i) (inside i)))
          (send (List.ofFn fun z ↦ Dusk.mark (out i z)))) ∧
      ∀ i, ‖recordArray (out i) - phaseLayerIsometry
        (blockCoefficient (hb i) (hd i) (scheduledBlockPhase (hb i) (inverse i) (stage i)))
        (hu i) (recordArray (x i))‖ ≤ 1/(2:ℝ)^(50*k i) := by
  let s := phaseTicketRegime k stage inverse inside
  have H : s.Has (fun i ↦ phaseStageTicket (k i) (inverse i) (stage i) (inside i)) := Regime.self
  have p := H.ez Easy.snd
  have K : Realizes s k := p.ez Easy.fst
  have F : s.Has inverse := (p.ez Easy.snd).ez Easy.fst
  have T : Realizes s stage := (p.ez Easy.snd).ez Easy.snd
  obtain ⟨setup,out,hu,poly,run,err⟩ := actualBoxPhasePass K F T hb hd x hk hx
  have budget (i : I) (c : ℕ) (h : 0 < c) : 2^k i ≤ (2^k i+1)*c :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ h)
  have complete := absorbArraySetup (k := k) poly
    (fun i ↦ budget i (GridTask.recordCost (k i)) (by unfold GridTask.recordCost; positivity))
    (fun i ↦ budget i (k i+1) (Nat.succ_pos _)) run
  exact ⟨out, hu, complete, err⟩

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPhaseRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual scanned phase row equals the scheduled Fourier layer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication.Code SynchronizedBlocks SynchronizedPadding SynchronizedLayers
open SynchronizedLayers.ScheduleProgram BoxFin PhaseTable FixedPoint
open scoped Matrix

noncomputable section

variable {k : ℕ} [∀ i, NeZero (BoxFin.modulus (CoprimeBox.box k) i)]
    (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))

private theorem phase_rowTensor {dir : Bool} (r : Bool × Row SlotDescriptor)
    (hr : r ∈ directedPlan (dir,tally k)) (hk : r.2.1 = kindCode .diagonal) (precision : ℕ) :
    rowMatrix (fun j z => (boxSlot (physicalLayout h) j z).matrix ((physicalLayout h).bits j)) r.2 =
      Matrix.diagonal (fun y => ∏ j, (readBlock r.2 j.val).elim 1 (fun z => actualBlockPhase h j precision z (y j))) := by
  let C (j : Fin ((CoprimeBox.box k).length/4)) (x : BlockAddress (BoxAxis (CoprimeBox.box k)) j) :=
    (readBlock r.2 j.val).elim 1 (fun z => actualBlockPhase h j precision z x)
  have eqn (j : Fin ((CoprimeBox.box k).length/4)) :
      ((readBlock r.2 j.val).map (fun z => (boxSlot (physicalLayout h) j z).matrix ((physicalLayout h).bits j))).getD 1 =
        diagonal (C j) := by
    cases hz : readBlock r.2 j.val with
    | none => simp [C,hz]
    | some z =>
      obtain ⟨hz',hk'⟩ := directed_read_spec hr j hz
      simp only [C,hz,Option.map_some,Option.getD_some,Option.elim_some]
      exact decode_phaseAt _ _ _ _ _ _ _ _ precision z hz' (kindCode_injective (hk'.trans hk))
  unfold rowMatrix
  rw [funext eqn, tensorMatrix_diagonal]

private theorem directed_diagonal {A S : Type} [Fintype S] [DecidableEq A]
    (flag : Bool) (f : S → A → ℂ) :
    (if flag then (diagonal (fun x => ∏ j, f j x))ᴴ else diagonal (fun x => ∏ j, f j x)) =
      diagonal (fun x => ∏ j, adjointValue flag (f j x)) := by
  cases flag <;> simp [adjointValue, diagonal_conjTranspose]

/-- Undo grouping: the directed layer is diagonal, with exactly one present
or idle phase coefficient per block and the direction chosen by the tape. -/
theorem boxRow_phase {dir : Bool} (hd : 4 ≤ (CoprimeBox.box k).length) (r : Bool × Row SlotDescriptor)
    (hr : r ∈ directedPlan (dir,tally k)) (hk : r.2.1 = kindCode .diagonal) (precision : ℕ) :
    boxRow (physicalLayout h) hd r =
      diagonal (fun x => ∏ j, adjointValue r.1
        ((readBlock r.2 j.val).elim 1 (fun z => actualBlockPhase h j precision z (regroup hd _ x j)))) := by
  rw [boxRow, phase_rowTensor h r hr hk precision, directed_diagonal, submatrix_diagonal_equiv]
  rfl

/-- On the flat physical address array the generated diagonal program applies
exactly the coefficients of this indexed row, including all idle blocks. -/
theorem flat_phaseRow {dir : Bool} (hd : 4 ≤ (CoprimeBox.box k).length)
    (t : Fin (directedPlan (dir,tally k)).length)
    (tag : (directedPlan (dir,tally k))[t.val].2.1 = kindCode .diagonal) :
    (boxRow (physicalLayout h) hd (directedPlan (dir,tally k))[t.val]).submatrix
      (recordIndex h).symm (recordIndex h).symm =
        diagonal (blockCoefficient h hd (scheduledBlockPhase h dir t.val)) := by
  have hr := List.getElem_mem (l := directedPlan (dir,tally k)) t.isLt
  rw [boxRow_phase h hd _ hr tag (70*guardedK k+3), submatrix_diagonal_equiv]
  apply congrArg diagonal
  funext x
  simp [blockCoefficient, scheduledBlockPhase, directedQuery]

/-- The exact Euclidean isometry for this slot is the one used by the finite
precision primitive on the packed records. -/
theorem flat_phaseRow_apply {dir : Bool} (hd : 4 ≤ (CoprimeBox.box k).length)
    (t : Fin (directedPlan (dir,tally k)).length)
    (tag : (directedPlan (dir,tally k))[t.val].2.1 = kindCode .diagonal)
    (hu : ∀ j, ‖blockCoefficient h hd (scheduledBlockPhase h dir t.val) j‖ = 1)
    (x : EuclideanSpace ℂ (Fin (2^k))) :
    (boxRow (physicalLayout h) hd (directedPlan (dir,tally k))[t.val]).submatrix
      (recordIndex h).symm (recordIndex h).symm *ᵥ (fun j => x j) =
        (fun j => phaseLayerIsometry _ hu x j) := by
  rw [flat_phaseRow h hd t tag]
  funext j
  exact Matrix.mulVec_diagonal ..

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalBoxPhase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A diagonal branch of the chronological Fourier-word interpreter

The physical command reads the emitted row ticket and preserves the operand
length while operating on the packed data. Its error is measured on the
padded Fourier axes against the exact matrix specified by the same ticket.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1400000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open ShortFourier.BatchWord SynchronizedLayers.ScheduleProgram SynchronizedPadding Matrix

/-- Reindex a numerical error bound onto the coordinates of the actual matrix row. -/
theorem transferRow {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (e : α ≃ β) (M : Matrix α α ℂ) (x y : β → Record k) (v : EuclideanSpace ℂ β)
    (matchRow : M.submatrix e.symm e.symm *ᵥ (fun j => recordArray x j) = (fun j => v j))
    {δ : ℝ} (err : ‖recordArray y - v‖ ≤ δ) :
    ‖recordArray (y ∘ e) - WithLp.toLp 2 (M *ᵥ (fun z => recordArray (x ∘ e) z))‖ ≤ δ := by
  have eq : ProductRecovery.pull e v = WithLp.toLp 2 (M *ᵥ (fun z => recordArray (x ∘ e) z)) := by
    rw [submatrix_mulVec_equiv] at matchRow
    ext a
    simpa only [ProductRecovery.pull_apply,recordArray,WithLp.ofLp_toLp,Function.comp_apply,Function.comp_def,
      Equiv.symm_apply_apply,Equiv.symm_symm] using (congrFun matchRow (e a)).symm
  rw [← eq,← ProductRecovery.pull_recordArray,← map_sub,LinearIsometryEquiv.norm_map]
  exact err

/-- The finite row index and direction select the precise matrix of this
branch, including padded local lanes whose optional descriptor is absent. -/
theorem phaseRowBranch_q684_oai {I : Type} (n stage : I → ℕ) (dir : I → Bool)
    (hn : ∀ i, 2 ≤ n i) (hb : ∀ i, Directory (n i))
    (hd : ∀ i, 4 ≤ (box (n i)).length)
    (inside : ∀ i, stage i < (directedPlan (dir i,tally (addressBits (n i)))).length)
    (tag : ∀ i, ((directedPlan (dir i,tally (addressBits (n i))))[stage i]'(inside i)).2.1 = kindCode .diagonal)
    (x : (i : I) → FixedCandidate.Array (n i))
    (hx : ∀ i, let _ := BoxFin.modulus_neZero (hb i)
      ‖recordArray (x i ∘ index (hb i))‖ ≤ (2:ℝ)^(13*addressBits (n i))) :
    ∃ out : (i : I) → FixedCandidate.Array (n i),
      BoundedTask (fun i => phaseClock (n i)) n
        (fun i => .fork (send (phaseStageTicket (addressBits (n i)) (dir i) (stage i) (inside i))) (framed (x i)))
        (fun i => framed (out i)) ∧
      ∀ i, let _ := BoxFin.modulus_neZero (hb i)
        let M := boxRow (physicalLayout (hb i)) (hd i)
          ((directedPlan (dir i,tally (addressBits (n i))))[stage i]'(inside i))
        ‖recordArray (out i ∘ index (hb i)) -
          WithLp.toLp 2 (M *ᵥ (fun z => recordArray (x i ∘ index (hb i)) z))‖ ≤ 1/(2:ℝ)^(50*addressBits (n i)) := by
  let k := fun i => addressBits (n i)
  have hk i : 1 ≤ k i := by
    have h := width_le_twice_addressBits (hn i)
    have p := width_pos (hn i)
    dsimp [k]
    omega
  have hx' i : ‖recordArray (x i)‖ ≤ (2:ℝ)^(13*k i) := by
    let _ := BoxFin.modulus_neZero (hb i)
    exact ((ProductRecovery.pull (index (hb i))).norm_map (recordArray (x i))).symm.le.trans (hx i)
  obtain ⟨out,hu,run,num⟩ := phaseTicketPass k stage dir inside hb hd x hk hx'
  refine ⟨out,?_,?_⟩
  · let header i := send (phaseStageTicket (k i) (dir i) (stage i) (inside i))
    have lin i : n i ≤ phaseClock (n i) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    have hh i : (header i).count ≤ 1920000000000*(n i+1) := by
      have hk' : k i+1 ≤ 192*n i :=
        (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans (array_volume (hn i))
      have ht := phaseStageTicket_size (k i) (dir i) (stage i) (inside i)
      change size (phaseStageTicket (k i) (dir i) (stage i) (inside i)) ≤ _
      omega
    apply framedStage n _ hn lin header 1920000000000 hh x out
    apply run.bound 193 193
    · intro i
      have cap := Nat.mul_le_mul_right (Nat.clog 2 (k i+1)+1) (array_volume (hn i))
      change (2^k i+1)*((k i+1)*(Nat.clog 2 (k i+1)+1))+1 ≤ 193*(phaseClock (n i)+1)
      change (2^k i+1)*(k i+1)*(Nat.clog 2 (k i+1)+1) ≤ 192*n i*(Nat.clog 2 (k i+1)+1) at cap
      rw [Nat.mul_assoc] at cap
      change _ ≤ 193*(n i*(Nat.clog 2 (k i+1)+1)+1)
      rw [Nat.mul_assoc 192] at cap
      omega
    · intro i
      have cap := array_volume (hn i)
      change (2^k i+1)*(k i+1)+1 ≤ 193*(n i+1)
      change (2^k i+1)*(k i+1) ≤ 192*n i at cap
      omega
  · intro i
    let _ := BoxFin.modulus_neZero (hb i)
    apply transferRow (index (hb i)) _ (x i) (out i) _ _ (num i)
    exact flat_phaseRow_apply (hb i) (hd i) ⟨stage i,inside i⟩ (tag i) (hu i) (recordArray (x i))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684_oai := @OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684_oai
