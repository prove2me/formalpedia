-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:59:10.730238+00:00
-- url     : https://prove2.me/submissions/386b0ebc-a74c-445b-a781-ff6a30ce6d86

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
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
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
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
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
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
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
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
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Definitions.hex_3c.hex_29.Def_OAIQ684N025
import Definitions.hex_0e.hex_dc.Def_OAIQ684N026

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesParallel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous execution of the compiled switches

Each full address retains an external control field. Its value selects a separate
table in each block. A physical stage permutes the packed records by sending each
record to the address obtained by applying the active local switch in every block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

open IntegerMultiplication IntegerMultiplication.Code

private theorem scatter_fold {D V A : Type*} (step : A → Equiv.Perm D)
    (s : List A) (v : D → V) (x : D) :
    (s.foldl (fun v a => scatter (step a) v) v)
      (s.foldl (fun x a => step a x) x) = v x := by
  induction s generalizing v x with
  | nil => rfl
  | cons a s ih =>
    simpa [scatter] using ih (scatter (step a) v) (step a x)

theorem packedData_run {E B V : Type*} (w : B → ℕ) (t : E → B → RawTable)
    (p : E → (b : B) → Equiv.Perm (Word (w b))) (ht : ∀ e b, RawRepresents (p e b) (t e b))
    (D : ℕ) (hw : ∀ b, w b ≤ D) (v : PackedAddress E w → V) :
    (executionOrder D).foldl (fun v a => scatter (packedStage w t a) v) v =
      scatter (controlledPerm p) v := by
  funext y
  let x := (controlledPerm p).symm y
  have hs := scatter_fold (packedStage w t) (executionOrder D) v x
  rw [packedStages_run w t p ht D hw, (controlledPerm p).apply_symm_apply y] at hs
  exact hs

end Benes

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
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalBoxPhase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPackedPermutation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effect of the grouped Beneš execution on the original register array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Matrix SynchronizedBlocks ShortFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (hd : 4 ≤ box.length)

/-- A physical Beneš network scatters. To read the source specified by the
permutation matrix, scatter according to the inverse per-block table. -/
theorem packedPermutation_reads {V : Type} (p : ∀ j, Equiv.Perm (BlockAddress (BoxAxis box) j))
    (tables : Fin (box.length/4) → Benes.RawTable)
    (rep : ∀ j, let e := blockWord hb j
      Benes.RawRepresents (e.symm.trans ((p j).symm.trans e)) (tables j))
    (D : ℕ) (hD : ∀ j, physicalWidth (box := box) j ≤ D) (v : Fin (2^k) → V) (t : Fin (2^k)) :
    let packed := packedRecord hb hd
    let run := (Benes.executionOrder D).foldl (fun arr step =>
      Benes.scatter (Benes.packedStage (physicalWidth (box := box)) (fun _ : Unit => tables) step) arr)
      (v ∘ packed.symm)
    run (packed t) = v (permutationSource hb hd p t) := by
  let bits := blockWord hb
  let p' (_ : Unit) j := (bits j).symm.trans ((p j).symm.trans (bits j))
  have H := Benes.packedData_run (physicalWidth (box := box)) (fun _ : Unit => tables) p'
    (fun _ j => rep j) D hD (v ∘ (packedRecord hb hd).symm)
  dsimp only
  rw [H]
  change v ((packedRecord hb hd).symm ((Benes.controlledPerm p').symm (packedRecord hb hd t))) = _
  congr 1
  apply (packedRecord hb hd).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · exact Subsingleton.elim ..
  · funext j
    let a := regroup hd _ ((recordIndex hb).symm t)
    change (p' () j).symm (bits j (a j)) = bits j ((regroup hd _ ((recordIndex hb).symm (permutationSource hb hd p t))) j)
    simp only [p',Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
    congr 1
    change _ = (regroup hd _ ((recordIndex hb).symm ((recordIndex hb)
      ((regroup hd _).symm ((Equiv.piCongrRight p) a))))) j
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    rfl

/-- The global slot matrix flattened in tape order is the actual source permutation matrix. -/
theorem permutationSource_matrix (p : ∀ j, Equiv.Perm (BlockAddress (BoxAxis box) j)) :
    let e := (recordIndex hb).symm.trans (regroup hd _)
    ((Equiv.piCongrRight p).toPEquiv.toMatrix : Matrix _ _ ℂ).submatrix e e =
      (permutationSource hb hd p).toPEquiv.toMatrix := by
  let e := (recordIndex hb).symm.trans (regroup hd _)
  ext x y
  change (if e y ∈ (Equiv.piCongrRight p).toPEquiv (e x) then (1 : ℂ) else 0) =
    (if y ∈ (permutationSource hb hd p).toPEquiv x then 1 else 0)
  simp only [Equiv.toPEquiv_apply,Option.mem_some_iff]
  apply if_congr _ rfl rfl
  change (Equiv.piCongrRight p) (e x) = e y ↔ e.symm ((Equiv.piCongrRight p) (e x)) = y
  constructor
  · intro he
    rw [he, Equiv.symm_apply_apply]
  · intro he
    rw [← he, Equiv.apply_symm_apply]

/-- Equality to the complex permutation matrix at every physical tape rank. -/
theorem permutationSource_mulVec (p : ∀ j, Equiv.Perm (BlockAddress (BoxAxis box) j))
    (x : Fin (2^k) → ℂ) :
    (permutationSource hb hd p).toPEquiv.toMatrix *ᵥ x = x ∘ permutationSource hb hd p :=
  PEquiv.toMatrix_toPEquiv_mulVec _ _

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBatchSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching the physical switches in a packed Beneš stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

variable {E B V : Type*}

/-- Scattering the records at every physical batch realizes the selected block permutation. -/
theorem batchData_run (which : B → ℕ) (w : B → ℕ) (t : E → B → RawTable)
    (p : E → (b : B) → Equiv.Perm (Word (w b))) (ht : ∀ e b, RawRepresents (p e b) (t e b))
    (D batches : ℕ) (hw : ∀ b, w b ≤ D) (hwhich : ∀ b, which b < batches)
    (v : PackedAddress E w → V) :
    (batchOrder D batches).foldl (fun arr s => scatter (batchStage which w t s.1 s.2) arr) v =
      scatter (controlledPerm p) v := by
  have stages (L : List (Bool × ℕ)) (arr : PackedAddress E w → V) :
      (L.flatMap fun a => (List.range batches).map (a,·)).foldl
          (fun f s => scatter (batchStage which w t s.1 s.2) f) arr =
        L.foldl (fun f a => scatter (packedStage w t a) f) arr := by
    induction L generalizing arr with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons,List.foldl_append,List.foldl_map,List.foldl_cons,ih]
      rw [batchStage_run which w t a batches hwhich]
  exact (stages (executionOrder D) v).trans (packedData_run w t p ht D hw v)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space and stage count for the global block-permutation slots

There are no external controls in a synchronized Fourier permutation slot.
Each batch budgets the actual other bits of its blocks, two guard chunks with
one leading spacer each, and disjoint high and low reserves for row headers
and packed payloads. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter Controlled

theorem batch_index_lt {d k : ℕ} (hc : 0 < capacity k) (i : Fin d) :
    i.val / capacity k < batches d k :=
  ((batchAddress (d := d) (j := 1) (g := width k) hc i).1).isLt

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepFFT
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batched Fourier permutations on the tape's natural list of records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PermutationSweep
open IntegerMultiplication IntegerMultiplication.Code

/-- Intermediate scatter permutations preserve the complete forest size for arbitrary
record sizes. The workspace estimate can therefore charge the original array once. -/
theorem tapeArray_count_scatter {A V : Type*} {n : ℕ} (rank : Fin n ≃ A) (enc : V → Tree)
    (p : Equiv.Perm A) (v : A → V) :
    (tapeArray rank enc (Benes.scatter p v)).count = (tapeArray rank enc v).count := by
  let e := rank.trans (p.symm.trans rank.symm)
  have h := e.sum_comp (fun j => (enc (v (rank j))).count)
  simp only [e, Equiv.trans_apply,Equiv.apply_symm_apply] at h
  simp only [tapeArray, Task.forest_count, List.length_ofFn, costSum, List.map_ofFn, List.sum_ofFn]
  exact congrArg (fun s => n+s+1) h

end PermutationSweep

namespace BoxFin
open SynchronizedBlocks ShortFourier PermutationSweep IntegerMultiplication IntegerMultiplication.Code
noncomputable section

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (hd : 4 ≤ box.length)

/-- Read each batched output at its literal tape rank, including blocks narrower than
the common Beneš depth. The scatter network uses inverse per-block routing tables. -/
theorem batchPermutation_reads {V : Type} (p : ∀ j, Equiv.Perm (BlockAddress (BoxAxis box) j))
    (tables : Fin (box.length/4) → Benes.RawTable)
    (rep : ∀ j, let e := blockWord hb j
      Benes.RawRepresents (e.symm.trans ((p j).symm.trans e)) (tables j))
    (which : Fin (box.length/4) → ℕ) (D batches : ℕ)
    (hD : ∀ j, physicalWidth (box := box) j ≤ D) (hw : ∀ j, which j < batches)
    (v : Fin (2^k) → V) (i : Fin (2^k)) :
    let rank := packedRecord hb hd
    let step := Benes.batchStage which (physicalWidth (box := box)) (fun _ : Unit => tables)
    ((Benes.batchOrder D batches).foldl (fun arr s => Benes.scatter (step s.1 s.2) arr) (v ∘ rank.symm))
        (rank i) = v (permutationSource hb hd p i) := by
  let perm (_ : Unit) j := (blockWord hb j).symm.trans ((p j).symm.trans (blockWord hb j))
  let rank := packedRecord hb hd
  have batchesRun := Benes.batchData_run which _ (fun _ : Unit => tables) perm (fun _ j => rep j)
    D batches hD hw (v ∘ rank.symm)
  have wholeRun := Benes.packedData_run _ (fun _ : Unit => tables) perm (fun _ j => rep j)
    D hD (v ∘ rank.symm)
  exact (congrFun (batchesRun.trans wholeRun.symm) (rank i)).trans
    (packedPermutation_reads hb hd p tables rep D hD v i)

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepDirectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Permutation of the generated Fourier row in physical tape order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open Matrix IntegerMultiplication.Code SynchronizedBlocks SynchronizedPadding SynchronizedLayers
open SynchronizedLayers.ScheduleProgram BoxFin
open scoped Matrix

noncomputable section

variable {k L : ℕ} (h : BoxShape.Valid k L (CoprimeBox.box k))
  [∀ i, NeZero (modulus (CoprimeBox.box k) i)]

/-- In natural tape order, the scheduled matrix is exactly the permutation induced
by its emitted Beneš tables. The row's direction bit takes the matrix adjoint. -/
theorem flat_permutationRow (hd : 4 ≤ (CoprimeBox.box k).length) (dir : Bool)
    (s : Fin (directedPlan (dir,tally k)).length)
    (hp : (directedPlan (dir,tally k))[s.val].2.1 = kindCode .permutation) :
    let r := (directedPlan (dir,tally k))[s.val]
    (boxRow (physicalLayout h) hd r).submatrix (recordIndex h).symm (recordIndex h).symm =
      (permutationSource h hd (localSource h r)).toPEquiv.toMatrix := by
  classical
  let r := (directedPlan (dir,tally k))[s.val]
  let p := localPermutation h r
  have perBlock (b : Fin ((CoprimeBox.box k).length/4)) :
      ((readBlock r.2 b.val).map (fun z => (boxSlot (physicalLayout h) b z).matrix ((physicalLayout h).bits b))).getD 1 =
        (p b).toPEquiv.toMatrix := by
    have hb : Slot.matrix ((physicalLayout h).bits b) ((readBlock r.2 b.val).elim
        (.permutation (Equiv.refl _)) (boxSlot (physicalLayout h) b)) = (p b).toPEquiv.toMatrix :=
      congrArg (Slot.matrix ((physicalLayout h).bits b)) (switchTable_spec h dir s hp b).1
    cases hr : readBlock r.2 b.val with
    | none => simpa only [hr,Option.elim_none,Slot.matrix,Equiv.toPEquiv_refl,PEquiv.toMatrix_refl,
        Option.map_none,Option.getD_none] using hb
    | some z => simpa only [hr,Option.elim_some,Slot.matrix,Option.map_some,Option.getD_some] using hb
  have undirected : rowMatrix (fun b z => (boxSlot (physicalLayout h) b z).matrix ((physicalLayout h).bits b)) r.2 =
      (Equiv.piCongrRight p).toPEquiv.toMatrix := by
    rw [rowMatrix,funext perBlock,tensorMatrix_blockPerm]
  have adjoint : (((Equiv.piCongrRight p).toPEquiv.toMatrix : Matrix _ _ ℂ)ᴴ) =
      (Equiv.piCongrRight (fun b => (p b).symm)).toPEquiv.toMatrix := by
    ext x y
    have he : (Equiv.piCongrRight (fun b => (p b).symm)) x = y ↔ (Equiv.piCongrRight p) y = x :=
      by
        change (Equiv.piCongrRight p).symm x = y ↔ _
        exact (Equiv.symm_apply_eq _).trans eq_comm
    simp only [conjTranspose_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_some_iff,he]
    split_ifs <;> simp
  change (boxRow (physicalLayout h) hd r).submatrix _ _ = _
  rw [boxRow,undirected,Matrix.submatrix_submatrix]
  have orient : (if r.1 then ((Equiv.piCongrRight p).toPEquiv.toMatrix : Matrix _ _ ℂ)ᴴ
      else (Equiv.piCongrRight p).toPEquiv.toMatrix) =
      (Equiv.piCongrRight (localSource h r)).toPEquiv.toMatrix := by
    have f : localSource h r = fun b => (push r.1 (p b)).symm := rfl
    rw [f]
    cases r.1 <;> simp [push,adjoint]
  rw [orient]
  exact permutationSource_matrix h hd (localSource h r)

end
end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Directory sweep for a generated permutation row of the Fourier schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open Matrix IntegerMultiplication IntegerMultiplication.Code SynchronizedBlocks SynchronizedPadding SynchronizedLayers
open SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open scoped Matrix

noncomputable section

/-- On exact complex values the emitted destination array agrees entry by entry
with the matrix of this same directed plan opcode. -/
theorem flat_permutationRow_apply {k L : ℕ} (h : BoxShape.Valid k L (CoprimeBox.box k))
    [∀ i, NeZero (modulus (CoprimeBox.box k) i)] (hd : 4 ≤ (CoprimeBox.box k).length)
    (dir : Bool) (s : Fin (directedPlan (dir,tally k)).length)
    (hp : (directedPlan (dir,tally k))[s.val].2.1 = kindCode .permutation) (v : Fin (2^k) → ℂ) :
    let r := (directedPlan (dir,tally k))[s.val]
    (boxRow (physicalLayout h) hd r).submatrix (recordIndex h).symm (recordIndex h).symm *ᵥ v =
      v ∘ permutationSource h hd (localSource h r) := by
  dsimp only
  rw [flat_permutationRow h hd dir s hp]
  exact permutationSource_mulVec ..

end
end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepBranch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact permutation branch of the framed Fourier interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram Matrix
open scoped Matrix

/-- Pulling the reordered records back to the padded residue axes gives exactly
the corresponding chronological Fourier matrix applied to the original records. -/
theorem permutedRow_exact {n : ℕ} (h : Directory n) (hd : 4 ≤ (box n).length)
    (dir : Bool) (s : Fin (directedPlan (dir,tally (addressBits n))).length)
    (tag : (directedPlan (dir,tally (addressBits n)))[s.val].2.1 = kindCode .permutation)
    (v : FixedCandidate.Array n) :
    letI := BoxFin.modulus_neZero h
    let r := (directedPlan (dir,tally (addressBits n)))[s.val]
    let M := boxRow (physicalLayout h) hd r
    recordArray (permutedRow h hd r v ∘ index h) =
      WithLp.toLp 2 (M *ᵥ (fun z => recordArray (v ∘ index h) z)) := by
  let _ := BoxFin.modulus_neZero h
  let r := (directedPlan (dir,tally (addressBits n)))[s.val]
  let out := permutedRow h hd r v
  have exactRow := PermDirectory.flat_permutationRow_apply h hd dir s tag (recordArray v)
  have zero : ‖recordArray out - recordArray out‖ ≤ (0 : ℝ) := by simp
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (transferRow (index h) (boxRow (physicalLayout h) hd r)
    v out (recordArray out) exactRow zero))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective directory generation with the array parked on the data stack -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space

namespace EffectiveBoundedTask

variable {P : Type} [Primcodable P] {I : P → Type}
  {t s t' s' : ∀ p, I p → ℕ} {u v w : ∀ p, I p → Tree}

/-- Run a generated command on the first field without reading the second.
The wrapper uses register zero, which already lies in the family's bound. -/
theorem Family.left (f : Family t s u v) (spectator : ∀ p, I p → Tree) :
    Family t (fun p i => s p i + (spectator p i).count)
      (fun p i => .fork (u p i) (spectator p i)) (fun p i => .fork (v p i) (spectator p i)) := by
  obtain ⟨c,R,he,hR,hc⟩ := f
  refine ⟨_,R,KernelEffectiveFamily.effective_left he,hR,fun p => ⟨?_,?_⟩⟩
  · exact KernelEffectiveFamily.within_left hR (hc p).1
  · exact (
      Exists.intro (Classical.choose (hc p).right + 8)
        fun (i : I p) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
        let subcap := base + (spectator p i).count + Classical.choose (hc p).right * (s p i + 1);
        let depth := (Classical.choose (hc p).right + 8) * (s p i + (spectator p i).count + 1);
        let cap := base + depth;
        have sub :=
          Classical.choose_spec (hc p).right i env (pile 0 (spectator p i) r) (base + (spectator p i).count)
            (DeckCap.pile
              (have this := hr;
              this)
              0 (spectator p i));
        id
          (fun
              (sub :
                BoundedFits env (c p) (pile 0 (u p i) (pile 0 (spectator p i) r)) (pile 0 (v p i) (pile 0 (spectator p i) r))
                  (Classical.choose (hc p).right * (t p i + 1)) subcap (Classical.choose (hc p).right * (s p i + 1))) =>
            have headroom :=
              id
                (id
                  (id
                    (Eq.mpr
                      (id
                        (congr
                          (congrArg LE.le
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrArg (HAdd.hAdd (base + (spectator p i).count))
                                  (Eq.trans (Nat.mul_add (Classical.choose (hc p).right) (s p i) 1)
                                    (congrArg (HAdd.hAdd (Classical.choose (hc p).right * s p i))
                                      (Nat.mul_one (Classical.choose (hc p).right))))))
                              1))
                          (congrArg (HAdd.hAdd base)
                            (Eq.trans (Nat.mul_add (Classical.choose (hc p).right + 8) (s p i + (spectator p i).count) 1)
                              (congr
                                (congrArg HAdd.hAdd
                                  (Eq.trans (Nat.mul_add (Classical.choose (hc p).right + 8) (s p i) (spectator p i).count)
                                    (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose (hc p).right) 8 (s p i)))
                                      (Nat.add_mul (Classical.choose (hc p).right) 8 (spectator p i).count))))
                                (Nat.mul_one (Classical.choose (hc p).right + 8)))))))
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + (spectator p i).count + (Classical.choose (hc p).right * s p i + Classical.choose (hc p).right) + 1 ≤ base + (Classical.choose (hc p).right * s p i + 8 * s p i + (Classical.choose (hc p).right * (spectator p i).count + 8 * (spectator p i).count) + (Classical.choose (hc p).right + 8)))))));
            have ret :=
              id
                (Eq.mpr
                  (id
                    (congr
                      (congrArg LE.le
                        (congrFun'
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose (hc p).right) (s p i) 1)
                              (congrArg (HAdd.hAdd (Classical.choose (hc p).right * s p i))
                                (Nat.mul_one (Classical.choose (hc p).right)))))
                          1))
                      (Eq.trans (Nat.mul_add (Classical.choose (hc p).right + 8) (s p i + (spectator p i).count) 1)
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose (hc p).right + 8) (s p i) (spectator p i).count)
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose (hc p).right) 8 (s p i)))
                                (Nat.add_mul (Classical.choose (hc p).right) 8 (spectator p i).count))))
                          (Nat.mul_one (Classical.choose (hc p).right + 8))))))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose (hc p).right * s p i + Classical.choose (hc p).right + 1 ≤ Classical.choose (hc p).right * s p i + 8 * s p i + (Classical.choose (hc p).right * (spectator p i).count + 8 * (spectator p i).count) + (Classical.choose (hc p).right + 8))));
            have first :=
              BoundedFits.mono sub le_rfl ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + 1 ≤ cap → subcap ≤ cap) headroom) le_rfl;
            Exists.casesOn sub
              fun (w : ℕ)
                (h :
                  w ≤ Classical.choose (hc p).right * (t p i + 1) ∧
                    BoundedRun subcap (Classical.choose (hc p).right * (s p i + 1)) env (c p)
                      (letters (pile 0 (u p i) (pile 0 (spectator p i) r))) w
                      (letters (pile 0 (v p i) (pile 0 (spectator p i) r)))) =>
              And.casesOn h
                fun (left : w ≤ Classical.choose (hc p).right * (t p i + 1))
                  (run :
                    BoundedRun subcap (Classical.choose (hc p).right * (s p i + 1)) env (c p)
                      (letters (pile 0 (u p i) (pile 0 (spectator p i) r))) w
                      (letters (pile 0 (v p i) (pile 0 (spectator p i) r)))) =>
                have initial := BoundedRun.start run;
                have finalCap := BoundedRun.finish run;
                have packRun :=
                  BoundedFits.pack (v p i) (spectator p i) r 0 env (DeckCap.mono (DeckCap.coverFork finalCap) headroom);
                have paired :=
                  BoundedFits.pair (BoundedFits.join first packRun ret) (DeckCap.mono (DeckCap.coverFork initial) headroom)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose (hc p).right * (s p i + 1) + 1 ≤ depth → 1 ≤ depth) ret);
                BoundedFits.mono paired
                  (Eq.mpr
                    (id
                      (congrArg (fun (_a : ℕ) => Classical.choose (hc p).right * (t p i + 1) + 1 + 2 + 4 ≤ _a)
                        (Nat.add_mul (Classical.choose (hc p).right) 8 (t p i + 1))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose (hc p).right * (t p i + 1) + 1 + 2 + 4 ≤ Classical.choose (hc p).right * (t p i + 1) + 8 * (t p i + 1))))
                  le_rfl le_rfl)
          sub)

end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveBranch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform compilation of the ticket-driven Fourier permutation branch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets EffectiveBoundedTask
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram Matrix
open scoped Matrix

variable {P : Type} [Primcodable P] {I : P → Type}

private theorem linearFamily {X Y : Type} [Codec X] [Codec Y] (g : X → Y) (hg : Easy g)
    (v : ∀ p, I p → X) {t n : ∀ p, I p → ℕ} (K : ℕ) (hnt : ∀ p i, n p i ≤ t p i)
    (vol : ∀ p i, size (v p i) ≤ K*(n p i+1)) :
    Family t n (fun p i => send (v p i)) (fun p i => send (g (v p i))) :=
  Family.joint (linearTree g hg (fun z : Sigma I => v z.1 z.2) K
    (fun z => hnt z.1 z.2) (fun z => vol z.1 z.2))

/-- Park the unary operand length while the generated raw permutation consumes
its ticket, and restore that length to the returned array. Both framing programs
are fixed across the entire family. -/
theorem consumeTicketFamilyAt (n t space : ∀ p, I p → ℕ) (hn : ∀ p i, 2 ≤ n p i) (hnt : ∀ p i, n p i ≤ t p i)
    (room : ∀ p i, n p i ≤ space p i)
    (ticket : ∀ p, I p → Ticket) (K : ℕ) (hh : ∀ p i, size (ticket p i) ≤ K*(n p i+1))
    (x y : ∀ p (i : I p), FixedCandidate.Array (n p i))
    (raw : Family t space (fun p i => send (ticket p i,records (x p i))) (fun p i => send (records (y p i)))) :
    Family t space (fun p i => .fork (send (ticket p i)) (framed (x p i))) (fun p i => framed (y p i)) := by
  let pack (v : Ticket × Tally × List Dusk.Pair) := ((v.1,v.2.2),v.2.1)
  have prep := linearFamily pack (by unfold pack; fun_prop)
    (fun p i => (ticket p i,tally (n p i),records (x p i))) (K+75001) hnt (fun p i => by
      change (Tree.fork (send (ticket p i)) (framed (x p i))).count ≤ _
      have := framed_size (hn p i) (x p i)
      have cap := hh p i
      change (send (ticket p i)).count ≤ _ at cap
      simp only [Tree.count,Nat.add_mul]
      omega)
  obtain ⟨c,R,eff,hR,contracts⟩ := raw.left (fun p i => send (tally (n p i)))
  have core : Family t space
      (fun p i => .fork (send (ticket p i,records (x p i))) (send (tally (n p i))))
      (fun p i => .fork (send (records (y p i))) (send (tally (n p i)))) :=
    ⟨c,R,eff,hR,fun p => ⟨(contracts p).1,
      (contracts p).2.bound 1 4 (fun _ => by simp) (fun i => by
        have := room p i
        change space p i + size (tally (n p i))+1 ≤ _
        simp [size_tally]
        omega)⟩⟩
  let swap (v : List Dusk.Pair × Tally) := (v.2,v.1)
  have finish := linearFamily swap (by unfold swap; fun_prop)
    (fun p i => (records (y p i),tally (n p i))) 75000 hnt (fun p i => by
      have cap := framed_size (hn p i) (y p i)
      change size (tally (n p i),records (y p i)) ≤ _ at cap
      simpa only [size_prod,Nat.add_comm] using cap)
  have prep' := prep.mono (fun _ _ => le_rfl) room
  have finish' := finish.mono (fun _ _ => le_rfl) room
  exact (prep'.sequence core).sequence finish'

set_option maxHeartbeats 1800000 in
/-- Register-bounded command families on raw ticket/record input supply the
permutation opcode of the Fourier dispatcher with its exact numerical action. -/
theorem effectivePermutationFromTicketsAt (n : ∀ p, I p → ℕ) (h : ∀ p i, Directory (n p i))
    (dir : ∀ p, I p → Bool) (hd : ∀ p i, 4 ≤ (box (n p i)).length)
    (arena clock : P → ℕ → ℕ) (hn : ∀ p i, 2 ≤ n p i) (ht : ∀ p i, n p i ≤ clock p (n p i))
    (room : ∀ p i, n p i ≤ arena p (n p i)) :
    let J p := {e : RowInput (n p) (h p) (dir p) // HasKind (n p) (h p) (dir p) .permutation e}
    let ix p (e : J p) := e.val.instanceIndex
    let row p (e : J p) := (directedPlan (rowKey (n p) (dir p) (ix p e)))[e.val.position.val]
    let out p (e : J p) := permutedRow (h p (ix p e)) (hd p (ix p e)) (row p e) e.val.payload
    Family (fun p (e : J p) => clock p (n p (ix p e))) (fun p e => arena p (n p (ix p e)))
      (fun p e => send (e.val.ticket (n p) (h p) (dir p), records e.val.payload))
      (fun p e => send (records (out p e))) →
    EffectiveImplementsAt n h dir hd arena clock .permutation := by
  intro J ix row out raw
  refine ⟨out,?_,?_⟩
  · apply consumeTicketFamilyAt _ _ _ (fun p e => hn p (ix p e)) (fun p e => ht p (ix p e))
      (fun p e => room p (ix p e))
      (fun p e => e.val.ticket (n p) (h p) (dir p)) 1920000000000 _ (fun p e => e.val.payload) out raw
    intro p e
    rw [RowInput.ticket,header_at]
    have hv := array_volume (hn p (ix p e))
    have hw : addressBits (n p (ix p e))+1 ≤ 192*n p (ix p e) :=
      (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans hv
    have cap := phaseStageTicket_size (addressBits (n p (ix p e))) (dir p (ix p e))
      e.val.position.val e.val.position.isLt
    change size (phaseStageTicket (addressBits (n p (ix p e))) (dir p (ix p e))
      e.val.position.val e.val.position.isLt) ≤ _
    omega
  · intro p e
    have tag : (row p e).2.1 = kindCode .permutation := by
      simpa only [HasKind, RowInput.ticket, header_at] using e.property
    let _ := BoxFin.modulus_neZero (h p (ix p e))
    let M := boxRow (physicalLayout (h p (ix p e))) (hd p (ix p e)) (row p e)
    have exactOut : recordArray (out p e ∘ index (h p (ix p e))) =
        WithLp.toLp 2 (M *ᵥ (fun z => recordArray (e.val.payload ∘ index (h p (ix p e))) z)) :=
      permutedRow_exact (h p (ix p e)) (hd p (ix p e)) (dir p (ix p e)) e.val.position tag e.val.payload
    change ‖recordArray (out p e ∘ index (h p (ix p e))) - WithLp.toLp 2 (M *ᵥ _)‖ ≤ _
    rw [exactOut,sub_self,norm_zero]
    positivity

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveFFT
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective batched Fourier permutations on the natural record list -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

open IntegerMultiplication Code
open NearSquareRoot NearSquareRoot.SynchronizedBlocks NearSquareRoot.ShortFourier NearSquareRoot.PermutationSweep
open NearSquareRoot.SynchronizedLayers NearSquareRoot.SynchronizedLayers.ScheduleProgram NearSquareRoot.BoxFin

namespace BoxFin

/-- `boundedBatchPermutation` for the command that it builds. -/
private theorem boundedBatchPermutation_run {X : Type*} {V : X → Type} {cmd : Cmd} (box : X → List (ℕ × ℕ))
    (k L D batches : X → ℕ) (hb : ∀ x, BoxShape.Valid (k x) (L x) (box x))
    [∀ x i, NeZero (modulus (box x) i)] (hd : ∀ x, 4 ≤ (box x).length)
    (p : (x : X) → ∀ j, Equiv.Perm (BlockAddress (BoxAxis (box x)) j))
    (tables : (x : X) → Fin ((box x).length/4) → Benes.RawTable)
    (rep : ∀ x j, let e := blockWord (hb x) j
      Benes.RawRepresents (e.symm.trans ((p x j).symm.trans e)) (tables x j))
    (which : (x : X) → Fin ((box x).length/4) → ℕ)
    (hD : ∀ x j, physicalWidth (box := box x) j ≤ D x) (hw : ∀ x j, which x j < batches x)
    (key : X → ((Bool × ℕ) × ℕ) → Tree) (enc : (x : X) → V x → Tree)
    (v : (x : X) → Fin (2^k x) → V x) (tick volume work : X → ℕ)
    (directoryFits : ∀ x, (Task.forest (key x) (Benes.batchOrder (D x) (batches x))).count ≤ volume x)
    (arrayFits : ∀ x, (Task.forest (enc x) (List.ofFn (v x))).count ≤ volume x) :
    let jobs x := Benes.batchOrder (D x) (batches x)
    let width x := physicalWidth (box := box x)
    let address x := Benes.PackedAddress Unit (width x)
    let rank x := packedRecord (hb x) (hd x)
    let array x := tapeArray (rank x) (enc x)
    let input x := v x ∘ (rank x).symm
    let stage x (a : (Bool × ℕ) × ℕ) := Benes.batchStage (which x) (width x) (fun _ : Unit => tables x) a.1 a.2
    EffectiveBoundedTask.Runs cmd
        (fun z : (x : X) × {a // a ∈ jobs x} × Equiv.Perm (address x) => tick z.1)
        (fun z => work z.1)
        (fun z => .fork (key z.1 z.2.1) (array z.1 (Benes.scatter z.2.2 (input z.1))))
        (fun z => array z.1 (Benes.scatter (stage z.1 z.2.1) (Benes.scatter z.2.2 (input z.1)))) →
      EffectiveBoundedTask.Runs (RegisterTagFold.command cmd) (fun x => 2*D x*batches x*tick x + volume x) (fun x => volume x + work x)
        (fun x => .fork (Task.forest (key x) (jobs x)) (Task.forest (enc x) (List.ofFn (v x))))
        (fun x => Task.forest (enc x) (List.ofFn (v x ∘ permutationSource (hb x) (hd x) (p x)))) := by
  intro jobs width address rank array input stage step
  have start (x : X) : array x (input x) = Task.forest (enc x) (List.ofFn (v x)) :=
    congrArg (Task.forest (enc x)) (congrArg List.ofFn
      (funext fun j => congrArg (v x) ((rank x).symm_apply_apply j)))
  have run := EffectiveBoundedTask.Runs.explicit_run jobs stage key array input tick volume work step directoryFits
    (fun x perm => (tapeArray_count_scatter (rank x) (enc x) perm (input x)).le.trans
      ((congrArg Tree.count (start x)).le.trans (arrayFits x)))
  exact EffectiveBoundedTask.Runs.explicit_conform run (fun x => by simp only [jobs, Benes.batchOrder_length]) (fun _ => rfl)
    (fun x => congrArg (Tree.fork _) (start x))
    (fun x => congrArg (Task.forest (enc x)) (congrArg List.ofFn (funext
      (batchPermutation_reads (hb x) (hd x) (p x) (tables x) (rep x) (which x)
        (D x) (batches x) (hD x) (hw x) (v x)))))

end BoxFin

namespace ShortFourier.BatchWord.PermDirectory

open Matrix SynchronizedPadding
open scoped Matrix

/-- `bounded_indexedRow` for the command that it builds. -/
private theorem bounded_indexedRow_run {X : Type*} {V : X → Type} {cmd : Cmd} (k L D batches : X → ℕ)
    (h : ∀ x, BoxShape.Valid (k x) (L x) (CoprimeBox.box (k x)))
    [∀ x i, NeZero (modulus (CoprimeBox.box (k x)) i)] (hd : ∀ x, 4 ≤ (CoprimeBox.box (k x)).length)
    (dir : X → Bool) (s : (x : X) → Fin (directedPlan (dir x,tally (k x))).length)
    (hp : ∀ x, (directedPlan (dir x,tally (k x)))[(s x).val].2.1 = kindCode .permutation)
    (which : (x : X) → Fin ((CoprimeBox.box (k x)).length/4) → ℕ)
    (hD : ∀ x j, physicalWidth (box := CoprimeBox.box (k x)) j ≤ D x)
    (hw : ∀ x j, which x j < batches x)
    (key : X → ((Bool × ℕ) × ℕ) → Tree) (enc : (x : X) → V x → Tree)
    (v : (x : X) → Fin (2^k x) → V x) (tick volume work : X → ℕ)
    (directoryFits : ∀ x, (Task.forest (key x) (Benes.batchOrder (D x) (batches x))).count ≤ volume x)
    (arrayFits : ∀ x, (Task.forest (enc x) (List.ofFn (v x))).count ≤ volume x) :
    let r x := (directedPlan (dir x,tally (k x)))[(s x).val]
    let jobs x := Benes.batchOrder (D x) (batches x)
    let width x := physicalWidth (box := CoprimeBox.box (k x))
    let address x := Benes.PackedAddress Unit (width x)
    let rank x := packedRecord (h x) (hd x)
    let array x := tapeArray (rank x) (enc x)
    let input x := v x ∘ (rank x).symm
    let stage x (a : (Bool × ℕ) × ℕ) := Benes.batchStage (which x) (width x)
      (fun _ : Unit => switchTable (dir x) (s x).val) a.1 a.2
    EffectiveBoundedTask.Runs cmd
        (fun z : (x : X) × {a // a ∈ jobs x} × Equiv.Perm (address x) => tick z.1)
        (fun z => work z.1)
        (fun z => .fork (key z.1 z.2.1) (array z.1 (Benes.scatter z.2.2 (input z.1))))
        (fun z => array z.1 (Benes.scatter (stage z.1 z.2.1) (Benes.scatter z.2.2 (input z.1)))) →
      EffectiveBoundedTask.Runs (RegisterTagFold.command cmd) (fun x => 2*D x*batches x*tick x + volume x) (fun x => volume x + work x)
        (fun x => .fork (Task.forest (key x) (jobs x)) (Task.forest (enc x) (List.ofFn (v x))))
        (fun x => Task.forest (enc x) (List.ofFn (v x ∘ permutationSource (h x) (hd x) (localSource (h x) (r x))))) :=
  BoxFin.boundedBatchPermutation_run (fun x => CoprimeBox.box (k x)) k L D batches h hd
    (fun x => localSource (h x) (directedPlan (dir x,tally (k x)))[(s x).val])
    (fun x => switchTable (dir x) (s x).val)
    (fun x b => (switchTable_spec (h x) (dir x) (s x) (hp x) b).2)
    which hD hw key enc v tick volume work directoryFits arrayFits

/-- One fixed physical program carries out an indexed permutation row from the
generated schedule. The only transition supplied by the caller acts on a single
batch using the lookup tables read from the program's directory. -/
theorem bounded_indexedRowFamily {P : Type} [Primcodable P] {X : P → Type} {V : (j : P) → X j → Type}
    (k L D batches : ∀ j, X j → ℕ)
    (h : ∀ j x, BoxShape.Valid (k j x) (L j x) (CoprimeBox.box (k j x)))
    [∀ j x i, NeZero (modulus (CoprimeBox.box (k j x)) i)] (hd : ∀ j x, 4 ≤ (CoprimeBox.box (k j x)).length)
    (dir : ∀ j, X j → Bool) (s : ∀ j (x : X j), Fin (directedPlan (dir j x,tally (k j x))).length)
    (hp : ∀ j x, (directedPlan (dir j x,tally (k j x)))[(s j x).val].2.1 = kindCode .permutation)
    (which : ∀ j (x : X j), Fin ((CoprimeBox.box (k j x)).length/4) → ℕ)
    (hD : ∀ j x b, physicalWidth (box := CoprimeBox.box (k j x)) b ≤ D j x)
    (hw : ∀ j x b, which j x b < batches j x)
    (key : ∀ j, X j → ((Bool × ℕ) × ℕ) → Tree) (enc : ∀ j (x : X j), V j x → Tree)
    (v : ∀ j (x : X j), Fin (2^k j x) → V j x) (tick volume work : ∀ j, X j → ℕ)
    (directoryFits : ∀ j x, (Task.forest (key j x) (Benes.batchOrder (D j x) (batches j x))).count ≤ volume j x)
    (arrayFits : ∀ j x, (Task.forest (enc j x) (List.ofFn (v j x))).count ≤ volume j x) :
    let r j x := (directedPlan (dir j x,tally (k j x)))[(s j x).val]
    let jobs j x := Benes.batchOrder (D j x) (batches j x)
    let width j x := physicalWidth (box := CoprimeBox.box (k j x))
    let address j x := Benes.PackedAddress Unit (width j x)
    let rank j x := packedRecord (h j x) (hd j x)
    let array j x := tapeArray (rank j x) (enc j x)
    let input j x := v j x ∘ (rank j x).symm
    let stage j x (a : (Bool × ℕ) × ℕ) := Benes.batchStage (which j x) (width j x)
      (fun _ : Unit => switchTable (dir j x) (s j x).val) a.1 a.2
    EffectiveBoundedTask.Family
        (fun j (z : (x : X j) × {a // a ∈ jobs j x} × Equiv.Perm (address j x)) => tick j z.1)
        (fun j z => work j z.1)
        (fun j z => .fork (key j z.1 z.2.1) (array j z.1 (Benes.scatter z.2.2 (input j z.1))))
        (fun j z => array j z.1 (Benes.scatter (stage j z.1 z.2.1) (Benes.scatter z.2.2 (input j z.1)))) →
      EffectiveBoundedTask.Family (fun j x => 2*D j x*batches j x*tick j x + volume j x) (fun j x => volume j x + work j x)
        (fun j x => .fork (Task.forest (key j x) (jobs j x)) (Task.forest (enc j x) (List.ofFn (v j x))))
        (fun j x => Task.forest (enc j x) (List.ofFn (v j x ∘ permutationSource (h j x) (hd j x) (localSource (h j x) (r j x))))) := by
  intro r jobs width address rank array input stage step
  apply step.sweep
  intro j c contract
  exact bounded_indexedRow_run (k j) (L j) (D j) (batches j) (h j) (hd j) (dir j) (s j) (hp j)
    (which j) (hD j) (hw j) (key j) (enc j) (v j) (tick j) (volume j) (work j)
    (directoryFits j) (arrayFits j) contract

end ShortFourier.BatchWord.PermDirectory

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the chronological sequence of batched half-stage descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Staff Strip Carry SynchronizedPermutationBudget

private theorem width_program : Poly (fun u : Tally => tally (SynchronizedPermutationBudget.width u.length)) := by
  have K : Realizes regime List.length := by
    change Poly (fun u : Tally => tally u.length)
    simpa only [recover_tally] using (Code.Poly.identity (X := Tally))
  exact (Realizes.fix 140).times ((Realizes.fix 1).plus (Figure.of_spoken (K.plus (.fix 1))).short_log)

private theorem batches_program : Poly (fun u : Tally =>
    tally (batches (PermHeader.groups u).length u.length)) := by
  have D : Realizes regime (fun u => (PermHeader.groups u).length) := by
    change Poly (fun u => tally (PermHeader.groups u).length)
    simpa only [ruler,tally,List.map_const',id_eq] using PermHeader.groups_poly.compose (Easy.ruler Easy.identity).poly
  have C : Realizes regime (fun u => SynchronizedPermutationBudget.capacity u.length) :=
    Benes.FieldDirectory.capacity_poly
  simp only [batches,Controlled.batchCount,Nat.ceilDiv_eq_add_pred_div]
  exact ((D.plus C).minused (.fix 1)).dividing C

private theorem halves_poly : Poly halves :=
  Poly.app (Iter.poly_line.compose (Poly.maps _ ((Code.Poly.const false).pair Poly.identity)))
    (Iter.poly_line.rev.compose (Poly.maps _ ((Code.Poly.const true).pair Poly.identity)))

private theorem expand_poly : Poly expand := by
  let row (p : List Tally × HalfTicket) := polyPush id (p.2,p.1)
  have rowPoly : Poly row := (show Easy (fun p : List Tally × HalfTicket => (p.2,p.1)) by fun_prop).poly.compose
    (Poly.push default [] Poly.identity)
  have tab := (show Easy (fun q : List HalfTicket × List Tally => (q.2,q.1)) by fun_prop).poly.compose
    (Poly.push [] default rowPoly)
  exact tab.compose Easy.flatten.poly

theorem passOrder_poly : Poly passOrder :=
  ((width_program.compose halves_poly).pair (batches_program.compose Iter.poly_line)).compose expand_poly

private theorem lineup_tally (n : ℕ) : Iter.lineup (tally n) = (List.range n).map tally := by
  apply List.ext_getElem <;> simp [Iter.lineup]

/-- Exact tape order, including the backward traversal for the return half
of the Beneš network and every bounded batch within each half-stage. -/
theorem passOrder_tally (k : ℕ) :
    passOrder (tally k) = (order k ((CoprimeBox.box k).length/4)).map batchTicket := by
  simp only [passOrder,expand,halves,tally_length,PermHeader.groups_eq,List.length_ofFn,lineup_tally,
    order,Benes.batchOrder,Benes.executionOrder,List.map_append,List.flatMap_append,List.map_flatMap,
    List.flatMap_map,List.map_map,← List.map_reverse]
  rfl

theorem emitted_eq {H : Type} (key : Query × BatchTicket → H) (dir : Bool) (k s : ℕ) :
    emitted key (dir,tally k,tally s) =
      (order k ((CoprimeBox.box k).length/4)).map (fun a => key ((dir,tally k,tally s),batchTicket a)) := by
  simp [emitted,polyPush,passOrder_tally,List.map_map,Function.comp_def]

theorem ticketQuery_easy : Easy ticketQuery := by unfold ticketQuery; fun_prop

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a permutation-pass directory directly from its indexed Fourier ticket -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedPermutationBudget
open PermDirectory (Query BatchTicket batchTicket)

private theorem fitsOperand {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i) {b : I → ℕ}
    (dom : Dom (fun i => addressBits (n i)) b) : ∃ A, ∀ i, b i ≤ A*(n i+1) := by
  obtain ⟨A,cap⟩ := setup_le_array dom
  refine ⟨A*192,fun i => ?_⟩
  have volume : 2^addressBits (n i) ≤ 192*(n i+1) :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((array_volume (hn i)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  exact (cap i).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A volume)

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The raw Fourier permutation from one compiled batch kernel -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open PermDirectory (Query BatchTicket batchTicket)
open SynchronizedPermutationBudget (order batches)

theorem recordForest {n : ℕ} (v : FixedCandidate.Array n) :
    Task.forest (fun a => send (Dusk.mark a)) (List.ofFn v) = send (records v) := by
  rw [← Task.forest_map,Task.forest_send,List.map_ofFn]
  rfl

theorem recordVolume {n : ℕ} (hn : 2 ≤ n) (v : FixedCandidate.Array n) :
    size (records v) ≤ 75000*(n+1) := by
  have h := framed_size hn v
  change size (tally n,records v) ≤ _ at h
  rw [size_prod] at h
  dsimp only at h
  omega

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete effective compilation of a permutation opcode from its batch kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking EffectiveBoundedTask
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open PermDirectory (Query BatchTicket batchTicket)
open SynchronizedPermutationBudget (order batches)

private theorem familyBudget_p1 {P : Type} [Primcodable P] {I : P → Type}
    {t s t' s' : ∀ p, I p → ℕ} {u v : ∀ p, I p → Tree}
    (f : Family t s u v) (K L : P → ℕ)
    (ht : ∀ p i, t p i+1 ≤ K p*(t' p i+1)) (hs : ∀ p i, s p i+1 ≤ L p*(s' p i+1)) :
    Family t' s' u v := by
  obtain ⟨c,R,eff,hR,hr⟩ := f
  exact ⟨c,R,eff,hR,fun p => ⟨(hr p).1,(hr p).2.bound (K p) (L p) (ht p) (hs p)⟩⟩

/-- Assemble the physical directory generator and generated batch switch kernels into
a uniform opcode acting on Fourier records in natural order. The directory size and
the running-time coefficient may vary with the candidate. -/
theorem effectivePermutationFromBatchesAt {P H : Type} [Primcodable P] {I : P → Type} [Codec H]
    (key : P → Query × BatchTicket → H) (n : ∀ p, I p → ℕ)
    (hn : ∀ p i, 2 ≤ n p i) (h : ∀ p i, Directory (n p i)) [∀ p i j, NeZero (modulus (box (n p i)) j)] (hd : ∀ p i, 4 ≤ (box (n p i)).length)
    (dir : ∀ p, I p → Bool) (s : ∀ p (i : I p), Fin (directedPlan (dir p i,tally (addressBits (n p i)))).length)
    (tag : ∀ p i, (directedPlan (dir p i,tally (addressBits (n p i))))[(s p i).val].2.1 = kindCode .permutation)
    (room : ∀ p i, 8*SynchronizedPermutationBudget.width (addressBits (n p i)) ≤ addressBits (n p i))
    (v : ∀ p (i : I p), FixedCandidate.Array (n p i)) (arena clock tick : ∀ p, I p → ℕ)
    (fit : ∀ p i, n p i ≤ arena p i) (hc : ∀ p i, n p i ≤ clock p i) (C : P → ℕ)
    (rate : ∀ p i, (order (addressBits (n p i)) ((box (n p i)).length/4)).length * tick p i ≤ C p*(clock p i+1)) :
    let k p i := addressBits (n p i)
    let w p i := physicalWidth (box := box (n p i))
    let rank p i := packedRecord (h p i) (hd p i)
    let jobs p i := order (k p i) ((box (n p i)).length/4)
    let query p i : Query := (dir p i,tally (k p i),tally (s p i).val)
    let header p i a := send (key p (query p i,batchTicket a))
    let place p i := tapeArray (rank p i) (fun a : Record (k p i) => send (Dusk.mark a))
    let input p i := v p i ∘ (rank p i).symm
    let step p i (a : (Bool × ℕ) × ℕ) := Benes.batchStage (fun b => b.val / SynchronizedPermutationBudget.capacity (k p i))
      (w p i) (fun _ : Unit => PermDirectory.switchTable (dir p i) (s p i).val) a.1 a.2
    ((∃ A : P → ℕ, ∀ p i, (passDirectory (key p) (dir p i) (k p i) (s p i).val).count ≤ A p*(n p i+1)) ∧
      Family n n (fun p i => send (phaseStageTicket (k p i) (dir p i) (s p i).val (s p i).isLt))
        (fun p i => passDirectory (key p) (dir p i) (k p i) (s p i).val)) →
    Family (fun p (z : (i : I p) × {a // a ∈ jobs p i} × Equiv.Perm (Benes.PackedAddress Unit (w p i))) => tick p z.1)
        (fun p z => arena p z.1)
        (fun p z => .fork (header p z.1 z.2.1) (place p z.1 (Benes.scatter z.2.2 (input p z.1))))
        (fun p z => place p z.1 (Benes.scatter (step p z.1 z.2.1) (Benes.scatter z.2.2 (input p z.1)))) →
      Family clock arena
        (fun p i => send (phaseStageTicket (k p i) (dir p i) (s p i).val (s p i).isLt,records (v p i)))
        (fun p i => send (records (permutedRow (h p i) (hd p i)
          (directedPlan (dir p i,tally (k p i)))[(s p i).val] (v p i)))) := by
  intro k w rank jobs query header place input step prepare kernel
  let d p i := passDirectory (key p) (dir p i) (k p i) (s p i).val
  obtain ⟨⟨A,cap⟩,prep⟩ := prepare
  let V p i := (A p + 75000)*(n p i+1)
  have hD p i (b : Fin ((box (n p i)).length/4)) : w p i b ≤ SynchronizedPermutationBudget.width (k p i) :=
    (physicalWidth_log (h p i) b).trans (Nat.mul_le_mul_left 140
      ((Nat.clog_monotone 2 (Nat.le_succ (k p i))).trans (Nat.le_add_left ..)))
  have fitsD p i : (d p i).count ≤ V p i :=
    (cap p i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have fitsA p i : (Task.forest (fun z => send (Dusk.mark z)) (List.ofFn (v p i))).count ≤ V p i := by
    rw [recordForest]
    exact (recordVolume (hn p i) (v p i)).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have full := PermDirectory.bounded_indexedRowFamily k (fun p i => BoxScale.width (k p i)) (fun p i => SynchronizedPermutationBudget.width (k p i))
    (fun p i => batches ((box (n p i)).length/4) (k p i)) h hd dir s tag
    (fun p i b => b.val / SynchronizedPermutationBudget.capacity (k p i)) hD
    (fun p i b => SynchronizedPermutationBudget.batch_index_lt (SynchronizedPermutationBudget.capacity_pos (room p i)) b)
    header (fun _ _ z => send (Dusk.mark z)) v tick V arena fitsD fitsA kernel
  have bounded := familyBudget_p1 (t' := clock) (s' := arena) full (fun p => C p+A p+75001) (fun p => A p+75001) (fun p i => by
    have hr := rate p i
    change (Benes.batchOrder _ _).length * tick p i ≤ _ at hr
    rw [Benes.batchOrder_length] at hr
    have hv := Nat.mul_le_mul_left (A p+75000) (Nat.succ_le_succ (hc p i))
    change _ + (A p+75000)*(n p i+1)+1 ≤ _
    calc
      _ ≤ C p*(clock p i+1) + (A p+75000)*(clock p i+1) + (clock p i+1) :=
        Nat.add_le_add (Nat.add_le_add hr hv) (Nat.succ_le_succ (Nat.zero_le _))
      _ = _ := by ring
    ) (fun p i => by
      change (A p+75000)*(n p i+1) + arena p i + 1 ≤ (A p+75001)*(arena p i+1)
      calc
        _ ≤ (A p+75000)*(arena p i+1) + arena p i + 1 := by gcongr; exact fit p i
        _ = _ := by ring)
  have scan := bounded.conform (fun _ _ => rfl) (fun _ _ => rfl)
    (u' := fun p i => Tree.fork (d p i) (send (records (v p i))))
    (v' := fun p i => send (records (permutedRow (h p i) (hd p i)
      (directedPlan (dir p i,tally (k p i)))[(s p i).val] (v p i))))
    (fun p i => congrArg (Tree.fork (d p i)) (recordForest (v p i)))
    (fun p i => recordForest (permutedRow (h p i) (hd p i) _ (v p i)))
  have parked := (familyBudget_p1 (t' := clock) (s' := arena) (prep.left (fun p i => send (records (v p i))))
    (fun _ => 1) (fun _ => 75001) (fun p i => by simpa using Nat.succ_le_succ (hc p i)) (fun p i => by
      have capA := recordVolume (hn p i) (v p i)
      change n p i + size (records (v p i)) + 1 ≤ _
      have vol := capA.trans (Nat.mul_le_mul_left 75000 (Nat.succ_le_succ (fit p i)))
      have := fit p i
      rw [show 75001 = 75000 + 1 by decide,Nat.add_mul,Nat.one_mul]
      omega))
  exact parked.sequence scan

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveSeed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating permutation headers with the reserve exponent supplied in unary -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code

/-- Reuse the unary exponent and the row query at every element of the chronological pass list. -/
theorem emittedWith_poly {H : Type} [Codec H] [Inhabited H]
    (key : Tally × (Query × BatchTicket) → H) (hk : Poly key) :
    Poly (fun z : Tally × Query => emitted (fun pass => key (z.1,pass)) z.2) := by
  have jobs : Poly (fun z : Tally × Query => passOrder z.2.2.1) := (show Poly (fun z : Tally × Query => z.2.2.1) by fun_prop).compose passOrder_poly
  have one : Poly (fun z : (Tally × Query) × BatchTicket => key (z.1.1,z.1.2,z.2)) := (show Poly (fun z : (Tally × Query) × BatchTicket => (z.1.1,z.1.2,z.2)) by fun_prop).compose hk
  have step := Poly.push (default : Tally × Query) (default : BatchTicket) one
  have result := ((Poly.identity (X := Tally × Query)).pair jobs).compose step
  exact result

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveRuler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A candidate-dependent reserve ruler for polynomial ticket compilation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space FixedCandidate EffectiveBoundedTask
open DigitPacking

open _root_.OAI.Computability.NearSquareRoot.FixedLayer (fitsOperand)

variable {P : Type} [Primcodable P] {I : P → Type}

private theorem supplyTally (D : P → ℕ) (eff : Computable D) (u : ∀ p, I p → Tree) :
    Family (fun _ _ => 0) (fun p i => (u p i).count) u (fun p i => .fork (send (tally (D p))) (u p i)) := by
  let command p := (Task.prepare 0 (send (tally (D p)))).join (pack 0)
  have effective : Effective ltr (fun p => Task.prepare 0 (send (tally (D p)))) :=
    PhysicalWalshCompile.effective_tally_prepare.comp eff
  refine ⟨command,1,effective.join
    (effective_const ltr (pack 0)),by decide,fun p => ⟨⟨(RegisterWitness.prepare_within _).mpr (by decide),
      by change 0 < 1; decide⟩,?_⟩⟩
  have run : ∃ C : ℕ, ∀ i env, Fits.value env (command p) 0 (u p i)
      (Tree.fork (send (tally (D p))) (u p i)) (C*(0+1)) :=
    (
        Exists.intro (5 * (send (tally (D p))).count + 3) fun (i : I p) (env : Env) (r : Deck) =>
          Eq.mpr
            (id
              (congrArg
                (Fits env (Prog.join (Task.prepare 0 (send (tally (D p)))) (pack 0)) (pile 0 (u p i) r)
                  (pile 0 ((send (tally (D p))).fork (u p i)) r))
                (Eq.trans (congrArg (HMul.hMul (5 * (send (tally (D p))).count + 3)) (Nat.zero_add 1))
                  (Nat.mul_one (5 * (send (tally (D p))).count + 3)))))
            (Eq.mp
              (congrArg
                (Fits env (Prog.join (Task.prepare 0 (send (tally (D p)))) (pack 0)) (pile 0 (u p i) r)
                  (pile 0 ((send (tally (D p))).fork (u p i)) r))
                (Nat.add_assoc (5 * (send (tally (D p))).count) 1 2))
              (Fits.join (Task.fits_prepare 0 (send (tally (D p))) env (pile 0 (u p i) r))
                (fits_pack (send (tally (D p))) (u p i) r 0 env))))
  simpa only [Nat.add_zero] using EffectiveBoundedTask.Runs.of_time (t := fun _ : I p => 0) run

/-- One fixed polynomial program reads a unary parameter and the runtime ticket.
Only the parameter literal depends on the candidate; the program emitting it is computable.
Every candidate has a linear-in-operand output-size, time and workspace bound. -/
theorem prepareWithTally {X Y : Type} [Codec X] [Codec Y] (f : Tally × X → Y) (poly : Poly f)
    (D : P → ℕ) (eff : Computable D) (n : ∀ p, I p → ℕ) (hn : ∀ p i, 2 ≤ n p i)
    (input : ∀ p, I p → X) (short : ∀ p, Dom (fun i => addressBits (n p i)) (fun i => size (input p i))) :
    let data p (i : I p) := (tally (D p),input p i)
    (∃ A : P → ℕ, ∀ p i, size (f (data p i)) ≤ A p*(n p i+1)) ∧
      Family n n (fun p i => send (input p i)) (fun p i => send (f (data p i))) := by
  intro data
  let k p (i : I p) := addressBits (n p i)
  have joined p : Dom (k p) (fun i => size (data p i)) := by
    simpa only [data,size_prod] using
      (((Dom.const (k p) (size (tally (D p)))).add (short p)).add (Dom.const (k p) 1))
  choose A cap using fun p => fitsOperand (n p) (hn p) ((poly.length.map (data p)).sub (joined p))
  refine ⟨⟨A,cap⟩,?_⟩
  obtain ⟨b,hb,c,C,cmd⟩ := poly
  have core : Family n n (fun p i => send (data p i)) (fun p i => send (f (data p i))) := by
    apply Family.fixed_run c
    intro p
    obtain ⟨B,time⟩ := fitsOperand (n p) (hn p) ((hb.map (data p)).sub (joined p))
    obtain ⟨L,vol⟩ := fitsOperand (n p) (hn p) (joined p)
    have rr := EffectiveBoundedTask.Runs.of_time (c := c) (t := fun i : I p => b (data p i))
      (u := fun i => send (data p i)) (v := fun i => send (f (data p i))) ⟨C,fun i => cmd (data p i)⟩
    apply rr.bound (B+1) (L+B+1)
    · intro i
      have := time i
      change b (data p i) + 1 ≤ _
      rw [Nat.add_mul]; omega
    · intro i
      have := time i
      have := vol i
      change size (data p i) + b (data p i)+1 ≤ _
      simp only [Nat.add_mul,Nat.one_mul]
      omega
  have tag := supplyTally D eff (fun p i => send (input p i))
  obtain ⟨c',R,e,hR,h⟩ := tag
  apply Family.sequence (v := fun p i => send (data p i)) _ core
  refine ⟨c',R,e,hR,fun p => ⟨(h p).1,?_⟩⟩
  obtain ⟨L,vol⟩ := fitsOperand (n p) (hn p) (short p)
  apply (h p).2.bound 1 (L+1)
  · intro i
    simp
  · intro i
    have := vol i
    change size (input p i)+1 ≤ _
    rw [Nat.add_mul]
    omega

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective compilation of the full Beneš directory from a Fourier ticket -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint EffectiveBoundedTask DigitPacking FixedLayerTickets
open ShortFourier.BatchWord Benes.PackedBatchHeader

private theorem generateTicket_poly {H : Type} [Codec H] [Inhabited H]
    (key : Tally × RowPass → H) (hp : Poly key) : Poly (generateTicket key) := by
  let keep (z : Tally × Ticket) := (z.1,PermDirectory.ticketQuery z.2)
  have input : Poly keep := (Easy.fst (X := Tally) (Y := Ticket)).poly.pair
    ((Easy.snd (X := Tally) (Y := Ticket)).poly.compose PermDirectory.ticketQuery_easy.poly)
  let emit (z : Tally × PermDirectory.Query) := PermDirectory.emitted (fun pass => key (z.1,pass)) z.2
  have output : Poly emit := PermDirectory.emittedWith_poly key hp
  exact Poly.compose (f := keep) (g := emit) input output

private theorem generateTicket_render {H : Type} [Codec H] (key : Tally × RowPass → H)
    (D : Tally) (dir : Bool) (k s : ℕ) (hs : s < (directedPlan (dir,tally k)).length) :
    send (generateTicket key (D,phaseStageTicket k dir s hs)) =
      passDirectory (fun z => key (D,z)) dir k s := by
  change send (PermDirectory.emitted (fun z => key (D,z)) (dir,tally k,tally s)) = _
  rw [PermDirectory.emitted_eq,← Task.forest_send,Task.forest_map]
  rfl

/-- The generated command supplies its own reserve exponent to a fixed directory
compiler. Each candidate handles all ticket widths, directions and legal row indices
with linear time and workspace in the operand size. -/
theorem preparePermutationTicketFamily {P : Type} [Primcodable P] {I : P → Type}
    {H : Type} [Codec H] [Inhabited H] (key : Tally × RowPass → H) (program : Poly key)
    (D : P → ℕ) (eff : Computable D) (n : ∀ p, I p → ℕ) (hn : ∀ p i, 2 ≤ n p i)
    (dir : ∀ p, I p → Bool)
    (s : ∀ p (i : I p), Fin (directedPlan (dir p i,tally (addressBits (n p i)))).length) :
    let t p (i : I p) := phaseStageTicket (addressBits (n p i)) (dir p i) (s p i).val (s p i).isLt
    let d p (i : I p) := passDirectory (fun z => key (tally (D p),z)) (dir p i) (addressBits (n p i)) (s p i).val
    (∃ A : P → ℕ, ∀ p i, (d p i).count ≤ A p*(n p i+1)) ∧ Family n n (fun p i => send (t p i)) d := by
  intro t d
  have short (p : P) : Dom (fun i => addressBits (n p i)) (fun i => size (t p i)) :=
    by
      refine ⟨1,10000000000,?_⟩
      intro i
      simpa only [pow_one] using phaseStageTicket_size (addressBits (n p i)) (dir p i) (s p i).val (s p i).isLt
  have render (p : P) (i : I p) : send (generateTicket key (tally (D p),t p i)) = d p i :=
    generateTicket_render key (tally (D p)) (dir p i) _ _ (s p i).isLt
  obtain ⟨⟨A,cap⟩,run⟩ := prepareWithTally (generateTicket key) (generateTicket_poly key program)
    D eff n hn t short
  refine ⟨⟨A,fun p i => ?_⟩,?_⟩
  · rw [← render p i]
    exact cap p i
  · rw [← funext (fun p => funext (render p))]
    exact run

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectivePlaced
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The generated Fourier opcode from one placed-batch command family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
noncomputable section

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking EffectiveBoundedTask FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open Benes.PackedBatchHeader (placedHeader placedHeader_poly)
open SynchronizedPermutationBudget (order)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)

/-- Run the placed-batch program at every chronological directory entry and return
the exact natural-order Fourier permutation output. Failed cost guesses may use a
larger workspace; the arena used by each command is measured on its executed run. -/
theorem effectivePermutationFromPlacedBatchesAt_q684_oai (D : P → ℕ) (eff : Computable D)
    (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
    (room : ∀ p i, 8*SynchronizedPermutationBudget.width (addressBits (n p i)) ≤ addressBits (n p i))
    (arena clock tick : P → ℕ → ℕ) (fit : ∀ p i, n p i ≤ arena p (n p i))
    (hc : ∀ p i, n p i ≤ clock p (n p i)) (C : P → ℕ)
    (rate : ∀ p i, (order (addressBits (n p i)) ((box (n p i)).length/4)).length * tick p (n p i) ≤
      C p*(clock p (n p i)+1))
    (kernel : PlacedBatchFamily n h dir D hd arena tick) :
    EffectiveImplementsAt n h dir hd arena clock .permutation := by
  let J p := PermutationRow (n p) (h p) (dir p)
  let ix p (e : J p) := e.val.instanceIndex
  let num p (e : J p) := n p (ix p e)
  let val p (e : J p) : Directory (num p e) := h p (ix p e)
  let mods p (e : J p) := modulus_neZero (val p e)
  let dir' p (e : J p) := dir p (ix p e)
  let pos p (e : J p) := e.val.position
  have pre := preparePermutationTicketFamily placedHeader placedHeader_poly D eff num
    (fun p e => hn p (ix p e)) dir' pos
  have all := effectivePermutationFromBatchesAt (fun p z => placedHeader (tally (D p),z)) num
    (fun p e => hn p (ix p e)) val (fun p e => hd p (ix p e)) dir' pos (fun _ e => PermutationRow.tag e)
    (fun p e => room p (ix p e)) (fun _ e => e.val.payload)
    (fun p e => arena p (num p e)) (fun p e => clock p (num p e)) (fun p e => tick p (num p e))
    (fun p e => fit p (ix p e)) (fun p e => hc p (ix p e)) C (fun p e => rate p (ix p e)) pre kernel
  apply effectivePermutationFromTicketsAt n h dir hd arena clock hn hc fit
  apply all.conform (fun _ _ => rfl) (fun _ _ => rfl) _ (fun _ _ => rfl)
  intro p e
  change Tree.fork (send (phaseStageTicket _ _ _ _)) (send (FixedCandidate.records _)) =
    Tree.fork (send (e.val.ticket (n p) (h p) (dir p))) (send (FixedCandidate.records _))
  rw [RowInput.ticket,header_at]
  rfl

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684_oai := @OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684_oai
