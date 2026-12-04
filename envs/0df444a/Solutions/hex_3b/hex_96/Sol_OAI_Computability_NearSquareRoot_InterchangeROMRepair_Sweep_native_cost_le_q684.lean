-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMRepair.Sweep.native_cost_le_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:36:54.547673+00:00
-- url     : https://prove2.me/submissions/615b1c27-60e8-4524-9ff1-13bc8d95a703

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
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Logic.Equiv.Defs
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024
import Theorems.hex_d5.hex_49.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Sweep_packed_trees_q684
import Theorems.hex_ce.hex_b5.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Sweep_pivot_budget_q684
import Theorems.hex_9b.hex_5f.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Sweep_wires_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local work and the coefficient of recursive costs in the spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax LoomRegisters InterchangeBatch
open InterchangeROMRepair.Physical (Allowance)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (pay : I → Series D)
  (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

/-- A recursive caller pays its own time/data/depth once; every other term is explicit. -/
theorem native_cost_le_q684_oai (hw : (pay i).count ≤ l i) (ac : Allowance) :
    let q := request ord P G B f l pay j p x i
    let a := nativeCost ord P G B f l pay j p half inv x i ac
    let k := localCharge b n (ord j) p half inv (header (f i) (P i) (G i) (B i))
      q.header (countRows (b:=b) ord P G B f i) (l i)
    a.time ≤ ac.time + k ∧ a.cap ≤ ac.cap + k ∧ a.depth ≤ ac.depth + k := by
  intro q a k
  let h := header (f i) (P i) (G i) (B i)
  let rows := layoutRows (b:=b) ord P G B f i
  let v (k : domain (J:=J) (b:=b) P G B f i) := x i (InterchangeSpectralRequest.swapAt j k)
  let y (k : domain (J:=J) (b:=b) P G B f i) (d : D) :=
    InterchangeSpectralRequest.advance inv (half : ZMod (p+1)) j (fun k => x i k d) k
  let u := row rows (pay i) (x i)
  let v' := row rows (pay i) v
  let y' := row rows (pay i) y
  let tag := direction (b:=b) P G B f j i
  let m := stripe rows fun a => SweepTable.mark (tag a)
  let t := Physical.Broadcast.output rows (fun _ => pay i) fun a => SweepTable.mark (tag a)
  let Q := (2*p+11)*(rows.count*(l i+1)+1)
  let Z := SweepTable.factor p half inv*(rows.count*(l i+1)+1)
  let T := headerTime (numericSpec b n [((ord j).val,(ord j).val)]) h pivotK pivotDegree
  let M := maskTime b n (ord j) h rows.count
  let F := Physical.Broadcast.factor
  let L := (Task.forest id [m,u]).count+t.count+1
  let z := pivotCost b n (ord j) h q.header u v' ac
  have bounds : L ≤ Q ∧ m.count ≤ Q ∧ t.count ≤ Q ∧ u.count ≤ Q :=
    packed_trees_q684 rows (pay i) (l i) p hw tag (x i)
  have hv : v'.count ≤ Q := (packed_trees_q684 rows (pay i) (l i) p hw tag v).2.2.2
  have hy : y'.count ≤ Q := (packed_trees_q684 rows (pay i) (l i) p hw tag y).2.2.2
  have hm : F*L ≤ F*Q := Nat.mul_le_mul_left _ bounds.1
  have w := wires_q684 (send h) u v' m t y' (uniformCost M) (uniformCost (F*L)) z (uniformCost Z)
  change a.time ≤ M + F*L + z.time + Z + 2000*wireSize (send h) u v' m t y' ∧
    a.cap ≤ M + F*L + z.cap + Z + 2000*wireSize (send h) u v' m t y' ∧
    a.depth ≤ M + F*L + z.depth + Z + 2000*wireSize (send h) u v' m t y' at w
  let K := T + 110*(q.header.count+3) + 2*Q + (send h).count + 10
  have pk : pivotLocal b n (ord j) h q.header u v' ≤ K := by
    change T + 110*((Task.forest id [q.header]).count+1)+(send h).count+u.count+v'.count+10 ≤ _
    simp only [K,Task.forest_cons,Task.forest_nil,id_eq,Tree.count]
    omega
  have pp := pivot_budget_q684 b n (ord j) h q.header u v' ac
  change z.time ≤ _ ∧ z.cap ≤ _ ∧ z.depth ≤ _ at pp
  have bw : wireSize (send h) u v' m t y' ≤ (send h).count+5*Q+1 := by unfold wireSize; omega
  change a.time ≤ ac.time + (M + F*Q + Z + T + 110*(q.header.count+3) + 2*Q + (send h).count + 10 + 2000*((send h).count+5*Q+1)) ∧
    a.cap ≤ ac.cap + (M + F*Q + Z + T + 110*(q.header.count+3) + 2*Q + (send h).count + 10 + 2000*((send h).count+5*Q+1)) ∧
    a.depth ≤ ac.depth + (M + F*Q + Z + T + 110*(q.header.count+3) + 2*Q + (send h).count + 10 + 2000*((send h).count+5*Q+1))
  dsimp only [K] at pk
  omega

end InterchangeROMRepair.Sweep

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Sweep.native_cost_le_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Sweep.native_cost_le_q684_oai
