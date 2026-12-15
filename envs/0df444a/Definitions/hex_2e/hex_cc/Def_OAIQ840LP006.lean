-- Prove2me | Definitions.hex_2e.hex_cc.Def_OAIQ840LP006
-- name    : OAIQ840LP006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:31:32.697462+00:00
-- url     : https://prove2.me/theorems/2ecc14b2-0b8f-5815-a1cd-df40fc270fd4
-- title:
--   Definitions bundle OAIQ840LP006 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3491 declarations of OpenAI's Lean: 3487 definitions, 2 inductive types or structures, 1 theorem and 1 other declaration. The definitions and types are `OAI.NumberTheory.Transcendence.Batcher.pulseBlock`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1002`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1054`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1070`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11715`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11718`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11724`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11728`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11735`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11740`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11743`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11761`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11768`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11774`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1178`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11792`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11793`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11802`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11804`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11816`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11828`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11842`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11846`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11852`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11869`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11875`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11878`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11880`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11890`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11895`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11904`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11906`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11909`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11916`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11922`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11944`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11966`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11967`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11972` and 3449 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Arith_Diophantine_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Diophantine/Transfer.lean), [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean), [`Transcendence_Mobile_Good`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Good.lean), [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean), [`Transcendence_Mobile_Steps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean), [`Transcendence_Mobile_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Transfer.lean), [`Transcendence_PadicLogarithms_SplitDrop`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/SplitDrop.lean), [`Transcendence_Shared_Batcher`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Batcher.lean), [`Transcendence_Shared_SpectralBooks_Energy`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean), [`Transcendence_Shared_SpectralBooks_Fermion`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean), [`Transcendence_Shared_SpectralBooks_Kernel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean), [`Transcendence_Tensor_Diagonal_DiskRouting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean).
--
--   **Imports.** It imports the bundles `OAIQ840LP000`, `OAIQ840LP001` and `OAIQ840LP002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ840LP008` and `OAIQ840LP009`; the proofs of `OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bit_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_Y`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_volume`, `OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.setup_valid` and `OAI_NumberTheory_Transcendence_Tensor_Dual_LaurentMultiplicity_assembled`.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Definitions.hex_6d.hex_b3.Def_OAIQ840LP000
import Definitions.hex_01.hex_76.Def_OAIQ840LP001
import Definitions.hex_99.hex_bb.Def_OAIQ840LP002

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine transfer: interfaces for assembly

* `FiniteTransfer`: fixed degrees; includes the `p`-adic case.
* `HybridTransfer`: growing degrees and quasi-polynomial measures in ℂ.

All tuple indices here in Type.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

/-! ## Fixed degree -/

export FiniteTransfer (hasFiniteMeasure_iff_int)

section

namespace HasFiniteMeasure

export FiniteTransfer (individual boxes finiteBranches of_algebraic)

end HasFiniteMeasure

namespace FiniteDiophantineType

export FiniteTransfer (adjoin algebraicClosure)

end FiniteDiophantineType

end

/-! ## Linear-hybrid to growing, finite, quasi -/

/-! ## Growing estimates -/

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

@[reducible] noncomputable def ec53842_526_1_205 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec53842_526_1_64

@[reducible] noncomputable def ec53842_526_1_233 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec53842_526_1_64

theorem ec53842_526_1_258 :
    @Filter.Tendsto Nat Nat (fun (x : Nat) ↦ x) ec53842_526_1_64 ec53842_526_1_64 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec53842_526_1_64

@[reducible] noncomputable def ec53842_526_1_271 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec53842_526_1_64

@[reducible] noncomputable def ec53842_526_1_501 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6853) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_505 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_508 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_509 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2402304) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_512 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_514 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007130534215680) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_515 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_516 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1374389533671424) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_524 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_525 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 137437904896) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_526 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 33741) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_528 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10485760) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_530 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20971520000) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_537 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_542 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_543 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_548 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4804608) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_553 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 138203136) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_561 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_564 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_569 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_572 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551615) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_627 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_514

@[reducible] noncomputable def ec53842_526_1_669 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_563

@[reducible] noncomputable def ec53842_526_1_764 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  ec53842_526_1_233 ec53842_526_1_205

@[reducible] noncomputable def ec53842_526_1_1302 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  ec53842_526_1_764 ec53842_526_1_205

@[reducible] noncomputable def ec53842_526_1_1644 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_2636 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  ec53842_526_1_233 ec53842_526_1_1302 ec53842_526_1_1302

@[reducible] noncomputable def ec53842_526_1_6425 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p

@[reducible] noncomputable def ec53842_526_1_6427 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2002 (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)

@[reducible] noncomputable def ec53842_526_1_6428 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2226 (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)

@[reducible] noncomputable def ec53842_526_1_6429 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.hcap s B

@[reducible] noncomputable def ec53842_526_1_6431 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.bits s B

@[reducible] noncomputable def ec53842_526_1_6432 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.ampU s B

@[reducible] noncomputable def ec53842_526_1_6440 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p

@[reducible] noncomputable def ec53842_526_1_6442 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead s B

@[reducible] noncomputable def ec53842_526_1_6446 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)

@[reducible] noncomputable def ec53842_526_1_6451 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s)

@[reducible] noncomputable def ec53842_526_1_6457 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)

@[reducible] noncomputable def ec53842_526_1_6467 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.log (ec53842_526_1_6457 s)

@[reducible] noncomputable def ec53842_526_1_6470 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6471 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6428 s)

@[reducible] noncomputable def ec53842_526_1_6478 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6451 s B

@[reducible] noncomputable def ec53842_526_1_6485 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_140 (ec53842_526_1_6440 s p)

@[reducible] noncomputable def ec53842_526_1_6489 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6446 s)

@[reducible] noncomputable def ec53842_526_1_6491 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_140 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6501 :
    Nat → Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1034 (ec53842_526_1_6457 s)

@[reducible] noncomputable def ec53842_526_1_6503 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6511 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_6442 s B)

@[reducible] noncomputable def ec53842_526_1_6518 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6427 s)

@[reducible] noncomputable def ec53842_526_1_6530 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_140 (ec53842_526_1_6425 s p)

@[reducible] noncomputable def ec53842_526_1_6558 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6501 s ec53842_526_1_198

@[reducible] noncomputable def ec53842_526_1_6564 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_634 (ec53842_526_1_6478 s B)

@[reducible] noncomputable def ec53842_526_1_6567 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6568 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ Real.log (ec53842_526_1_6530 s p)

@[reducible] noncomputable def ec53842_526_1_6578 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6518 s)

@[reducible] noncomputable def ec53842_526_1_6594 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6485 s p)

@[reducible] noncomputable def ec53842_526_1_6598 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6502 s)

@[reducible] noncomputable def ec53842_526_1_6615 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6467 s)

@[reducible] noncomputable def ec53842_526_1_6627 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6636 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_526_1_6469 s)

@[reducible] noncomputable def ec53842_526_1_6644 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6666 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6668 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6537 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6676 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6704 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6536 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6705 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6708 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec53842_526_1_6529 s)

@[reducible] noncomputable def ec53842_526_1_6718 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6729 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6730 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6733 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_16 (ec53842_526_1_6568 s p)

@[reducible] noncomputable def ec53842_526_1_6770 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6594 s p (ec53842_526_1_2410 s)

@[reducible] noncomputable def ec53842_526_1_6773 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6607 s)

@[reducible] noncomputable def ec53842_526_1_6796 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6607 s) ec53842_526_1_563

@[reducible] noncomputable def ec53842_526_1_6803 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6569 b inst)

@[reducible] noncomputable def ec53842_526_1_6827 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_6842 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6448 s (ec53842_526_1_6558 s)

@[reducible] noncomputable def ec53842_526_1_6879 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_634 (ec53842_526_1_6770 s p)

@[reducible] noncomputable def ec53842_526_1_6885 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6646 b inst)

@[reducible] noncomputable def ec53842_526_1_6947 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6842 s)

@[reducible] noncomputable def ec53842_526_1_6997 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_383 (ec53842_526_1_2004 (ec53842_526_1_6431 s B)) (ec53842_526_1_6568 s p)

@[reducible] noncomputable def ec53842_526_1_7065 :
    Nat → Nat.Primes → Real → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_6997 s p B)

@[reducible] noncomputable def ec53842_526_1_7094 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6879 s p (ec53842_526_1_6530 s p)

@[reducible] noncomputable def ec53842_526_1_7132 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6981 s b inst)

@[reducible] noncomputable def ec53842_526_1_7156 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7053 s b inst)

@[reducible] noncomputable def ec53842_526_1_7157 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_16 (ec53842_526_1_7094 s p)

@[reducible] noncomputable def ec53842_526_1_7172 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7055 s b inst)

@[reducible] noncomputable def ec53842_526_1_7281 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7493 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_7401 s B)

@[reducible] noncomputable def ec53842_526_1_11022 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7493 s B

@[reducible] noncomputable def ec53842_526_1_11181 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7281 s p

@[reducible] noncomputable def ec53842_526_1_11325 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6644 s B

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_326 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_327 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_328 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_330 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_331 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_402 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_490 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_562 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_1252_1_327

@[reducible] noncomputable def ec53842_1252_1_566 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec53842_1252_1_331

@[reducible] noncomputable def ec53842_1252_1_572 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_1252_1_327

@[reducible] noncomputable def ec53842_1252_1_579 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_329

@[reducible] noncomputable def ec53842_1252_1_582 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_583 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec53842_1252_1_329

@[reducible] noncomputable def ec53842_1252_1_584 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec53842_1252_1_328

@[reducible] noncomputable def ec53842_1252_1_585 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53842_1252_1_329

@[reducible] noncomputable def ec53842_1252_1_592 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec53842_1252_1_326

@[reducible] noncomputable def ec53842_1252_1_596 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53842_1252_1_330

@[reducible] noncomputable def ec53842_1252_1_600 :
    Nat → Real :=
  fun (S : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_343 S)

@[reducible] noncomputable def ec53842_1252_1_602 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53842_1252_1_340

@[reducible] noncomputable def ec53842_1252_1_607 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_1252_1_330

@[reducible] noncomputable def ec53842_1252_1_609 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_1252_1_335

@[reducible] noncomputable def ec53842_1252_1_611 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_330

@[reducible] noncomputable def ec53842_1252_1_614 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_618 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_328

@[reducible] noncomputable def ec53842_1252_1_620 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_624 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_625 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_1252_1_326

@[reducible] noncomputable def ec53842_1252_1_628 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53842_1252_1_328

@[reducible] noncomputable def ec53842_1252_1_737 :
    (ι : Type) → Fintype ι → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_832 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_853 :
    Nat → Real → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_614 c)

@[reducible] noncomputable def ec53842_1252_1_856 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 47536897508558602514894678687744) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_858 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 489) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_859 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_860 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 145071098353755500838912000) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_861 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_864 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8011776) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_867 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6118537202798053708614940491776) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_870 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_872 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_879 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 79228162514264337524823425024) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_884 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 687189524480000) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_887 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_893 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_895 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39614081257132168762411712507) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_896 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_900 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 593576231311507456) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_902 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_904 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3059268601399026854307470245888) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_906 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12089258196146291736575993) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_907 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_908 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4357548938284538563865346042527744) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_912 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6118537202798053708614940491775) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_914 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_917 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_921 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17709329492017454492155904) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_925 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 13298184015760920910233600000) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_930 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39614081257132168762411712497) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_933 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 251658240) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_939 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_614 c)

@[reducible] noncomputable def ec53842_1252_1_944 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 33741) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_945 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_951 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_737 ι ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

@[reducible] noncomputable def ec53842_1252_1_954 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1450710983537555008389119993) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_955 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39614081257132168762411712512) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_956 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_958 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_959 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1160598617588855897597928275968) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_960 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_965 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_966 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007130534215680) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_970 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9057254506496) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_972 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 46680734274277143162650624) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_984 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_985 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 132981840157609209102335999993) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_987 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 712291477573808947200) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_988 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_614 c)

@[reducible] noncomputable def ec53842_1252_1_992 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 137437904896) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_993 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 138203136) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_998 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_999 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1160598617588855897597928275967) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1002 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 270222923157004615680) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1054 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_1070 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_917

@[reducible] noncomputable def ec53842_1252_1_1178 :
    (ι : Type) → Fintype ι → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec53842_1252_1_870 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1239 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_1252_1_960

@[reducible] noncomputable def ec53842_1252_1_1340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886

@[reducible] noncomputable def ec53842_1252_1_1584 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_609 ec53842_1252_1_340

@[reducible] noncomputable def ec53842_1252_1_1683 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_572 ec53842_1252_1_331

@[reducible] noncomputable def ec53842_1252_1_2019 :
    Nat → Nat → Real :=
  fun (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec53842_1252_1_624 c) (ec53842_1252_1_620 C)

@[reducible] noncomputable def ec53842_1252_1_2167 :
    Real :=
  ec53842_1252_1_1239 ec53842_1252_1_607

@[reducible] noncomputable def ec53842_1252_1_2560 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_2167 (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_2632 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_2368 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_2729 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_2752 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_2773 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_2667 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_2813 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_2835 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_2884 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_2632 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_2894 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_2910 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1178 ι ec_h0 (ec53842_1252_1_2019 C c)

@[reducible] noncomputable def ec53842_1252_1_2917 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_1252_1_2835

@[reducible] noncomputable def ec53842_1252_1_2940 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_2947 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_2949 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_2972 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_2992 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_2997 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3007 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_1252_1_2560 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_3009 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3014 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3016 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3021 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3043 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3048 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3056 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3063 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3068 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec53842_1252_1_2773 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_3073 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3079 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3095 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3154 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_3009

@[reducible] noncomputable def ec53842_1252_1_3182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53842_1252_1_3009

@[reducible] noncomputable def ec53842_1252_1_3276 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_1252_1_3009

@[reducible] noncomputable def ec53842_1252_1_3291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_3009

@[reducible] noncomputable def ec53842_1252_1_3555 :
    Nat → Real :=
  fun (S : Nat) ↦ ec53842_1252_1_2917 (ec53842_1252_1_600 S)

@[reducible] noncomputable def ec53842_1252_1_3572 :
    Real → Real :=
  ec53842_1252_1_800 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3583 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_2917 (ec53842_1252_1_624 c)

@[reducible] noncomputable def ec53842_1252_1_3779 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec53842_1252_1_3068 ι ec_h0) ec53842_1252_1_607

@[reducible] noncomputable def ec53842_1252_1_3781 :
    Real :=
  ec53842_1252_1_1239 ec53842_1252_1_2835

@[reducible] noncomputable def ec53842_1252_1_3788 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_2917 (ec53842_1252_1_870 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_3789 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_2917 (ec53842_1252_1_988 c)

@[reducible] noncomputable def ec53842_1252_1_3811 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_1252_1_3781

@[reducible] noncomputable def ec53842_1252_1_3971 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_1252_1_3276 ec53842_1252_1_625

@[reducible] noncomputable def ec53842_1252_1_3982 :
    Real :=
  ec53842_1252_1_1054 ec53842_1252_1_3021

@[reducible] noncomputable def ec53842_1252_1_3983 :
    Real :=
  ec53842_1252_1_1054 ec53842_1252_1_3056

@[reducible] noncomputable def ec53842_1252_1_3988 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_984 ec53842_1252_1_3063

@[reducible] noncomputable def ec53842_1252_1_3996 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4141 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4147 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec53842_1252_1_988 c) ec53842_1252_1_3276

@[reducible] noncomputable def ec53842_1252_1_4156 :
    Real :=
  ec53842_1252_1_3572 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_4353 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_1239 (ec53842_1252_1_3583 c)

@[reducible] noncomputable def ec53842_1252_1_4475 :
    Nat → Real :=
  fun (S : Nat) ↦ ec53842_1252_1_1239 (ec53842_1252_1_3555 S)

@[reducible] noncomputable def ec53842_1252_1_4509 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_1252_1_3996 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_4515 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_1252_1_4141 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_4530 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1239 (ec53842_1252_1_3779 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_4553 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1239 (ec53842_1252_1_3788 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_4661 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_1239 (ec53842_1252_1_3789 c)

@[reducible] noncomputable def ec53842_1252_1_4688 :
    Nat → Real → Prop :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4693 :
    Nat → Real → Prop :=
  fun (S : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4475 S) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4813 :
    Real :=
  ec53842_1252_1_1239 ec53842_1252_1_3971

@[reducible] noncomputable def ec53842_1252_1_4858 :
    Nat → Real → Prop :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4661 c) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4865 :
    (ι : Type) → Fintype ι → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4873 :
    (ι : Type) → Fintype ι → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4881 :
    (ι : Type) → Fintype ι → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4553 ι ec_h0) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_4960 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_1178 ι ec_h0 (ec53842_1252_1_4147 c)

@[reducible] noncomputable def ec53842_1252_1_4973 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_2917 (ec53842_1252_1_2884 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_5001 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) ec53842_1252_1_4813

@[reducible] noncomputable def ec53842_1252_1_5022 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_5101 :
    Nat → Nat → Prop :=
  fun (S i : Nat) ↦ ec53842_1252_1_4693 S (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5131 :
    Nat → Nat → Prop :=
  fun (c i : Nat) ↦ ec53842_1252_1_4688 c (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5223 :
    (ι : Type) → Fintype ι → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (i : Nat) ↦ ec53842_1252_1_4873 ι ec_h0 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5257 :
    Real :=
  ec53842_1252_1_2917 ec53842_1252_1_3276

@[reducible] noncomputable def ec53842_1252_1_5267 :
    Nat → Nat → Prop :=
  fun (c i : Nat) ↦ ec53842_1252_1_4858 c (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5268 :
    (ι : Type) → Fintype ι → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (i : Nat) ↦ ec53842_1252_1_4865 ι ec_h0 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5277 :
    (ι : Type) → Fintype ι → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (i : Nat) ↦ ec53842_1252_1_4881 ι ec_h0 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5313 :
    Real :=
  ec53842_1252_1_3154 ec53842_1252_1_2947

@[reducible] noncomputable def ec53842_1252_1_5371 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_1252_1_5022 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_5626 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1239 (ec53842_1252_1_4973 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_5645 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_3811 (ec53842_1252_1_2910 ι ec_h0 C c)

@[reducible] noncomputable def ec53842_1252_1_5870 :
    (ι : Type) → Fintype ι → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5626 ι ec_h0 C) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_5881 :
    Real :=
  ec53842_1252_1_1239 ec53842_1252_1_5257

@[reducible] noncomputable def ec53842_1252_1_5896 :
    (ι : Type) → Fintype ι → Nat → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_6052 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_5881 (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_6157 :
    (ι : Type) → Fintype ι → Nat → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C i : Nat) ↦ ec53842_1252_1_5870 ι ec_h0 C (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_6169 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c i : Nat) ↦ ec53842_1252_1_5896 ι ec_h0 C c (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_6408 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_1252_1_6052 (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_6461 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_3811 (ec53842_1252_1_4147 c)

@[reducible] noncomputable def ec53842_1252_1_6653 :
    Nat → Real → Prop :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_6943 :
    Nat → Nat → Prop :=
  fun (c i : Nat) ↦ ec53842_1252_1_6653 c (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_6987 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_3811 (ec53842_1252_1_4960 ι ec_h0 c)

@[reducible] noncomputable def ec53842_1252_1_7149 :
    (ι : Type) → Fintype ι → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6987 ι ec_h0 c) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_7439 :
    (ι : Type) → Fintype ι → Nat → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c i : Nat) ↦ ec53842_1252_1_7149 ι ec_h0 c (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_11715 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_872 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11718 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11724 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_11728 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s)

@[reducible] noncomputable def ec53842_1252_1_11735 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4530 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11740 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_2773 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11743 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_951 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11761 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4553 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11768 :
    (ι : Type) → Fintype ι → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_737 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11774 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_861 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11792 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_832 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11793 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)

@[reducible] noncomputable def ec53842_1252_1_11802 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_11804 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_6987 ι ec_h0 c

@[reducible] noncomputable def ec53842_1252_1_11816 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_239 k)

@[reducible] noncomputable def ec53842_1252_1_11828 :
    Nat → Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_1801 (ec53842_1252_1_11793 s)

@[reducible] noncomputable def ec53842_1252_1_11841 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 k) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_11842 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)

@[reducible] noncomputable def ec53842_1252_1_11846 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_2632 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_11852 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_11869 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11875 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_5626 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_11878 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_11880 :
    Nat → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_11718 d ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_11890 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_2884 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_11895 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)

@[reducible] noncomputable def ec53842_1252_1_11904 :
    (ι : Type) → (d : Nat) → (β : Type) → [Fintype (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d)] → [Fintype β] → Fintype (Sum (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) β) :=
  fun (ι : Type) (d : Nat) ↦ instFintypeSum (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d)

@[reducible] noncomputable def ec53842_1252_1_11906 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11909 :
    Type → Nat → Type → Type :=
  fun (ι : Type) (d : Nat) ↦ Sum (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d)

@[reducible] noncomputable def ec53842_1252_1_11916 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11922 :
    Nat → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_11718 d ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_11944 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_11825 s)

@[reducible] noncomputable def ec53842_1252_1_11966 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_11868 s)

@[reducible] noncomputable def ec53842_1252_1_11967 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11916 d)

@[reducible] noncomputable def ec53842_1252_1_11972 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11768 ι ec_h0 (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11975 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11906 d)

@[reducible] noncomputable def ec53842_1252_1_11984 :
    Nat → Real → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k)

@[reducible] noncomputable def ec53842_1252_1_11986 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_11923 s)

@[reducible] noncomputable def ec53842_1252_1_12006 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12009 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5645 ι ec_h0 C c

@[reducible] noncomputable def ec53842_1252_1_12012 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_11718 d (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_12022 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_11907 s)

@[reducible] noncomputable def ec53842_1252_1_12031 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_11924 s)

@[reducible] noncomputable def ec53842_1252_1_12035 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11724 s (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_12044 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11828 s ec53842_1252_1_536

@[reducible] noncomputable def ec53842_1252_1_12049 :
    Nat → Real → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k)

@[reducible] noncomputable def ec53842_1252_1_12051 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_11914 s)

@[reducible] noncomputable def ec53842_1252_1_12079 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12080 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11902 s)

@[reducible] noncomputable def ec53842_1252_1_12082 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11907 s)

@[reducible] noncomputable def ec53842_1252_1_12086 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11924 s)

@[reducible] noncomputable def ec53842_1252_1_12088 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11825 s)

@[reducible] noncomputable def ec53842_1252_1_12091 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_11908 s)

@[reducible] noncomputable def ec53842_1252_1_12092 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_1252_1_11835 s)

@[reducible] noncomputable def ec53842_1252_1_12093 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_12098 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11855 s)

@[reducible] noncomputable def ec53842_1252_1_12099 :
    Nat → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_11975 d ec53842_1252_1_3048

@[reducible] noncomputable def ec53842_1252_1_12102 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_11914 s)

@[reducible] noncomputable def ec53842_1252_1_12103 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11924 s)

@[reducible] noncomputable def ec53842_1252_1_12104 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11825 s) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12105 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_11886 s)

@[reducible] noncomputable def ec53842_1252_1_12109 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_1252_1_11838 s)

@[reducible] noncomputable def ec53842_1252_1_12110 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_11868 s)

@[reducible] noncomputable def ec53842_1252_1_12112 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_11907 s)

@[reducible] noncomputable def ec53842_1252_1_12113 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_11868 s)

@[reducible] noncomputable def ec53842_1252_1_12114 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_11914 s)

@[reducible] noncomputable def ec53842_1252_1_12117 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12119 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_11838 s)

@[reducible] noncomputable def ec53842_1252_1_12120 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11881 s)

@[reducible] noncomputable def ec53842_1252_1_12121 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11912 s)

@[reducible] noncomputable def ec53842_1252_1_12124 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12125 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12044 s)

@[reducible] noncomputable def ec53842_1252_1_12126 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11000) (ec53842_1252_1_11852 s)

@[reducible] noncomputable def ec53842_1252_1_12128 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11960 s ec53842_1252_1_1340

@[reducible] noncomputable def ec53842_1252_1_12129 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11887 d)

@[reducible] noncomputable def ec53842_1252_1_12130 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)

@[reducible] noncomputable def ec53842_1252_1_12131 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12132 :
    Nat → Real :=
  fun (k : Nat) ↦ ec53842_1252_1_12049 k ec53842_1252_1_3095

@[reducible] noncomputable def ec53842_1252_1_12133 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30001) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12134 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec53842_1252_1_11895 k)

@[reducible] noncomputable def ec53842_1252_1_12135 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12004 s ec53842_1252_1_1340

@[reducible] noncomputable def ec53842_1252_1_12136 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_11923 s)

@[reducible] noncomputable def ec53842_1252_1_12137 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12138 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11908 s)

@[reducible] noncomputable def ec53842_1252_1_12140 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11859 s)

@[reducible] noncomputable def ec53842_1252_1_12142 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12006 s ec53842_1252_1_2972

@[reducible] noncomputable def ec53842_1252_1_12143 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11914 s)

@[reducible] noncomputable def ec53842_1252_1_12146 :
    Nat → Real :=
  fun (k : Nat) ↦ ec53842_1252_1_11984 k ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12147 :
    Nat → Real :=
  fun (k : Nat) ↦ ec53842_1252_1_12049 k ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12150 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12151 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11902 s)

@[reducible] noncomputable def ec53842_1252_1_12153 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11859 s)

@[reducible] noncomputable def ec53842_1252_1_12155 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12156 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11921 s)

@[reducible] noncomputable def ec53842_1252_1_12158 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec53842_1252_1_11906 d)

@[reducible] noncomputable def ec53842_1252_1_12159 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11886 s) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12161 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11845 s)

@[reducible] noncomputable def ec53842_1252_1_12162 :
    Nat → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_11975 d ec53842_1252_1_3021

@[reducible] noncomputable def ec53842_1252_1_12163 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53842_1252_1_11852 s)

@[reducible] noncomputable def ec53842_1252_1_12166 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_12169 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)

@[reducible] noncomputable def ec53842_1252_1_12172 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11923 s) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12174 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_11868 s)

@[reducible] noncomputable def ec53842_1252_1_12175 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11923 s)

@[reducible] noncomputable def ec53842_1252_1_12182 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11872 s)

@[reducible] noncomputable def ec53842_1252_1_12189 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec53842_1252_1_11852 s)

@[reducible] noncomputable def ec53842_1252_1_12192 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11914 s)

@[reducible] noncomputable def ec53842_1252_1_12193 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_11881 s)

@[reducible] noncomputable def ec53842_1252_1_12194 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12197 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11860 C d)

@[reducible] noncomputable def ec53842_1252_1_12198 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12199 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11907 s)

@[reducible] noncomputable def ec53842_1252_1_12200 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11835 s)

@[reducible] noncomputable def ec53842_1252_1_12202 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12203 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11000) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12206 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11920 s)

@[reducible] noncomputable def ec53842_1252_1_12207 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11825 s)

@[reducible] noncomputable def ec53842_1252_1_12209 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11868 s)

@[reducible] noncomputable def ec53842_1252_1_12210 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11912 s)

@[reducible] noncomputable def ec53842_1252_1_12211 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_11895 k)

@[reducible] noncomputable def ec53842_1252_1_12212 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)

@[reducible] noncomputable def ec53842_1252_1_12215 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11886 s)

@[reducible] noncomputable def ec53842_1252_1_12216 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11994 s ec53842_1252_1_1340

@[reducible] noncomputable def ec53842_1252_1_12219 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11955 s ec53842_1252_1_1340

@[reducible] noncomputable def ec53842_1252_1_12220 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec53842_1252_1_11878 s)

@[reducible] noncomputable def ec53842_1252_1_12221 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11832 s)

@[reducible] noncomputable def ec53842_1252_1_12222 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11860 C d)

@[reducible] noncomputable def ec53842_1252_1_12228 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11894 s)

@[reducible] noncomputable def ec53842_1252_1_12230 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11881 s) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12238 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12166 s)

@[reducible] noncomputable def ec53842_1252_1_12239 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_11948 s)

@[reducible] noncomputable def ec53842_1252_1_12246 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_12213 s)

@[reducible] noncomputable def ec53842_1252_1_12247 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11944 s)

@[reducible] noncomputable def ec53842_1252_1_12249 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_12252 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11948 s) ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_12253 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_12139 s)

@[reducible] noncomputable def ec53842_1252_1_12257 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12039 s)

@[reducible] noncomputable def ec53842_1252_1_12258 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_12074 s)

@[reducible] noncomputable def ec53842_1252_1_12261 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3154 (ec53842_1252_1_12207 s)

@[reducible] noncomputable def ec53842_1252_1_12267 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11999 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12269 :
    Nat → Nat → Nat → Real → Real :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12183 C c d)

@[reducible] noncomputable def ec53842_1252_1_12272 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)

@[reducible] noncomputable def ec53842_1252_1_12277 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12029 s)

@[reducible] noncomputable def ec53842_1252_1_12278 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12032 s)

@[reducible] noncomputable def ec53842_1252_1_12281 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11948 s)

@[reducible] noncomputable def ec53842_1252_1_12285 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3572 (ec53842_1252_1_12097 s)

@[reducible] noncomputable def ec53842_1252_1_12288 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)

@[reducible] noncomputable def ec53842_1252_1_12292 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12045 s)

@[reducible] noncomputable def ec53842_1252_1_12297 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12031 s)

@[reducible] noncomputable def ec53842_1252_1_12299 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12022 s)

@[reducible] noncomputable def ec53842_1252_1_12302 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12135 s)

@[reducible] noncomputable def ec53842_1252_1_12303 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11999 ι ec_h0 d) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12304 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3154 (ec53842_1252_1_12192 s)

@[reducible] noncomputable def ec53842_1252_1_12308 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12029 s)

@[reducible] noncomputable def ec53842_1252_1_12310 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12209 s)

@[reducible] noncomputable def ec53842_1252_1_12312 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3154 (ec53842_1252_1_12086 s)

@[reducible] noncomputable def ec53842_1252_1_12316 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_3154 (ec53842_1252_1_12082 s)

@[reducible] noncomputable def ec53842_1252_1_12317 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12051 s)

@[reducible] noncomputable def ec53842_1252_1_12320 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)

@[reducible] noncomputable def ec53842_1252_1_12323 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12138 s)

@[reducible] noncomputable def ec53842_1252_1_12324 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_12325 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11860 C d) (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_12330 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11999 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12342 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)

@[reducible] noncomputable def ec53842_1252_1_12348 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12088 s)

@[reducible] noncomputable def ec53842_1252_1_12350 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12320 s)

@[reducible] noncomputable def ec53842_1252_1_12351 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12116 k d)

@[reducible] noncomputable def ec53842_1252_1_12354 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d)

@[reducible] noncomputable def ec53842_1252_1_12358 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12324 s)

@[reducible] noncomputable def ec53842_1252_1_12360 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12130 k)

@[reducible] noncomputable def ec53842_1252_1_12370 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12278 s)

@[reducible] noncomputable def ec53842_1252_1_12371 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12221 s)

@[reducible] noncomputable def ec53842_1252_1_12372 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12323 s ec53842_1252_1_3048

@[reducible] noncomputable def ec53842_1252_1_12374 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12187 s)

@[reducible] noncomputable def ec53842_1252_1_12375 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12310 s ec53842_1252_1_3095

@[reducible] noncomputable def ec53842_1252_1_12376 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)

@[reducible] noncomputable def ec53842_1252_1_12377 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_12219 s)

@[reducible] noncomputable def ec53842_1252_1_12383 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12175 s)

@[reducible] noncomputable def ec53842_1252_1_12386 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12272 s)

@[reducible] noncomputable def ec53842_1252_1_12390 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec53842_1252_1_12128 s)

@[reducible] noncomputable def ec53842_1252_1_12391 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec53842_1252_1_12169 k)

@[reducible] noncomputable def ec53842_1252_1_12393 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12123 s)

@[reducible] noncomputable def ec53842_1252_1_12394 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12205 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12396 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12183 C c d)

@[reducible] noncomputable def ec53842_1252_1_12397 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12310 s ec53842_1252_1_2992

@[reducible] noncomputable def ec53842_1252_1_12400 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12130 k)

@[reducible] noncomputable def ec53842_1252_1_12402 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12192 s) ec53842_1252_1_3095

@[reducible] noncomputable def ec53842_1252_1_12403 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12310 s ec53842_1252_1_2947

@[reducible] noncomputable def ec53842_1252_1_12406 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_12135 s)

@[reducible] noncomputable def ec53842_1252_1_12407 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4096) (ec53842_1252_1_12128 s)

@[reducible] noncomputable def ec53842_1252_1_12408 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12169 k)

@[reducible] noncomputable def ec53842_1252_1_12410 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12120 s)

@[reducible] noncomputable def ec53842_1252_1_12411 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12135 s)

@[reducible] noncomputable def ec53842_1252_1_12412 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12219 s)

@[reducible] noncomputable def ec53842_1252_1_12414 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12169 k)

@[reducible] noncomputable def ec53842_1252_1_12417 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12419 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12107 s)

@[reducible] noncomputable def ec53842_1252_1_12422 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec53842_1252_1_12212 d)

@[reducible] noncomputable def ec53842_1252_1_12429 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12183 C c d)

@[reducible] noncomputable def ec53842_1252_1_12430 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12151 s)

@[reducible] noncomputable def ec53842_1252_1_12434 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12277 s)

@[reducible] noncomputable def ec53842_1252_1_12436 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12130 k) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12438 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_12135 s)

@[reducible] noncomputable def ec53842_1252_1_12441 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12215 s) ec53842_1252_1_2992

@[reducible] noncomputable def ec53842_1252_1_12443 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12082 s) ec53842_1252_1_3095

@[reducible] noncomputable def ec53842_1252_1_12446 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)

@[reducible] noncomputable def ec53842_1252_1_12447 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53842_1252_1_12128 s)

@[reducible] noncomputable def ec53842_1252_1_12448 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_12128 s)

@[reducible] noncomputable def ec53842_1252_1_12453 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12215 s)

@[reducible] noncomputable def ec53842_1252_1_12455 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12175 s) ec53842_1252_1_3095

@[reducible] noncomputable def ec53842_1252_1_12458 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12216 s)

@[reducible] noncomputable def ec53842_1252_1_12459 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12120 s) ec53842_1252_1_3095

@[reducible] noncomputable def ec53842_1252_1_12462 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12288 s)

@[reducible] noncomputable def ec53842_1252_1_12463 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12128 s) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12464 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_12128 s)

@[reducible] noncomputable def ec53842_1252_1_12465 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_12135 s)

@[reducible] noncomputable def ec53842_1252_1_12466 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12128 s)

@[reducible] noncomputable def ec53842_1252_1_12480 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12446 d)

@[reducible] noncomputable def ec53842_1252_1_12481 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)

@[reducible] noncomputable def ec53842_1252_1_12488 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_12299 s)

@[reducible] noncomputable def ec53842_1252_1_12490 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12281 s) ec53842_1252_1_2947

@[reducible] noncomputable def ec53842_1252_1_12492 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12411 s)

@[reducible] noncomputable def ec53842_1252_1_12493 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec53842_1252_1_12324 s)

@[reducible] noncomputable def ec53842_1252_1_12497 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_12297 s)

@[reducible] noncomputable def ec53842_1252_1_12501 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_12324 s)

@[reducible] noncomputable def ec53842_1252_1_12503 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12466 s)

@[reducible] noncomputable def ec53842_1252_1_12507 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec53842_1252_1_12277 s)

@[reducible] noncomputable def ec53842_1252_1_12512 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)

@[reducible] noncomputable def ec53842_1252_1_12524 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53842_1252_1_12257 s)

@[reducible] noncomputable def ec53842_1252_1_12526 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12275 s)

@[reducible] noncomputable def ec53842_1252_1_12529 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12277 s)

@[reducible] noncomputable def ec53842_1252_1_12537 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12324 s)

@[reducible] noncomputable def ec53842_1252_1_12555 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12298 ι ec_h0 C d)

@[reducible] noncomputable def ec53842_1252_1_12562 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12279 s)

@[reducible] noncomputable def ec53842_1252_1_12583 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12353 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12596 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12503 s ec53842_1252_1_3043

@[reducible] noncomputable def ec53842_1252_1_12598 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12400 k)

@[reducible] noncomputable def ec53842_1252_1_12605 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)

@[reducible] noncomputable def ec53842_1252_1_12608 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12414 k)

@[reducible] noncomputable def ec53842_1252_1_12616 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12492 s ec53842_1252_1_2992

@[reducible] noncomputable def ec53842_1252_1_12619 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12503 s ec53842_1252_1_2992

@[reducible] noncomputable def ec53842_1252_1_12621 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec53842_1252_1_12414 k)

@[reducible] noncomputable def ec53842_1252_1_12631 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12512 s)

@[reducible] noncomputable def ec53842_1252_1_12633 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12269 C c d (ec53842_1252_1_11760 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_12640 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12503 s ec53842_1252_1_3101

@[reducible] noncomputable def ec53842_1252_1_12642 :
    Nat → Nat → Real :=
  fun (c s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12389 c s)

@[reducible] noncomputable def ec53842_1252_1_12644 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12355 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12654 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12503 s ec53842_1252_1_3079

@[reducible] noncomputable def ec53842_1252_1_12659 :
    Nat → Nat → Real :=
  fun (c s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12418 c s)

@[reducible] noncomputable def ec53842_1252_1_12664 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12466 s)

@[reducible] noncomputable def ec53842_1252_1_12672 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12440 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12674 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12353 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12675 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12492 s ec53842_1252_1_3101

@[reducible] noncomputable def ec53842_1252_1_12679 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12503 s ec53842_1252_1_2949

@[reducible] noncomputable def ec53842_1252_1_12708 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12723 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_12537 s)

@[reducible] noncomputable def ec53842_1252_1_12724 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_12743 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12508 s)

@[reducible] noncomputable def ec53842_1252_1_12757 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12765 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_12529 s)

@[reducible] noncomputable def ec53842_1252_1_12769 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12481 k d)

@[reducible] noncomputable def ec53842_1252_1_12798 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12537 s) ec53842_1252_1_2992

@[reducible] noncomputable def ec53842_1252_1_12821 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12837 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11967 d (ec53842_1252_1_12330 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12840 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12605 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12845 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12583 ι ec_h0 d) ec53842_1252_1_2947

@[reducible] noncomputable def ec53842_1252_1_12862 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12866 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11975 d (ec53842_1252_1_12267 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12883 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12902 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_11984 k (ec53842_1252_1_12446 d)

@[reducible] noncomputable def ec53842_1252_1_12914 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12756 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_12958 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12238 s (ec53842_1252_1_12166 s)

@[reducible] noncomputable def ec53842_1252_1_12973 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12769 k d)

@[reducible] noncomputable def ec53842_1252_1_12976 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12750 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_13010 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_3021

@[reducible] noncomputable def ec53842_1252_1_13028 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12834 s)

@[reducible] noncomputable def ec53842_1252_1_13166 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13028 s)

@[reducible] noncomputable def ec53842_1252_1_13191 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12238 s (ec53842_1252_1_12512 s)

@[reducible] noncomputable def ec53842_1252_1_13192 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13029 ι ec_h0 c d s)

@[reducible] noncomputable def ec53842_1252_1_13221 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13095 ι ec_h0 c d s)

@[reducible] noncomputable def ec53842_1252_1_13326 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_11967 d (ec53842_1252_1_12976 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_13327 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_11967 d (ec53842_1252_1_12914 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_17634 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12351 k d

@[reducible] noncomputable def ec53842_1252_1_17637 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12481 k d

@[reducible] noncomputable def ec53842_1252_1_17638 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12376 k d

@[reducible] noncomputable def ec53842_1252_1_17640 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12769 k d

@[reducible] noncomputable def ec53842_1252_1_18513 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12481 k d

@[reducible] noncomputable def ec53842_1252_1_18515 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12351 k d

@[reducible] noncomputable def ec53842_1252_1_18795 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12902 k d

@[reducible] noncomputable def ec53842_1252_1_18797 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12769 k d

@[reducible] noncomputable def ec53842_1252_1_18809 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11774 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_18817 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12376 k d

@[reducible] noncomputable def ec53842_1252_1_18819 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12481 k d

@[reducible] noncomputable def ec53842_1252_1_18830 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12351 k d

@[reducible] noncomputable def ec53842_1252_1_18841 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12644 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18843 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12672 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18844 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12605 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18849 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12840 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18902 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12862 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_18960 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_18797 k d

@[reducible] noncomputable def ec53842_1252_1_18961 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_18809 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_18963 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18844 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18964 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18843 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18967 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18849 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18976 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18841 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19031 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_18817 k d

@[reducible] noncomputable def ec53842_1252_1_19032 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_18795 k d

@[reducible] noncomputable def ec53842_1252_1_19042 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_18797 k d

@[reducible] noncomputable def ec53842_1252_1_19214 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_12222 C d

@[reducible] noncomputable def ec53842_1252_1_19221 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12396 C c d

@[reducible] noncomputable def ec53842_1252_1_19223 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_11875 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_19226 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_11846 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_19233 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C d : Nat) ↦ ec53842_1252_1_12555 ι ec_h0 C d

@[reducible] noncomputable def ec53842_1252_1_19234 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12883 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19276 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_12222 C d

@[reducible] noncomputable def ec53842_1252_1_19280 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12396 C c d

@[reducible] noncomputable def ec53842_1252_1_19282 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12883 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19355 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_12222 C d

@[reducible] noncomputable def ec53842_1252_1_19358 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12396 C c d

@[reducible] noncomputable def ec53842_1252_1_19360 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12674 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19361 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12267 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19362 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12866 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19366 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12883 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19417 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_12197 C d

@[reducible] noncomputable def ec53842_1252_1_19419 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12429 C c d

@[reducible] noncomputable def ec53842_1252_1_19422 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12821 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19462 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_12197 C d

@[reducible] noncomputable def ec53842_1252_1_19463 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12429 C c d

@[reducible] noncomputable def ec53842_1252_1_19467 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12821 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19511 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11743 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19599 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_12197 C d

@[reducible] noncomputable def ec53842_1252_1_19600 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12330 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19612 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12583 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19616 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12837 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19618 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12429 C c d

@[reducible] noncomputable def ec53842_1252_1_19633 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12821 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19683 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.hcap s B

@[reducible] noncomputable def ec53842_1252_1_19687 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_11728 s B

@[reducible] noncomputable def ec53842_1252_1_19699 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.ampU s B

@[reducible] noncomputable def ec53842_1252_1_19738 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p

@[reducible] noncomputable def ec53842_1252_1_19752 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead s B

@[reducible] noncomputable def ec53842_1252_1_19754 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec53842_1252_1_19755 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p

@[reducible] noncomputable def ec53842_1252_1_19761 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ Real.exp (ec53842_1252_1_19752 s B)

@[reducible] noncomputable def ec53842_1252_1_19770 :
    Nat → Nat.Primes → Nat → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_689 (ec53842_1252_1_19738 s p)

@[reducible] noncomputable def ec53842_1252_1_19776 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1280 (ec53842_1252_1_19687 s B)

@[reducible] noncomputable def ec53842_1252_1_19780 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_19738 s p)

@[reducible] noncomputable def ec53842_1252_1_19800 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12125 s (ec53842_1252_1_19699 s B)

@[reducible] noncomputable def ec53842_1252_1_19811 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19828 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19832 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19734 s B) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_19835 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_19780 s p)

@[reducible] noncomputable def ec53842_1252_1_19837 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19734 s B)

@[reducible] noncomputable def ec53842_1252_1_19850 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_19737 p)

@[reducible] noncomputable def ec53842_1252_1_19857 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)

@[reducible] noncomputable def ec53842_1252_1_19860 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12386 s (ec53842_1252_1_19754 B)

@[reducible] noncomputable def ec53842_1252_1_19867 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12350 s (ec53842_1252_1_19754 B)

@[reducible] noncomputable def ec53842_1252_1_19880 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19775 s B)

@[reducible] noncomputable def ec53842_1252_1_19891 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B)

@[reducible] noncomputable def ec53842_1252_1_19894 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19776 s B (ec53842_1252_1_11962 s)

@[reducible] noncomputable def ec53842_1252_1_19900 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19787 s B)

@[reducible] noncomputable def ec53842_1252_1_19908 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_261 (ec53842_1252_1_19800 s B)

@[reducible] noncomputable def ec53842_1252_1_19918 :
    Nat.Primes → Real → Real :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_19857 p)

@[reducible] noncomputable def ec53842_1252_1_19920 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19827 s B)

@[reducible] noncomputable def ec53842_1252_1_19923 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12015 s (ec53842_1252_1_19857 p)

@[reducible] noncomputable def ec53842_1252_1_19925 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19857 p) ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_19928 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_19837 s B)

@[reducible] noncomputable def ec53842_1252_1_19931 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12015 s (ec53842_1252_1_19850 p)

@[reducible] noncomputable def ec53842_1252_1_19936 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19891 s B ec53842_1252_1_327

@[reducible] noncomputable def ec53842_1252_1_19939 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_19918 p ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_19943 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19857 p)

@[reducible] noncomputable def ec53842_1252_1_19956 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)

@[reducible] noncomputable def ec53842_1252_1_19973 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)

@[reducible] noncomputable def ec53842_1252_1_19979 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_19906 s B)

@[reducible] noncomputable def ec53842_1252_1_19984 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19899 s B)

@[reducible] noncomputable def ec53842_1252_1_19992 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12562 s) (ec53842_1252_1_19837 s B)

@[reducible] noncomputable def ec53842_1252_1_19995 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_19911 s p)

@[reducible] noncomputable def ec53842_1252_1_20000 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19918 p (ec53842_1252_1_11855 s)

@[reducible] noncomputable def ec53842_1252_1_20001 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19915 s B)

@[reducible] noncomputable def ec53842_1252_1_20005 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19891 s B (ec53842_1252_1_12419 s)

@[reducible] noncomputable def ec53842_1252_1_20006 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_19923 s p)

@[reducible] noncomputable def ec53842_1252_1_20008 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19891 s B (ec53842_1252_1_12342 s)

@[reducible] noncomputable def ec53842_1252_1_20019 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19923 s p)

@[reducible] noncomputable def ec53842_1252_1_20021 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19968 s B)

@[reducible] noncomputable def ec53842_1252_1_20027 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12015 s (ec53842_1252_1_19939 p)

@[reducible] noncomputable def ec53842_1252_1_20034 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_19943 p)

@[reducible] noncomputable def ec53842_1252_1_20038 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_19923 s p)

@[reducible] noncomputable def ec53842_1252_1_20046 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20021 s B ec53842_1252_1_965

@[reducible] noncomputable def ec53842_1252_1_20048 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19943 p) (ec53842_1252_1_12098 s)

@[reducible] noncomputable def ec53842_1252_1_20052 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20002 s p)

@[reducible] noncomputable def ec53842_1252_1_20054 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)

@[reducible] noncomputable def ec53842_1252_1_20055 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20019 s p)

@[reducible] noncomputable def ec53842_1252_1_20056 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20021 s B ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_20060 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19988 s B)

@[reducible] noncomputable def ec53842_1252_1_20061 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19999 s p)

@[reducible] noncomputable def ec53842_1252_1_20065 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20000 s p)

@[reducible] noncomputable def ec53842_1252_1_20069 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12631 s (ec53842_1252_1_19973 s p)

@[reducible] noncomputable def ec53842_1252_1_20070 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19956 s B) ec53842_1252_1_2947

@[reducible] noncomputable def ec53842_1252_1_20077 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_13166 s (ec53842_1252_1_19973 s p)

@[reducible] noncomputable def ec53842_1252_1_20078 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19968 s B)

@[reducible] noncomputable def ec53842_1252_1_20096 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)

@[reducible] noncomputable def ec53842_1252_1_20099 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20025 s p)

@[reducible] noncomputable def ec53842_1252_1_20104 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20055 s p ec53842_1252_1_2992

@[reducible] noncomputable def ec53842_1252_1_20105 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_20022 s p)

@[reducible] noncomputable def ec53842_1252_1_20128 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20099 s p)

@[reducible] noncomputable def ec53842_1252_1_20134 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20053 s B)

@[reducible] noncomputable def ec53842_1252_1_20136 :
    Nat → Nat → Real → Real :=
  fun (c s : Nat) (B : Real) ↦ ec53842_1252_1_853 c (ec53842_1252_1_20054 s B)

@[reducible] noncomputable def ec53842_1252_1_20150 :
    Nat → Nat → Real → Real :=
  fun (c s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)

@[reducible] noncomputable def ec53842_1252_1_20151 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_20078 s B)

@[reducible] noncomputable def ec53842_1252_1_20153 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20075 s B)

@[reducible] noncomputable def ec53842_1252_1_20164 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20128 s p ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_20174 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)

@[reducible] noncomputable def ec53842_1252_1_20176 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_20105 s p)

@[reducible] noncomputable def ec53842_1252_1_20179 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_20099 s p)

@[reducible] noncomputable def ec53842_1252_1_20182 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_20099 s p)

@[reducible] noncomputable def ec53842_1252_1_20183 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20102 s p)

@[reducible] noncomputable def ec53842_1252_1_20185 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20107 s p)

@[reducible] noncomputable def ec53842_1252_1_20194 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12743 s) (ec53842_1252_1_20096 s p)

@[reducible] noncomputable def ec53842_1252_1_20198 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)

@[reducible] noncomputable def ec53842_1252_1_20223 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20182 c s p)

@[reducible] noncomputable def ec53842_1252_1_20233 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_20182 c s p)

@[reducible] noncomputable def ec53842_1252_1_20235 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_20164 s p)

@[reducible] noncomputable def ec53842_1252_1_20251 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53842_1252_1_20198 s p)

@[reducible] noncomputable def ec53842_1252_1_20259 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)

@[reducible] noncomputable def ec53842_1252_1_20262 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20214 s p)

@[reducible] noncomputable def ec53842_1252_1_20265 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20198 s p)

@[reducible] noncomputable def ec53842_1252_1_20271 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_20198 s p)

@[reducible] noncomputable def ec53842_1252_1_20277 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20225 s p)

@[reducible] noncomputable def ec53842_1252_1_20283 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20249 s p)

@[reducible] noncomputable def ec53842_1252_1_20288 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20218 s p)

@[reducible] noncomputable def ec53842_1252_1_20294 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20240 s p)

@[reducible] noncomputable def ec53842_1252_1_20305 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_20288 s p)

@[reducible] noncomputable def ec53842_1252_1_20312 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53842_1252_1_20271 c s p)

@[reducible] noncomputable def ec53842_1252_1_20316 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20039 s p) (ec53842_1252_1_19986 s p)

@[reducible] noncomputable def ec53842_1252_1_20324 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20282 c s p)

@[reducible] noncomputable def ec53842_1252_1_20332 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20288 s p)

@[reducible] noncomputable def ec53842_1252_1_20336 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20296 c s p)

@[reducible] noncomputable def ec53842_1252_1_20343 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20283 s p)

@[reducible] noncomputable def ec53842_1252_1_20345 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_20283 s p)

@[reducible] noncomputable def ec53842_1252_1_20369 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20345 c s p)

@[reducible] noncomputable def ec53842_1252_1_20409 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20387 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20451 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20054 s B)

@[reducible] noncomputable def ec53842_1252_1_20493 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20455 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20525 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20332 s p)

@[reducible] noncomputable def ec53842_1252_1_22409 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19811 s B

@[reducible] noncomputable def ec53842_1252_1_22412 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20054 s B

@[reducible] noncomputable def ec53842_1252_1_22438 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19956 s B

@[reducible] noncomputable def ec53842_1252_1_22931 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19931 s p

@[reducible] noncomputable def ec53842_1252_1_22934 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20316 s p

@[reducible] noncomputable def ec53842_1252_1_22950 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19995 s p

@[reducible] noncomputable def ec53842_1252_1_22953 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20176 s p

@[reducible] noncomputable def ec53842_1252_1_22961 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20105 s p

@[reducible] noncomputable def ec53842_1252_1_23455 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20153 s B

@[reducible] noncomputable def ec53842_1252_1_23457 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20060 s B

@[reducible] noncomputable def ec53842_1252_1_23470 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19984 s B

@[reducible] noncomputable def ec53842_1252_1_23543 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19837 s B

@[reducible] noncomputable def ec53842_1252_1_23546 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19920 s B

@[reducible] noncomputable def ec53842_1252_1_23548 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19984 s B

@[reducible] noncomputable def ec53842_1252_1_23574 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19956 s B

@[reducible] noncomputable def ec53842_1252_1_23575 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20054 s B

@[reducible] noncomputable def ec53842_1252_1_23576 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20001 s B

@[reducible] noncomputable def ec53842_1252_1_23584 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20134 s B

@[reducible] noncomputable def ec53842_1252_1_23589 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19880 s B

@[reducible] noncomputable def ec53842_1252_1_23608 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20054 s B

@[reducible] noncomputable def ec53842_1252_1_23611 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19920 s B

@[reducible] noncomputable def ec53842_1252_1_23640 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20262 s p

@[reducible] noncomputable def ec53842_1252_1_23648 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19973 s p

@[reducible] noncomputable def ec53842_1252_1_23654 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20277 s p

@[reducible] noncomputable def ec53842_1252_1_23658 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20343 s p

@[reducible] noncomputable def ec53842_1252_1_23659 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20052 s p

@[reducible] noncomputable def ec53842_1252_1_23660 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20283 s p

@[reducible] noncomputable def ec53842_1252_1_23662 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20065 s p

@[reducible] noncomputable def ec53842_1252_1_23663 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20104 s p

@[reducible] noncomputable def ec53842_1252_1_23665 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20019 s p

@[reducible] noncomputable def ec53842_1252_1_23667 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20038 s p

@[reducible] noncomputable def ec53842_1252_1_23669 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19811 s B

@[reducible] noncomputable def ec53842_1252_1_23674 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19956 s B

@[reducible] noncomputable def ec53842_1252_1_23677 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20198 s p

@[reducible] noncomputable def ec53842_1252_1_23679 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19923 s p

@[reducible] noncomputable def ec53842_1252_1_23681 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20054 s B

@[reducible] noncomputable def ec53842_1252_1_23685 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20369 c s p

@[reducible] noncomputable def ec53842_1252_1_23691 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20345 c s p

@[reducible] noncomputable def ec53842_1252_1_23693 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20324 c s p

@[reducible] noncomputable def ec53842_1252_1_23694 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20336 c s p

@[reducible] noncomputable def ec53842_1252_1_23723 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19860 s B

@[reducible] noncomputable def ec53842_1252_1_23734 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19880 s B

@[reducible] noncomputable def ec53842_1252_1_23740 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19811 s B

@[reducible] noncomputable def ec53842_1252_1_23866 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19956 s B

@[reducible] noncomputable def ec53842_1252_1_23867 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19811 s B

@[reducible] noncomputable def ec53842_1252_1_23869 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20332 s p

@[reducible] noncomputable def ec53842_1252_1_23870 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19984 s B

@[reducible] noncomputable def ec53842_1252_1_23871 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20305 s p

@[reducible] noncomputable def ec53842_1252_1_23872 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20288 s p

@[reducible] noncomputable def ec53842_1252_1_23873 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20054 s B

@[reducible] noncomputable def ec53842_1252_1_23874 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20008 s B

@[reducible] noncomputable def ec53842_1252_1_23875 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20038 s p

@[reducible] noncomputable def ec53842_1252_1_23879 :
    Nat → Nat → Real → Real :=
  fun (c s : Nat) (B : Real) ↦ ec53842_1252_1_20150 c s B

@[reducible] noncomputable def ec53842_1252_1_23880 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20493 c s p B

@[reducible] noncomputable def ec53842_1252_1_23926 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20056 s B

@[reducible] noncomputable def ec53842_1252_1_23933 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19900 s B

@[reducible] noncomputable def ec53842_1252_1_23936 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20099 s p

@[reducible] noncomputable def ec53842_1252_1_23937 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19811 s B

@[reducible] noncomputable def ec53842_1252_1_23940 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19837 s B

@[reducible] noncomputable def ec53842_1252_1_23952 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20164 s p

@[reducible] noncomputable def ec53842_1252_1_23953 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19956 s B

@[reducible] noncomputable def ec53842_1252_1_23955 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20054 s B

@[reducible] noncomputable def ec53842_1252_1_23969 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20233 c s p

@[reducible] noncomputable def ec53842_1252_1_23970 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20271 c s p

@[reducible] noncomputable def ec53842_1252_1_23971 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20182 c s p

@[reducible] noncomputable def ec53842_1252_1_23973 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20235 c s p

@[reducible] noncomputable def ec53842_1252_1_23974 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20259 c s p

@[reducible] noncomputable def ec53842_1252_1_23981 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20409 c s p B

@[reducible] noncomputable def ec53842_1252_1_24002 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23955 s B

@[reducible] noncomputable def ec53842_1252_1_24011 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23953 s B

@[reducible] noncomputable def ec53842_1252_1_24018 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23937 s B

@[reducible] noncomputable def ec53842_1252_1_24034 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23940 s B

@[reducible] noncomputable def ec53842_1252_1_24051 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23933 s B

@[reducible] noncomputable def ec53842_1252_1_24053 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23926 s B

@[reducible] noncomputable def ec53842_1252_1_24061 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23974 c s p

@[reducible] noncomputable def ec53842_1252_1_24072 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23981 c s p B

@[reducible] noncomputable def ec53842_1252_1_24084 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23952 s p

@[reducible] noncomputable def ec53842_1252_1_24086 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23936 s p

@[reducible] noncomputable def ec53842_1252_1_24088 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23971 c s p

@[reducible] noncomputable def ec53842_1252_1_24089 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23973 c s p

@[reducible] noncomputable def ec53842_1252_1_24091 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23970 c s p

@[reducible] noncomputable def ec53842_1252_1_24092 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23969 c s p

@[reducible] noncomputable def ec53842_1252_1_24103 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24086 s p

@[reducible] noncomputable def ec53842_1252_1_24104 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24084 s p

@[reducible] noncomputable def ec53842_1252_1_24106 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24088 c s p

@[reducible] noncomputable def ec53842_1252_1_24107 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24091 c s p

@[reducible] noncomputable def ec53842_1252_1_24108 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24089 c s p

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout)

@[reducible] noncomputable def ec99905_771_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_27

@[reducible] noncomputable def ec99905_771_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_33

@[reducible] noncomputable def ec99905_771_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_30

@[reducible] noncomputable def ec99905_771_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_30

@[reducible] noncomputable def ec99905_771_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_28

@[reducible] noncomputable def ec99905_771_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_31

@[reducible] noncomputable def ec99905_771_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_32

@[reducible] noncomputable def ec99905_771_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_32

@[reducible] noncomputable def ec99905_771_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_33

@[reducible] noncomputable def ec99905_771_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_27

@[reducible] noncomputable def ec99905_771_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_31

@[reducible] noncomputable def ec99905_771_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_28

@[reducible] noncomputable def ec99905_771_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_56 :
    Nat :=
  ec99905_771_1_37 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_57 :
    Nat :=
  ec99905_771_1_51 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_58 :
    Nat :=
  ec99905_771_1_53 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_59 :
    Nat :=
  ec99905_771_1_49 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_61 :
    Nat :=
  ec99905_771_1_39 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_65 :
    Nat :=
  ec99905_771_1_43 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_66 :
    Nat :=
  ec99905_771_1_40 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_67 :
    Nat :=
  ec99905_771_1_36 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_68 :
    Nat :=
  ec99905_771_1_38 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_69 :
    Nat :=
  ec99905_771_1_35 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_70 :
    Nat :=
  ec99905_771_1_34 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_71 :
    Nat :=
  ec99905_771_1_46 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_63

@[reducible] noncomputable def ec99905_771_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_63

@[reducible] noncomputable def ec99905_771_1_76 :
    Nat :=
  ec99905_771_1_35 ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_79 :
    Nat :=
  ec99905_771_1_37 ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_80 :
    Nat :=
  ec99905_771_1_36 ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_81 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_771_1_61

@[reducible] noncomputable def ec99905_771_1_82 :
    Nat :=
  ec99905_771_1_46 ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_83 :
    Nat :=
  ec99905_771_1_43 ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_84 :
    Nat :=
  ec99905_771_1_49 ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_85 :
    Nat :=
  ec99905_771_1_34 ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_86 :
    Nat :=
  ec99905_771_1_72 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_88 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_771_1_56

@[reducible] noncomputable def ec99905_771_1_89 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_771_1_68

@[reducible] noncomputable def ec99905_771_1_90 :
    Nat :=
  ec99905_771_1_40 ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_91 :
    Nat :=
  Nat.mul (nat_lit 6552551424) ec99905_771_1_70

@[reducible] noncomputable def ec99905_771_1_92 :
    Nat :=
  ec99905_771_1_38 ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_93 :
    Nat :=
  ec99905_771_1_73 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_94 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_59

@[reducible] noncomputable def ec99905_771_1_97 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_771_1_58

@[reducible] noncomputable def ec99905_771_1_98 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_65

@[reducible] noncomputable def ec99905_771_1_99 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_71

@[reducible] noncomputable def ec99905_771_1_100 :
    Nat :=
  ec99905_771_1_51 ec99905_771_1_9

@[reducible] noncomputable def ec99905_771_1_101 :
    Nat :=
  ec99905_771_1_53 ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_102 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_771_1_59

@[reducible] noncomputable def ec99905_771_1_106 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_76

@[reducible] noncomputable def ec99905_771_1_107 :
    Nat :=
  ec99905_771_1_73 ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_108 :
    Nat :=
  ec99905_771_1_40 ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_109 :
    Nat :=
  ec99905_771_1_46 ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_110 :
    Nat :=
  ec99905_771_1_39 ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_111 :
    Nat :=
  ec99905_771_1_49 ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_112 :
    Nat :=
  ec99905_771_1_51 ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_113 :
    Nat :=
  ec99905_771_1_37 ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_114 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_86

@[reducible] noncomputable def ec99905_771_1_115 :
    Nat :=
  ec99905_771_1_43 ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_116 :
    Nat :=
  ec99905_771_1_36 ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_117 :
    Nat :=
  ec99905_771_1_35 ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_118 :
    Nat :=
  ec99905_771_1_34 ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_119 :
    Nat :=
  ec99905_771_1_72 ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_120 :
    Nat :=
  ec99905_771_1_38 ec99905_771_1_21

@[reducible] noncomputable def ec99905_771_1_121 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_771_1_90

@[reducible] noncomputable def ec99905_771_1_122 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_101

@[reducible] noncomputable def ec99905_771_1_123 :
    Nat :=
  Nat.mul (nat_lit 655360) ec99905_771_1_85

@[reducible] noncomputable def ec99905_771_1_124 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294280100184062)) ec99905_771_1_102

@[reducible] noncomputable def ec99905_771_1_126 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_771_1_110

@[reducible] noncomputable def ec99905_771_1_127 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_108

@[reducible] noncomputable def ec99905_771_1_128 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_116

@[reducible] noncomputable def ec99905_771_1_130 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_771_1_119

@[reducible] noncomputable def ec99905_771_1_131 :
    Nat :=
  ec99905_771_1_73 ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_132 :
    Nat :=
  ec99905_771_1_72 ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_134 :
    Nat :=
  ec99905_771_1_73 ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_135 :
    Nat :=
  ec99905_771_1_72 ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_136 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_130

@[reducible] noncomputable def ec99905_771_1_138 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_134

@[reducible] noncomputable def ec99905_771_1_139 :
    Real :=
  Real.exp ec99905_771_1_137

@[reducible] noncomputable def ec99905_771_1_142 :
    Nat :=
  Nat.add ec99905_771_1_80 ec99905_771_1_56

@[reducible] noncomputable def ec99905_771_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_771_1_139

@[reducible] noncomputable def ec99905_771_1_149 :
    Nat :=
  Nat.add ec99905_771_1_79 ec99905_771_1_88

@[reducible] noncomputable def ec99905_771_1_151 :
    Nat :=
  Nat.add ec99905_771_1_97 ec99905_771_1_92

@[reducible] noncomputable def ec99905_771_1_158 :
    Nat :=
  Nat.add ec99905_771_1_117 ec99905_771_1_82

@[reducible] noncomputable def ec99905_771_1_159 :
    Nat :=
  Nat.add ec99905_771_1_120 ec99905_771_1_89

@[reducible] noncomputable def ec99905_771_1_160 :
    Nat :=
  Nat.add ec99905_771_1_91 ec99905_771_1_111

@[reducible] noncomputable def ec99905_771_1_161 :
    Nat :=
  Nat.add ec99905_771_1_118 ec99905_771_1_84

@[reducible] noncomputable def ec99905_771_1_163 :
    Nat :=
  Nat.add ec99905_771_1_123 ec99905_771_1_94

@[reducible] noncomputable def ec99905_771_1_165 :
    Nat :=
  Nat.add ec99905_771_1_106 ec99905_771_1_99

@[reducible] noncomputable def ec99905_771_1_166 :
    Nat :=
  Nat.add ec99905_771_1_81 ec99905_771_1_112

@[reducible] noncomputable def ec99905_771_1_168 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_151

@[reducible] noncomputable def ec99905_771_1_169 :
    Nat :=
  Nat.add ec99905_771_1_127 ec99905_771_1_98

@[reducible] noncomputable def ec99905_771_1_170 :
    Nat :=
  Nat.add ec99905_771_1_121 ec99905_771_1_115

@[reducible] noncomputable def ec99905_771_1_172 :
    Nat :=
  Nat.add ec99905_771_1_126 ec99905_771_1_100

@[reducible] noncomputable def ec99905_771_1_173 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_158

@[reducible] noncomputable def ec99905_771_1_174 :
    Nat :=
  ec99905_771_1_0 ec99905_771_1_160

@[reducible] noncomputable def ec99905_771_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_771_1_166

@[reducible] noncomputable def ec99905_771_1_176 :
    Nat :=
  ec99905_771_1_0 ec99905_771_1_161

@[reducible] noncomputable def ec99905_771_1_177 :
    Nat :=
  Nat.add ec99905_771_1_107 ec99905_771_1_131

@[reducible] noncomputable def ec99905_771_1_178 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_170

@[reducible] noncomputable def ec99905_771_1_180 :
    Nat :=
  Nat.add ec99905_771_1_138 ec99905_771_1_114

@[reducible] noncomputable def ec99905_771_1_185 :
    Nat :=
  Nat.add ec99905_771_1_128 ec99905_771_1_149

@[reducible] noncomputable def ec99905_771_1_187 :
    Nat :=
  Nat.add ec99905_771_1_122 ec99905_771_1_159

@[reducible] noncomputable def ec99905_771_1_191 :
    Nat :=
  Nat.add ec99905_771_1_124 ec99905_771_1_176

@[reducible] noncomputable def ec99905_771_1_193 :
    Nat :=
  Nat.add ec99905_771_1_177 ec99905_771_1_135

@[reducible] noncomputable def ec99905_771_1_195 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_193

@[reducible] noncomputable def ec99905_771_1_199 :
    Nat :=
  Nat.add ec99905_771_1_163 ec99905_771_1_174

@[reducible] noncomputable def ec99905_771_1_234 :
    Nat :=
  Nat.add ec99905_771_1_180 ec99905_771_1_195

@[reducible] noncomputable def ec99905_1511_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_33

@[reducible] noncomputable def ec99905_1511_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_33

@[reducible] noncomputable def ec99905_1511_1_49 :
    Nat :=
  ec99905_1511_1_46 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_53 :
    Nat :=
  ec99905_1511_1_43 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_48

@[reducible] noncomputable def ec99905_1511_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_56

@[reducible] noncomputable def ec99905_1511_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_48

@[reducible] noncomputable def ec99905_1511_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_74 :
    Real :=
  ec99905_1511_1_14 ec99905_1511_1_36

@[reducible] noncomputable def ec99905_1511_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_56

@[reducible] noncomputable def ec99905_1511_1_77 :
    Nat :=
  ec99905_1511_1_62 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_81 :
    Nat :=
  ec99905_1511_1_61 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_83 :
    Nat :=
  ec99905_1511_1_75 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_86 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_1511_1_53

@[reducible] noncomputable def ec99905_1511_1_87 :
    Nat :=
  ec99905_1511_1_69 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_88 :
    Nat :=
  ec99905_1511_1_46 ec99905_1511_1_15

@[reducible] noncomputable def ec99905_1511_1_95 :
    Nat :=
  ec99905_1511_1_43 ec99905_1511_1_15

@[reducible] noncomputable def ec99905_1511_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_91

@[reducible] noncomputable def ec99905_1511_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_91

@[reducible] noncomputable def ec99905_1511_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_76

@[reducible] noncomputable def ec99905_1511_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_76

@[reducible] noncomputable def ec99905_1511_1_111 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1511_1_77

@[reducible] noncomputable def ec99905_1511_1_113 :
    Nat :=
  ec99905_1511_1_101 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_114 :
    Nat :=
  ec99905_1511_1_75 ec99905_1511_1_0

@[reducible] noncomputable def ec99905_1511_1_117 :
    Nat :=
  ec99905_1511_1_61 ec99905_1511_1_13

@[reducible] noncomputable def ec99905_1511_1_121 :
    Nat :=
  ec99905_1511_1_99 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_122 :
    Nat :=
  ec99905_1511_1_102 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_124 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1511_1_88

@[reducible] noncomputable def ec99905_1511_1_127 :
    Nat :=
  ec99905_1511_1_97 ec99905_1511_1_7

@[reducible] noncomputable def ec99905_1511_1_128 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_1511_1_122

@[reducible] noncomputable def ec99905_1511_1_129 :
    Nat :=
  ec99905_1511_1_62 ec99905_1511_1_29

@[reducible] noncomputable def ec99905_1511_1_131 :
    Nat :=
  ec99905_1511_1_69 ec99905_1511_1_34

@[reducible] noncomputable def ec99905_1511_1_133 :
    Nat :=
  ec99905_1511_1_102 ec99905_1511_1_16

@[reducible] noncomputable def ec99905_1511_1_134 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1511_1_122

@[reducible] noncomputable def ec99905_1511_1_135 :
    Nat :=
  ec99905_1511_1_75 ec99905_1511_1_29

@[reducible] noncomputable def ec99905_1511_1_136 :
    Nat :=
  ec99905_1511_1_101 ec99905_1511_1_16

@[reducible] noncomputable def ec99905_1511_1_137 :
    Nat :=
  ec99905_1511_1_99 ec99905_1511_1_7

@[reducible] noncomputable def ec99905_1511_1_139 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_1511_1_113

@[reducible] noncomputable def ec99905_1511_1_144 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_1511_1_129

@[reducible] noncomputable def ec99905_1511_1_148 :
    Nat :=
  ec99905_1511_1_99 ec99905_1511_1_27

@[reducible] noncomputable def ec99905_1511_1_149 :
    Nat :=
  ec99905_1511_1_101 ec99905_1511_1_31

@[reducible] noncomputable def ec99905_1511_1_150 :
    Nat :=
  ec99905_1511_1_102 ec99905_1511_1_31

@[reducible] noncomputable def ec99905_1511_1_151 :
    Nat :=
  Nat.add ec99905_1511_1_136 (nat_lit 0)

@[reducible] noncomputable def ec99905_1511_1_153 :
    Nat :=
  ec99905_1511_1_97 ec99905_1511_1_27

@[reducible] noncomputable def ec99905_1511_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_145

@[reducible] noncomputable def ec99905_1511_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_145

@[reducible] noncomputable def ec99905_1511_1_157 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_1511_1_134

@[reducible] noncomputable def ec99905_1511_1_159 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_1511_1_149

@[reducible] noncomputable def ec99905_1511_1_160 :
    Nat :=
  ec99905_1511_1_155 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_162 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_1511_1_150

@[reducible] noncomputable def ec99905_1511_1_163 :
    Nat :=
  ec99905_1511_1_102 ec99905_1511_1_47

@[reducible] noncomputable def ec99905_1511_1_164 :
    Nat :=
  ec99905_1511_1_154 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_165 :
    Nat :=
  ec99905_1511_1_97 ec99905_1511_1_54

@[reducible] noncomputable def ec99905_1511_1_173 :
    Nat :=
  ec99905_1511_1_11 ec99905_1511_1_151

@[reducible] noncomputable def ec99905_1511_1_176 :
    Nat :=
  ec99905_1511_1_155 ec99905_1511_1_1

@[reducible] noncomputable def ec99905_1511_1_177 :
    Nat :=
  ec99905_1511_1_154 ec99905_1511_1_1

@[reducible] noncomputable def ec99905_1511_1_179 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1511_1_182 :
    Real :=
  Real.exp ec99905_1511_1_179

@[reducible] noncomputable def ec99905_1511_1_187 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_1511_1_176

@[reducible] noncomputable def ec99905_1511_1_188 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1511_1_176

@[reducible] noncomputable def ec99905_1511_1_192 :
    Nat :=
  Nat.add ec99905_1511_1_87 ec99905_1511_1_117

@[reducible] noncomputable def ec99905_1511_1_194 :
    Nat :=
  ec99905_1511_1_155 ec99905_1511_1_28

@[reducible] noncomputable def ec99905_1511_1_195 :
    Nat :=
  ec99905_1511_1_154 ec99905_1511_1_28

@[reducible] noncomputable def ec99905_1511_1_197 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_1511_1_177

@[reducible] noncomputable def ec99905_1511_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1511_1_182

@[reducible] noncomputable def ec99905_1511_1_205 :
    Nat :=
  ec99905_1511_1_155 ec99905_1511_1_57

@[reducible] noncomputable def ec99905_1511_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1511_1_193

@[reducible] noncomputable def ec99905_1511_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_1511_1_193

@[reducible] noncomputable def ec99905_1511_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_1511_1_193

@[reducible] noncomputable def ec99905_1511_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_1511_1_193

@[reducible] noncomputable def ec99905_1511_1_214 :
    Nat :=
  Nat.add ec99905_1511_1_131 ec99905_1511_1_81

@[reducible] noncomputable def ec99905_1511_1_215 :
    Nat :=
  ec99905_1511_1_154 ec99905_1511_1_57

@[reducible] noncomputable def ec99905_1511_1_225 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1844674407370955161529)) ec99905_1511_1_188

@[reducible] noncomputable def ec99905_1511_1_229 :
    Nat :=
  ec99905_1511_1_155 ec99905_1511_1_93

@[reducible] noncomputable def ec99905_1511_1_230 :
    Nat :=
  ec99905_1511_1_154 ec99905_1511_1_93

@[reducible] noncomputable def ec99905_1511_1_231 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_1511_1_205

@[reducible] noncomputable def ec99905_1511_1_232 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1511_1_215

@[reducible] noncomputable def ec99905_1511_1_235 :
    Nat :=
  Nat.add ec99905_1511_1_127 ec99905_1511_1_121

@[reducible] noncomputable def ec99905_1511_1_238 :
    Nat :=
  Nat.add ec99905_1511_1_111 ec99905_1511_1_135

@[reducible] noncomputable def ec99905_1511_1_245 :
    Nat :=
  ec99905_1511_1_155 ec99905_1511_1_115

@[reducible] noncomputable def ec99905_1511_1_246 :
    Nat :=
  ec99905_1511_1_154 ec99905_1511_1_115

@[reducible] noncomputable def ec99905_1511_1_248 :
    Nat :=
  Nat.add ec99905_1511_1_144 ec99905_1511_1_114

@[reducible] noncomputable def ec99905_1511_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249

@[reducible] noncomputable def ec99905_1511_1_251 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_1511_1_238

@[reducible] noncomputable def ec99905_1511_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249

@[reducible] noncomputable def ec99905_1511_1_253 :
    Nat :=
  ec99905_1511_1_154 ec99905_1511_1_130

@[reducible] noncomputable def ec99905_1511_1_254 :
    Nat :=
  Nat.add ec99905_1511_1_153 ec99905_1511_1_137

@[reducible] noncomputable def ec99905_1511_1_255 :
    Nat :=
  ec99905_1511_1_250 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_256 :
    Nat :=
  ec99905_1511_1_252 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_258 :
    Nat :=
  ec99905_1511_1_155 ec99905_1511_1_130

@[reducible] noncomputable def ec99905_1511_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257

@[reducible] noncomputable def ec99905_1511_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257

@[reducible] noncomputable def ec99905_1511_1_264 :
    Nat :=
  ec99905_1511_1_263 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_265 :
    Nat :=
  Nat.add ec99905_1511_1_139 ec99905_1511_1_163

@[reducible] noncomputable def ec99905_1511_1_266 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_2

@[reducible] noncomputable def ec99905_1511_1_267 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_2

@[reducible] noncomputable def ec99905_1511_1_268 :
    Nat :=
  Nat.add ec99905_1511_1_159 ec99905_1511_1_128

@[reducible] noncomputable def ec99905_1511_1_269 :
    Nat :=
  ec99905_1511_1_260 (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_1511_1_58 ec99905_1511_1_207

@[reducible] noncomputable def ec99905_1511_1_271 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_5

@[reducible] noncomputable def ec99905_1511_1_272 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_1511_1_269

@[reducible] noncomputable def ec99905_1511_1_273 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_5

@[reducible] noncomputable def ec99905_1511_1_275 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_24

@[reducible] noncomputable def ec99905_1511_1_276 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1511_1_264

@[reducible] noncomputable def ec99905_1511_1_277 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_1511_1_264

@[reducible] noncomputable def ec99905_1511_1_278 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_24

@[reducible] noncomputable def ec99905_1511_1_279 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_1511_1_264

@[reducible] noncomputable def ec99905_1511_1_280 :
    Nat :=
  Nat.add ec99905_1511_1_165 ec99905_1511_1_148

@[reducible] noncomputable def ec99905_1511_1_282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_1511_1_268

@[reducible] noncomputable def ec99905_1511_1_283 :
    Nat :=
  ec99905_1511_1_11 ec99905_1511_1_265

@[reducible] noncomputable def ec99905_1511_1_284 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_52

@[reducible] noncomputable def ec99905_1511_1_285 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_37

@[reducible] noncomputable def ec99905_1511_1_287 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_37

@[reducible] noncomputable def ec99905_1511_1_288 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_52

@[reducible] noncomputable def ec99905_1511_1_289 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 604462891360570513596612607)) ec99905_1511_1_276

@[reducible] noncomputable def ec99905_1511_1_294 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_82

@[reducible] noncomputable def ec99905_1511_1_295 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_51

@[reducible] noncomputable def ec99905_1511_1_296 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_1511_1_285

@[reducible] noncomputable def ec99905_1511_1_297 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_82

@[reducible] noncomputable def ec99905_1511_1_298 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1511_1_287

@[reducible] noncomputable def ec99905_1511_1_299 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_51

@[reducible] noncomputable def ec99905_1511_1_303 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_119

@[reducible] noncomputable def ec99905_1511_1_304 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_119

@[reducible] noncomputable def ec99905_1511_1_305 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_80

@[reducible] noncomputable def ec99905_1511_1_306 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_80

@[reducible] noncomputable def ec99905_1511_1_307 :
    Nat → Nat :=
  Nat.add ec99905_1511_1_305

@[reducible] noncomputable def ec99905_1511_1_313 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_138

@[reducible] noncomputable def ec99905_1511_1_314 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_112

@[reducible] noncomputable def ec99905_1511_1_316 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_112

@[reducible] noncomputable def ec99905_1511_1_317 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_138

@[reducible] noncomputable def ec99905_1511_1_322 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_132

@[reducible] noncomputable def ec99905_1511_1_323 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_143

@[reducible] noncomputable def ec99905_1511_1_325 :
    Nat :=
  Nat.add ec99905_1511_1_160 ec99905_1511_1_231

@[reducible] noncomputable def ec99905_1511_1_326 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_143

@[reducible] noncomputable def ec99905_1511_1_329 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_132

@[reducible] noncomputable def ec99905_1511_1_335 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_152

@[reducible] noncomputable def ec99905_1511_1_336 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_167

@[reducible] noncomputable def ec99905_1511_1_340 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_167

@[reducible] noncomputable def ec99905_1511_1_342 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_152

@[reducible] noncomputable def ec99905_1511_1_343 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_178

@[reducible] noncomputable def ec99905_1511_1_344 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_166

@[reducible] noncomputable def ec99905_1511_1_346 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_1511_1_336

@[reducible] noncomputable def ec99905_1511_1_347 :
    Nat :=
  Nat.add ec99905_1511_1_197 ec99905_1511_1_229

@[reducible] noncomputable def ec99905_1511_1_348 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_178

@[reducible] noncomputable def ec99905_1511_1_349 :
    Nat :=
  Nat.add ec99905_1511_1_230 ec99905_1511_1_194

@[reducible] noncomputable def ec99905_1511_1_350 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_166

@[reducible] noncomputable def ec99905_1511_1_351 :
    Nat :=
  Nat.add ec99905_1511_1_232 ec99905_1511_1_187

@[reducible] noncomputable def ec99905_1511_1_352 :
    Nat :=
  Nat.add ec99905_1511_1_253 ec99905_1511_1_164

@[reducible] noncomputable def ec99905_1511_1_354 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_175

@[reducible] noncomputable def ec99905_1511_1_356 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_175

@[reducible] noncomputable def ec99905_1511_1_357 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_191

@[reducible] noncomputable def ec99905_1511_1_358 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_191

@[reducible] noncomputable def ec99905_1511_1_359 :
    Nat :=
  ec99905_1511_1_6 ec99905_1511_1_349

@[reducible] noncomputable def ec99905_1511_1_360 :
    Nat :=
  ec99905_1511_1_6 ec99905_1511_1_347

@[reducible] noncomputable def ec99905_1511_1_361 :
    Nat :=
  Nat.add ec99905_1511_1_195 ec99905_1511_1_258

@[reducible] noncomputable def ec99905_1511_1_362 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_196

@[reducible] noncomputable def ec99905_1511_1_363 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_196

@[reducible] noncomputable def ec99905_1511_1_365 :
    Nat :=
  Nat.add ec99905_1511_1_283 ec99905_1511_1_157

@[reducible] noncomputable def ec99905_1511_1_366 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_203

@[reducible] noncomputable def ec99905_1511_1_367 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_203

@[reducible] noncomputable def ec99905_1511_1_371 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_211

@[reducible] noncomputable def ec99905_1511_1_372 :
    Nat :=
  Nat.add ec99905_1511_1_173 ec99905_1511_1_282

@[reducible] noncomputable def ec99905_1511_1_373 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_1511_1_363

@[reducible] noncomputable def ec99905_1511_1_374 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_211

@[reducible] noncomputable def ec99905_1511_1_377 :
    Nat :=
  ec99905_1511_1_252 ec99905_1511_1_237

@[reducible] noncomputable def ec99905_1511_1_379 :
    Nat :=
  ec99905_1511_1_250 ec99905_1511_1_237

@[reducible] noncomputable def ec99905_1511_1_381 :
    Nat :=
  ec99905_1511_1_6 ec99905_1511_1_361

@[reducible] noncomputable def ec99905_1511_1_382 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_236

@[reducible] noncomputable def ec99905_1511_1_384 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_1511_1_371

@[reducible] noncomputable def ec99905_1511_1_387 :
    Nat :=
  ec99905_1511_1_260 ec99905_1511_1_247

@[reducible] noncomputable def ec99905_1511_1_388 :
    Nat :=
  ec99905_1511_1_263 ec99905_1511_1_247

@[reducible] noncomputable def ec99905_1511_1_392 :
    Nat :=
  Nat.add ec99905_1511_1_254 ec99905_1511_1_280

@[reducible] noncomputable def ec99905_1511_1_395 :
    Nat :=
  Nat.add ec99905_1511_1_266 ec99905_1511_1_278

@[reducible] noncomputable def ec99905_1511_1_403 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_395

@[reducible] noncomputable def ec99905_1511_1_406 :
    Nat :=
  Nat.add ec99905_1511_1_298 ec99905_1511_1_279

@[reducible] noncomputable def ec99905_1511_1_407 :
    Nat :=
  Nat.add ec99905_1511_1_246 ec99905_1511_1_325

@[reducible] noncomputable def ec99905_1511_1_408 :
    Nat :=
  Nat.add ec99905_1511_1_255 ec99905_1511_1_323

@[reducible] noncomputable def ec99905_1511_1_409 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359)) ec99905_1511_1_406

@[reducible] noncomputable def ec99905_1511_1_410 :
    Nat :=
  ec99905_1511_1_6 ec99905_1511_1_407

@[reducible] noncomputable def ec99905_1511_1_411 :
    Nat :=
  Nat.add ec99905_1511_1_225 ec99905_1511_1_359

@[reducible] noncomputable def ec99905_1511_1_412 :
    Nat :=
  Nat.add ec99905_1511_1_352 ec99905_1511_1_245

@[reducible] noncomputable def ec99905_1511_1_413 :
    Nat :=
  Nat.add ec99905_1511_1_316 ec99905_1511_1_271

@[reducible] noncomputable def ec99905_1511_1_414 :
    Nat :=
  Nat.add ec99905_1511_1_294 ec99905_1511_1_304

@[reducible] noncomputable def ec99905_1511_1_415 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_413

@[reducible] noncomputable def ec99905_1511_1_416 :
    Nat :=
  ec99905_1511_1_6 ec99905_1511_1_412

@[reducible] noncomputable def ec99905_1511_1_417 :
    Nat :=
  Nat.add ec99905_1511_1_313 ec99905_1511_1_297

@[reducible] noncomputable def ec99905_1511_1_419 :
    Nat :=
  Nat.add ec99905_1511_1_272 ec99905_1511_1_342

@[reducible] noncomputable def ec99905_1511_1_420 :
    Nat :=
  Nat.add ec99905_1511_1_342 ec99905_1511_1_277

@[reducible] noncomputable def ec99905_1511_1_421 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_414

@[reducible] noncomputable def ec99905_1511_1_422 :
    Nat :=
  Nat.add ec99905_1511_1_357 ec99905_1511_1_267

@[reducible] noncomputable def ec99905_1511_1_424 :
    Nat :=
  ec99905_1511_1_307 ec99905_1511_1_314

@[reducible] noncomputable def ec99905_1511_1_427 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767998)) ec99905_1511_1_419

@[reducible] noncomputable def ec99905_1511_1_433 :
    Nat :=
  Nat.add ec99905_1511_1_343 ec99905_1511_1_284

@[reducible] noncomputable def ec99905_1511_1_436 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_422

@[reducible] noncomputable def ec99905_1511_1_439 :
    Nat :=
  Nat.add ec99905_1511_1_303 ec99905_1511_1_340

@[reducible] noncomputable def ec99905_1511_1_441 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_433

@[reducible] noncomputable def ec99905_1511_1_442 :
    Nat :=
  Nat.add ec99905_1511_1_275 ec99905_1511_1_379

@[reducible] noncomputable def ec99905_1511_1_443 :
    Nat :=
  Nat.add ec99905_1511_1_356 ec99905_1511_1_295

@[reducible] noncomputable def ec99905_1511_1_445 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_439

@[reducible] noncomputable def ec99905_1511_1_447 :
    Nat :=
  Nat.add ec99905_1511_1_326 ec99905_1511_1_340

@[reducible] noncomputable def ec99905_1511_1_448 :
    Nat :=
  Nat.add ec99905_1511_1_317 ec99905_1511_1_348

@[reducible] noncomputable def ec99905_1511_1_449 :
    Nat :=
  Nat.add ec99905_1511_1_335 ec99905_1511_1_322

@[reducible] noncomputable def ec99905_1511_1_450 :
    Nat :=
  ec99905_1511_1_307 ec99905_1511_1_354

@[reducible] noncomputable def ec99905_1511_1_451 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_442

@[reducible] noncomputable def ec99905_1511_1_452 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_443

@[reducible] noncomputable def ec99905_1511_1_454 :
    Nat :=
  Nat.add ec99905_1511_1_387 ec99905_1511_1_273

@[reducible] noncomputable def ec99905_1511_1_455 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_447

@[reducible] noncomputable def ec99905_1511_1_456 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_449

@[reducible] noncomputable def ec99905_1511_1_457 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_448

@[reducible] noncomputable def ec99905_1511_1_458 :
    Nat :=
  Nat.add ec99905_1511_1_306 ec99905_1511_1_374

@[reducible] noncomputable def ec99905_1511_1_461 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_1511_1_458

@[reducible] noncomputable def ec99905_1511_1_474 :
    Nat :=
  Nat.add ec99905_1511_1_346 ec99905_1511_1_367

@[reducible] noncomputable def ec99905_1511_1_475 :
    Nat :=
  Nat.add ec99905_1511_1_329 ec99905_1511_1_388

@[reducible] noncomputable def ec99905_1511_1_476 :
    Nat :=
  Nat.add ec99905_1511_1_366 ec99905_1511_1_358

@[reducible] noncomputable def ec99905_1511_1_477 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_475

@[reducible] noncomputable def ec99905_1511_1_479 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_476

@[reducible] noncomputable def ec99905_1511_1_481 :
    Nat :=
  Nat.add ec99905_1511_1_384 ec99905_1511_1_362

@[reducible] noncomputable def ec99905_1511_1_483 :
    Nat :=
  Nat.add ec99905_1511_1_256 ec99905_1511_1_417

@[reducible] noncomputable def ec99905_1511_1_484 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec99905_1511_1_481

@[reducible] noncomputable def ec99905_1511_1_485 :
    Nat :=
  Nat.add ec99905_1511_1_289 ec99905_1511_1_409

@[reducible] noncomputable def ec99905_1511_1_486 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_483

@[reducible] noncomputable def ec99905_1511_1_494 :
    Nat :=
  Nat.add ec99905_1511_1_299 ec99905_1511_1_424

@[reducible] noncomputable def ec99905_1511_1_497 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_494

@[reducible] noncomputable def ec99905_1511_1_499 :
    Nat :=
  Nat.add ec99905_1511_1_351 ec99905_1511_1_411

@[reducible] noncomputable def ec99905_1511_1_500 :
    Nat :=
  Nat.add ec99905_1511_1_360 ec99905_1511_1_410

@[reducible] noncomputable def ec99905_1511_1_501 :
    Nat :=
  Nat.add ec99905_1511_1_377 ec99905_1511_1_408

@[reducible] noncomputable def ec99905_1511_1_503 :
    Nat :=
  ec99905_1511_1_10 ec99905_1511_1_501

@[reducible] noncomputable def ec99905_1511_1_505 :
    Nat :=
  Nat.add ec99905_1511_1_381 ec99905_1511_1_416

@[reducible] noncomputable def ec99905_1511_1_506 :
    Nat :=
  Nat.add ec99905_1511_1_373 ec99905_1511_1_420

@[reducible] noncomputable def ec99905_1511_1_507 :
    Nat :=
  Nat.add ec99905_1511_1_350 ec99905_1511_1_450

@[reducible] noncomputable def ec99905_1511_1_508 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_507

@[reducible] noncomputable def ec99905_1511_1_509 :
    Nat :=
  Nat.add ec99905_1511_1_454 ec99905_1511_1_382

@[reducible] noncomputable def ec99905_1511_1_511 :
    Nat :=
  ec99905_1511_1_3 ec99905_1511_1_509

@[reducible] noncomputable def ec99905_1511_1_512 :
    Nat :=
  Nat.add ec99905_1511_1_427 ec99905_1511_1_415

@[reducible] noncomputable def ec99905_1511_1_515 :
    Nat :=
  Nat.add ec99905_1511_1_479 ec99905_1511_1_403

@[reducible] noncomputable def ec99905_1511_1_517 :
    Nat :=
  Nat.add ec99905_1511_1_455 ec99905_1511_1_451

@[reducible] noncomputable def ec99905_1511_1_519 :
    Nat :=
  Nat.add ec99905_1511_1_445 ec99905_1511_1_474

@[reducible] noncomputable def ec99905_1511_1_533 :
    Nat :=
  Nat.add ec99905_1511_1_484 ec99905_1511_1_452

@[reducible] noncomputable def ec99905_1511_1_536 :
    Nat :=
  Nat.add ec99905_1511_1_457 ec99905_1511_1_503

@[reducible] noncomputable def ec99905_1511_1_538 :
    Nat :=
  Nat.add ec99905_1511_1_506 ec99905_1511_1_485

@[reducible] noncomputable def ec99905_1511_1_539 :
    Nat :=
  Nat.add ec99905_1511_1_461 ec99905_1511_1_511

@[reducible] noncomputable def ec99905_1511_1_540 :
    Nat :=
  Nat.add ec99905_1511_1_505 ec99905_1511_1_500

@[reducible] noncomputable def ec99905_1511_1_541 :
    Nat :=
  Nat.add ec99905_1511_1_441 ec99905_1511_1_515

@[reducible] noncomputable def ec99905_1511_1_542 :
    Nat :=
  Nat.add ec99905_1511_1_497 ec99905_1511_1_508

@[reducible] noncomputable def ec99905_1511_1_543 :
    Nat :=
  Nat.add ec99905_1511_1_421 ec99905_1511_1_517

@[reducible] noncomputable def ec99905_1511_1_548 :
    Nat :=
  Nat.add ec99905_1511_1_456 ec99905_1511_1_533

@[reducible] noncomputable def ec99905_1511_1_550 :
    Nat :=
  Nat.add ec99905_1511_1_486 ec99905_1511_1_519

@[reducible] noncomputable def ec99905_1511_1_552 :
    Nat :=
  Nat.add ec99905_1511_1_436 ec99905_1511_1_536

@[reducible] noncomputable def ec99905_1511_1_556 :
    Nat :=
  Nat.add ec99905_1511_1_477 ec99905_1511_1_539

@[reducible] noncomputable def ec99905_1511_1_562 :
    Nat :=
  Nat.add ec99905_1511_1_542 ec99905_1511_1_512

@[reducible] noncomputable def ec99905_1511_1_583 :
    Nat :=
  Nat.add ec99905_1511_1_541 ec99905_1511_1_543

@[reducible] noncomputable def ec99905_1511_1_584 :
    Nat :=
  Nat.add ec99905_1511_1_538 ec99905_1511_1_548

@[reducible] noncomputable def ec99905_1511_1_590 :
    Nat :=
  Nat.add ec99905_1511_1_552 ec99905_1511_1_550

@[reducible] noncomputable def ec99905_1511_1_606 :
    Nat :=
  Nat.add ec99905_1511_1_556 ec99905_1511_1_562

@[reducible] noncomputable def ec99905_1801_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_15

@[reducible] noncomputable def ec99905_1801_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_15

@[reducible] noncomputable def ec99905_1801_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_18

@[reducible] noncomputable def ec99905_1801_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_18

@[reducible] noncomputable def ec99905_1801_1_29 :
    Nat :=
  ec99905_1801_1_26 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_32 :
    Nat :=
  ec99905_1801_1_24 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_33 :
    Nat :=
  ec99905_1801_1_23 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_36 :
    Nat :=
  ec99905_1801_1_27 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_35

@[reducible] noncomputable def ec99905_1801_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_35

@[reducible] noncomputable def ec99905_1801_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_47 :
    Nat :=
  ec99905_1801_1_26 ec99905_1801_1_0

@[reducible] noncomputable def ec99905_1801_1_48 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_1801_1_33

@[reducible] noncomputable def ec99905_1801_1_49 :
    Nat :=
  ec99905_1801_1_24 ec99905_1801_1_11

@[reducible] noncomputable def ec99905_1801_1_50 :
    Nat :=
  ec99905_1801_1_23 ec99905_1801_1_11

@[reducible] noncomputable def ec99905_1801_1_51 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1801_1_29

@[reducible] noncomputable def ec99905_1801_1_52 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1801_1_36

@[reducible] noncomputable def ec99905_1801_1_55 :
    Nat :=
  ec99905_1801_1_45 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_58 :
    Nat :=
  ec99905_1801_1_40 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_53

@[reducible] noncomputable def ec99905_1801_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_53

@[reducible] noncomputable def ec99905_1801_1_68 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1801_1_49

@[reducible] noncomputable def ec99905_1801_1_71 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1801_1_58

@[reducible] noncomputable def ec99905_1801_1_72 :
    Nat :=
  ec99905_1801_1_61 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_73 :
    Nat :=
  ec99905_1801_1_62 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_74 :
    Nat :=
  ec99905_1801_1_45 ec99905_1801_1_6

@[reducible] noncomputable def ec99905_1801_1_76 :
    Nat :=
  ec99905_1801_1_5 ec99905_1801_1_51

@[reducible] noncomputable def ec99905_1801_1_78 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_1801_1_73

@[reducible] noncomputable def ec99905_1801_1_79 :
    Nat :=
  Nat.mul (nat_lit 300) ec99905_1801_1_72

@[reducible] noncomputable def ec99905_1801_1_80 :
    Nat :=
  ec99905_1801_1_61 ec99905_1801_1_3

@[reducible] noncomputable def ec99905_1801_1_81 :
    Nat :=
  ec99905_1801_1_45 ec99905_1801_1_21

@[reducible] noncomputable def ec99905_1801_1_82 :
    Nat :=
  ec99905_1801_1_62 ec99905_1801_1_3

@[reducible] noncomputable def ec99905_1801_1_84 :
    Nat :=
  ec99905_1801_1_40 ec99905_1801_1_21

@[reducible] noncomputable def ec99905_1801_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1801_1_73

@[reducible] noncomputable def ec99905_1801_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_77

@[reducible] noncomputable def ec99905_1801_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77

@[reducible] noncomputable def ec99905_1801_1_88 :
    Nat :=
  ec99905_1801_1_61 ec99905_1801_1_14

@[reducible] noncomputable def ec99905_1801_1_89 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_1801_1_84

@[reducible] noncomputable def ec99905_1801_1_90 :
    Nat :=
  ec99905_1801_1_86 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_91 :
    Nat :=
  ec99905_1801_1_62 ec99905_1801_1_14

@[reducible] noncomputable def ec99905_1801_1_93 :
    Nat :=
  ec99905_1801_1_87 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_94 :
    Nat :=
  Nat.add ec99905_1801_1_80 (nat_lit 0)

@[reducible] noncomputable def ec99905_1801_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_92

@[reducible] noncomputable def ec99905_1801_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2551)) ec99905_1801_1_85

@[reducible] noncomputable def ec99905_1801_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92

@[reducible] noncomputable def ec99905_1801_1_99 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1801_1_93

@[reducible] noncomputable def ec99905_1801_1_100 :
    Nat :=
  ec99905_1801_1_86 ec99905_1801_1_1

@[reducible] noncomputable def ec99905_1801_1_101 :
    Nat :=
  ec99905_1801_1_62 ec99905_1801_1_30

@[reducible] noncomputable def ec99905_1801_1_102 :
    Nat :=
  ec99905_1801_1_87 ec99905_1801_1_1

@[reducible] noncomputable def ec99905_1801_1_103 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1801_1_93

@[reducible] noncomputable def ec99905_1801_1_104 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_1801_1_91

@[reducible] noncomputable def ec99905_1801_1_105 :
    Nat :=
  ec99905_1801_1_95 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_106 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_1801_1_88

@[reducible] noncomputable def ec99905_1801_1_107 :
    Nat :=
  ec99905_1801_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_108 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_1801_1_90

@[reducible] noncomputable def ec99905_1801_1_110 :
    Nat :=
  ec99905_1801_1_10 ec99905_1801_1_94

@[reducible] noncomputable def ec99905_1801_1_111 :
    Nat :=
  ec99905_1801_1_87 ec99905_1801_1_13

@[reducible] noncomputable def ec99905_1801_1_112 :
    Nat :=
  Nat.add ec99905_1801_1_52 ec99905_1801_1_47

@[reducible] noncomputable def ec99905_1801_1_113 :
    Nat :=
  ec99905_1801_1_97 ec99905_1801_1_12

@[reducible] noncomputable def ec99905_1801_1_115 :
    Nat :=
  ec99905_1801_1_95 ec99905_1801_1_12

@[reducible] noncomputable def ec99905_1801_1_116 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1801_1_107

@[reducible] noncomputable def ec99905_1801_1_117 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1801_1_105

@[reducible] noncomputable def ec99905_1801_1_118 :
    Nat :=
  ec99905_1801_1_86 ec99905_1801_1_13

@[reducible] noncomputable def ec99905_1801_1_119 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_1801_1_107

@[reducible] noncomputable def ec99905_1801_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551415)) ec99905_1801_1_99

@[reducible] noncomputable def ec99905_1801_1_125 :
    Nat :=
  ec99905_1801_1_87 ec99905_1801_1_28

@[reducible] noncomputable def ec99905_1801_1_126 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_1801_1_113

@[reducible] noncomputable def ec99905_1801_1_127 :
    Nat :=
  ec99905_1801_1_95 ec99905_1801_1_16

@[reducible] noncomputable def ec99905_1801_1_129 :
    Nat :=
  ec99905_1801_1_86 ec99905_1801_1_28

@[reducible] noncomputable def ec99905_1801_1_130 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1801_1_115

@[reducible] noncomputable def ec99905_1801_1_131 :
    Nat :=
  ec99905_1801_1_97 ec99905_1801_1_16

@[reducible] noncomputable def ec99905_1801_1_132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9929)) ec99905_1801_1_116

@[reducible] noncomputable def ec99905_1801_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1801_1_128

@[reducible] noncomputable def ec99905_1801_1_135 :
    Nat :=
  ec99905_1801_1_87 ec99905_1801_1_57

@[reducible] noncomputable def ec99905_1801_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_1801_1_128

@[reducible] noncomputable def ec99905_1801_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_1801_1_128

@[reducible] noncomputable def ec99905_1801_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_1801_1_128

@[reducible] noncomputable def ec99905_1801_1_140 :
    Nat :=
  ec99905_1801_1_95 ec99905_1801_1_34

@[reducible] noncomputable def ec99905_1801_1_141 :
    Nat :=
  ec99905_1801_1_86 ec99905_1801_1_57

@[reducible] noncomputable def ec99905_1801_1_142 :
    Nat :=
  ec99905_1801_1_97 ec99905_1801_1_34

@[reducible] noncomputable def ec99905_1801_1_145 :
    Nat :=
  Nat.add ec99905_1801_1_71 ec99905_1801_1_81

@[reducible] noncomputable def ec99905_1801_1_147 :
    Nat :=
  ec99905_1801_1_95 ec99905_1801_1_56

@[reducible] noncomputable def ec99905_1801_1_148 :
    Nat :=
  ec99905_1801_1_87 ec99905_1801_1_69

@[reducible] noncomputable def ec99905_1801_1_149 :
    Nat :=
  ec99905_1801_1_86 ec99905_1801_1_69

@[reducible] noncomputable def ec99905_1801_1_150 :
    Nat :=
  ec99905_1801_1_97 ec99905_1801_1_56

@[reducible] noncomputable def ec99905_1801_1_151 :
    Nat :=
  Nat.add ec99905_1801_1_89 ec99905_1801_1_74

@[reducible] noncomputable def ec99905_1801_1_152 :
    Nat :=
  ec99905_1801_1_95 ec99905_1801_1_63

@[reducible] noncomputable def ec99905_1801_1_153 :
    Nat :=
  ec99905_1801_1_97 ec99905_1801_1_63

@[reducible] noncomputable def ec99905_1801_1_154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99905_1801_1_145

@[reducible] noncomputable def ec99905_1801_1_155 :
    Nat :=
  ec99905_1801_1_95 ec99905_1801_1_83

@[reducible] noncomputable def ec99905_1801_1_156 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_1801_1_152

@[reducible] noncomputable def ec99905_1801_1_157 :
    Nat :=
  ec99905_1801_1_97 ec99905_1801_1_83

@[reducible] noncomputable def ec99905_1801_1_158 :
    Nat :=
  Nat.add ec99905_1801_1_106 ec99905_1801_1_78

@[reducible] noncomputable def ec99905_1801_1_159 :
    Nat :=
  Nat.add ec99905_1801_1_79 ec99905_1801_1_101

@[reducible] noncomputable def ec99905_1801_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_1801_1_43 ec99905_1801_1_139

@[reducible] noncomputable def ec99905_1801_1_162 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_1801_1_158

@[reducible] noncomputable def ec99905_1801_1_164 :
    Nat :=
  ec99905_1801_1_10 ec99905_1801_1_159

@[reducible] noncomputable def ec99905_1801_1_168 :
    Nat :=
  Nat.add ec99905_1801_1_108 ec99905_1801_1_111

@[reducible] noncomputable def ec99905_1801_1_169 :
    Nat :=
  Nat.add ec99905_1801_1_135 ec99905_1801_1_102

@[reducible] noncomputable def ec99905_1801_1_171 :
    Nat :=
  Nat.add ec99905_1801_1_118 ec99905_1801_1_125

@[reducible] noncomputable def ec99905_1801_1_172 :
    Nat :=
  Nat.add ec99905_1801_1_141 ec99905_1801_1_103

@[reducible] noncomputable def ec99905_1801_1_173 :
    Nat :=
  Nat.add ec99905_1801_1_130 ec99905_1801_1_119

@[reducible] noncomputable def ec99905_1801_1_178 :
    Nat :=
  Nat.add ec99905_1801_1_148 ec99905_1801_1_102

@[reducible] noncomputable def ec99905_1801_1_179 :
    Nat :=
  Nat.add ec99905_1801_1_117 ec99905_1801_1_142

@[reducible] noncomputable def ec99905_1801_1_180 :
    Nat :=
  ec99905_1801_1_9 ec99905_1801_1_172

@[reducible] noncomputable def ec99905_1801_1_183 :
    Nat :=
  ec99905_1801_1_9 ec99905_1801_1_171

@[reducible] noncomputable def ec99905_1801_1_188 :
    Nat :=
  Nat.add ec99905_1801_1_140 ec99905_1801_1_131

@[reducible] noncomputable def ec99905_1801_1_189 :
    Nat :=
  ec99905_1801_1_5 ec99905_1801_1_179

@[reducible] noncomputable def ec99905_1801_1_190 :
    Nat :=
  ec99905_1801_1_5 ec99905_1801_1_188

@[reducible] noncomputable def ec99905_1801_1_191 :
    Nat :=
  Nat.add ec99905_1801_1_127 ec99905_1801_1_153

@[reducible] noncomputable def ec99905_1801_1_193 :
    Nat :=
  Nat.add ec99905_1801_1_164 ec99905_1801_1_96

@[reducible] noncomputable def ec99905_1801_1_194 :
    Nat :=
  Nat.add ec99905_1801_1_157 ec99905_1801_1_126

@[reducible] noncomputable def ec99905_1801_1_196 :
    Nat :=
  ec99905_1801_1_5 ec99905_1801_1_191

@[reducible] noncomputable def ec99905_1801_1_198 :
    Nat :=
  Nat.add ec99905_1801_1_110 ec99905_1801_1_162

@[reducible] noncomputable def ec99905_1801_1_200 :
    Nat :=
  Nat.add ec99905_1801_1_156 ec99905_1801_1_150

@[reducible] noncomputable def ec99905_1801_1_202 :
    Nat :=
  Nat.add ec99905_1801_1_155 ec99905_1801_1_153

@[reducible] noncomputable def ec99905_1801_1_203 :
    Nat :=
  ec99905_1801_1_8 ec99905_1801_1_200

@[reducible] noncomputable def ec99905_1801_1_204 :
    Nat :=
  ec99905_1801_1_8 ec99905_1801_1_202

@[reducible] noncomputable def ec99905_1801_1_211 :
    Nat :=
  Nat.add ec99905_1801_1_129 ec99905_1801_1_178

@[reducible] noncomputable def ec99905_1801_1_214 :
    Nat :=
  Nat.add ec99905_1801_1_149 ec99905_1801_1_169

@[reducible] noncomputable def ec99905_1801_1_215 :
    Nat :=
  ec99905_1801_1_9 ec99905_1801_1_211

@[reducible] noncomputable def ec99905_1801_1_217 :
    Nat :=
  ec99905_1801_1_9 ec99905_1801_1_214

@[reducible] noncomputable def ec99905_1801_1_218 :
    Nat :=
  Nat.add ec99905_1801_1_196 ec99905_1801_1_132

@[reducible] noncomputable def ec99905_1801_1_219 :
    Nat :=
  Nat.add ec99905_1801_1_147 ec99905_1801_1_194

@[reducible] noncomputable def ec99905_1801_1_220 :
    Nat :=
  ec99905_1801_1_8 ec99905_1801_1_219

@[reducible] noncomputable def ec99905_1801_1_222 :
    Nat :=
  Nat.add ec99905_1801_1_120 ec99905_1801_1_215

@[reducible] noncomputable def ec99905_1801_1_223 :
    Nat :=
  Nat.add ec99905_1801_1_173 ec99905_1801_1_190

@[reducible] noncomputable def ec99905_1801_1_236 :
    Nat :=
  Nat.add ec99905_1801_1_203 ec99905_1801_1_189

@[reducible] noncomputable def ec99905_1801_1_237 :
    Nat :=
  Nat.add ec99905_1801_1_217 ec99905_1801_1_168

@[reducible] noncomputable def ec99905_1801_1_242 :
    Nat :=
  Nat.add ec99905_1801_1_183 ec99905_1801_1_222

@[reducible] noncomputable def ec99905_1801_1_243 :
    Nat :=
  Nat.add ec99905_1801_1_204 ec99905_1801_1_220

@[reducible] noncomputable def ec99905_1801_1_246 :
    Nat :=
  Nat.add ec99905_1801_1_180 ec99905_1801_1_237

@[reducible] noncomputable def ec99905_1801_1_247 :
    Nat :=
  Nat.add ec99905_1801_1_218 ec99905_1801_1_223

@[reducible] noncomputable def ec99905_1801_1_274 :
    Nat :=
  Nat.add ec99905_1801_1_236 ec99905_1801_1_243

@[reducible] noncomputable def ec99905_1892_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1892_1_14

@[reducible] noncomputable def ec99905_1892_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_14

@[reducible] noncomputable def ec99905_1892_1_23 :
    Nat :=
  ec99905_1892_1_21 (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_25 :
    Nat :=
  ec99905_1892_1_17 ec99905_1892_1_2

@[reducible] noncomputable def ec99905_1892_1_26 :
    Nat :=
  ec99905_1892_1_21 ec99905_1892_1_2

@[reducible] noncomputable def ec99905_1892_1_31 :
    Nat :=
  ec99905_1892_1_17 ec99905_1892_1_8

@[reducible] noncomputable def ec99905_1892_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_34

@[reducible] noncomputable def ec99905_1892_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1892_1_34

@[reducible] noncomputable def ec99905_1892_1_38 :
    Nat :=
  ec99905_1892_1_36 (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_40 :
    Nat :=
  ec99905_1892_1_35 (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_44 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1892_1_40

@[reducible] noncomputable def ec99905_1892_1_45 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_1

@[reducible] noncomputable def ec99905_1892_1_46 :
    Nat :=
  Nat.add ec99905_1892_1_25 ec99905_1892_1_23

@[reducible] noncomputable def ec99905_1892_1_47 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_1

@[reducible] noncomputable def ec99905_1892_1_49 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_9

@[reducible] noncomputable def ec99905_1892_1_50 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_1892_1_47

@[reducible] noncomputable def ec99905_1892_1_52 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_9

@[reducible] noncomputable def ec99905_1892_1_54 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_1892_1_45

@[reducible] noncomputable def ec99905_1892_1_60 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_15

@[reducible] noncomputable def ec99905_1892_1_61 :
    Nat :=
  Nat.add ec99905_1892_1_31 ec99905_1892_1_26

@[reducible] noncomputable def ec99905_1892_1_62 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_15

@[reducible] noncomputable def ec99905_1892_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 69999)) ec99905_1892_1_54

@[reducible] noncomputable def ec99905_1892_1_65 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_1892_1_60

@[reducible] noncomputable def ec99905_1892_1_66 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_1892_1_62

@[reducible] noncomputable def ec99905_1892_1_67 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_22

@[reducible] noncomputable def ec99905_1892_1_68 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_22

@[reducible] noncomputable def ec99905_1892_1_69 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_27

@[reducible] noncomputable def ec99905_1892_1_70 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_27

@[reducible] noncomputable def ec99905_1892_1_72 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_29

@[reducible] noncomputable def ec99905_1892_1_73 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_29

@[reducible] noncomputable def ec99905_1892_1_74 :
    Nat :=
  ec99905_1892_1_35 ec99905_1892_1_32

@[reducible] noncomputable def ec99905_1892_1_75 :
    Nat :=
  ec99905_1892_1_36 ec99905_1892_1_32

@[reducible] noncomputable def ec99905_1892_1_80 :
    Nat :=
  Nat.add ec99905_1892_1_38 ec99905_1892_1_66

@[reducible] noncomputable def ec99905_1892_1_81 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec99905_1892_1_80

@[reducible] noncomputable def ec99905_1892_1_82 :
    Nat :=
  Nat.add ec99905_1892_1_65 ec99905_1892_1_49

@[reducible] noncomputable def ec99905_1892_1_83 :
    Nat :=
  Nat.add ec99905_1892_1_52 ec99905_1892_1_67

@[reducible] noncomputable def ec99905_1892_1_84 :
    Nat :=
  Nat.add ec99905_1892_1_50 ec99905_1892_1_73

@[reducible] noncomputable def ec99905_1892_1_85 :
    Nat :=
  Nat.add ec99905_1892_1_75 ec99905_1892_1_44

@[reducible] noncomputable def ec99905_1892_1_86 :
    Nat :=
  Nat.add ec99905_1892_1_70 ec99905_1892_1_62

@[reducible] noncomputable def ec99905_1892_1_87 :
    Nat :=
  ec99905_1892_1_4 ec99905_1892_1_84

@[reducible] noncomputable def ec99905_1892_1_88 :
    Nat :=
  ec99905_1892_1_4 ec99905_1892_1_86

@[reducible] noncomputable def ec99905_1892_1_90 :
    Nat :=
  Nat.add ec99905_1892_1_68 ec99905_1892_1_74

@[reducible] noncomputable def ec99905_1892_1_91 :
    Nat :=
  Nat.add ec99905_1892_1_72 ec99905_1892_1_69

@[reducible] noncomputable def ec99905_1892_1_92 :
    Nat :=
  ec99905_1892_1_4 ec99905_1892_1_91

@[reducible] noncomputable def ec99905_1892_1_101 :
    Nat :=
  Nat.add ec99905_1892_1_90 ec99905_1892_1_63

@[reducible] noncomputable def ec99905_1892_1_103 :
    Nat :=
  Nat.add ec99905_1892_1_88 ec99905_1892_1_83

@[reducible] noncomputable def ec99905_1892_1_104 :
    Nat :=
  Nat.add ec99905_1892_1_87 ec99905_1892_1_82

@[reducible] noncomputable def ec99905_1892_1_106 :
    Nat :=
  Nat.add ec99905_1892_1_92 ec99905_1892_1_85

@[reducible] noncomputable def ec99905_1892_1_108 :
    Nat :=
  Nat.add ec99905_1892_1_81 ec99905_1892_1_103

@[reducible] noncomputable def ec99905_1892_1_110 :
    Nat :=
  Nat.add ec99905_1892_1_101 ec99905_1892_1_106

@[reducible] noncomputable def ec99905_1892_1_126 :
    Nat :=
  Nat.add ec99905_1892_1_104 ec99905_1892_1_108

@[reducible] noncomputable def ec99905_2041_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_67

@[reducible] noncomputable def ec99905_2041_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_73

@[reducible] noncomputable def ec99905_2041_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec99905_2041_1_46

@[reducible] noncomputable def ec99905_2041_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_67

@[reducible] noncomputable def ec99905_2041_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2041_1_45

@[reducible] noncomputable def ec99905_2041_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_73

@[reducible] noncomputable def ec99905_2041_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_53

@[reducible] noncomputable def ec99905_2041_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec99905_2041_1_42

@[reducible] noncomputable def ec99905_2041_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2041_1_46

@[reducible] noncomputable def ec99905_2041_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_48

@[reducible] noncomputable def ec99905_2041_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2041_1_45

@[reducible] noncomputable def ec99905_2041_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_48

@[reducible] noncomputable def ec99905_2041_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_53

@[reducible] noncomputable def ec99905_2041_1_100 :
    Nat :=
  ec99905_2041_1_89 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_103 :
    Nat :=
  ec99905_2041_1_80 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_104 :
    Nat :=
  ec99905_2041_1_83 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_110 :
    Nat :=
  ec99905_2041_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_111 :
    Nat :=
  ec99905_2041_1_94 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_114 :
    Nat :=
  ec99905_2041_1_81 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_121 :
    Nat :=
  ec99905_2041_1_87 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4611686018427397865472) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 184467440737095516160) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_128

@[reducible] noncomputable def ec99905_2041_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124

@[reducible] noncomputable def ec99905_2041_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_129

@[reducible] noncomputable def ec99905_2041_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106

@[reducible] noncomputable def ec99905_2041_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4722366482869650313939879) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_129

@[reducible] noncomputable def ec99905_2041_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130

@[reducible] noncomputable def ec99905_2041_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9223372036854785769472) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9961472) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_105

@[reducible] noncomputable def ec99905_2041_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130

@[reducible] noncomputable def ec99905_2041_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_125

@[reducible] noncomputable def ec99905_2041_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 552) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_115

@[reducible] noncomputable def ec99905_2041_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_115

@[reducible] noncomputable def ec99905_2041_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_128

@[reducible] noncomputable def ec99905_2041_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4722366482869650313930919) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_113

@[reducible] noncomputable def ec99905_2041_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106

@[reducible] noncomputable def ec99905_2041_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124

@[reducible] noncomputable def ec99905_2041_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_113

@[reducible] noncomputable def ec99905_2041_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_125

@[reducible] noncomputable def ec99905_2041_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_105

@[reducible] noncomputable def ec99905_2041_1_178 :
    Nat :=
  ec99905_2041_1_144 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_180 :
    Nat :=
  ec99905_2041_1_97 ec99905_2041_1_12

@[reducible] noncomputable def ec99905_2041_1_181 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2041_1_139

@[reducible] noncomputable def ec99905_2041_1_185 :
    Nat :=
  ec99905_2041_1_151 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_189 :
    Nat :=
  ec99905_2041_1_168 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_190 :
    Nat :=
  ec99905_2041_1_174 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_193 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_110

@[reducible] noncomputable def ec99905_2041_1_195 :
    Nat :=
  ec99905_2041_1_89 ec99905_2041_1_35

@[reducible] noncomputable def ec99905_2041_1_196 :
    Nat :=
  Nat.mul (nat_lit 4722366482869650313930919) ec99905_2041_1_111

@[reducible] noncomputable def ec99905_2041_1_199 :
    Nat :=
  ec99905_2041_1_153 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_201 :
    Nat :=
  ec99905_2041_1_81 ec99905_2041_1_38

@[reducible] noncomputable def ec99905_2041_1_202 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_100

@[reducible] noncomputable def ec99905_2041_1_205 :
    Nat :=
  ec99905_2041_1_80 ec99905_2041_1_6

@[reducible] noncomputable def ec99905_2041_1_206 :
    Nat :=
  ec99905_2041_1_162 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_207 :
    Nat :=
  ec99905_2041_1_177 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_208 :
    Nat :=
  ec99905_2041_1_87 ec99905_2041_1_38

@[reducible] noncomputable def ec99905_2041_1_212 :
    Nat :=
  ec99905_2041_1_143 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_214 :
    Nat :=
  ec99905_2041_1_136 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_215 :
    Nat :=
  ec99905_2041_1_137 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_218 :
    Nat :=
  ec99905_2041_1_140 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_222 :
    Nat :=
  Nat.mul (nat_lit 6552551424) ec99905_2041_1_104

@[reducible] noncomputable def ec99905_2041_1_224 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_103

@[reducible] noncomputable def ec99905_2041_1_229 :
    Nat :=
  ec99905_2041_1_99 ec99905_2041_1_35

@[reducible] noncomputable def ec99905_2041_1_234 :
    Nat :=
  ec99905_2041_1_141 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_235 :
    Nat :=
  ec99905_2041_1_176 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_237 :
    Nat :=
  ec99905_2041_1_175 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_238 :
    Nat :=
  ec99905_2041_1_172 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_239 :
    Nat :=
  ec99905_2041_1_164 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_240 :
    Nat :=
  ec99905_2041_1_147 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_243 :
    Nat :=
  ec99905_2041_1_173 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_244 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_2041_1_114

@[reducible] noncomputable def ec99905_2041_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223

@[reducible] noncomputable def ec99905_2041_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_225

@[reducible] noncomputable def ec99905_2041_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_232

@[reducible] noncomputable def ec99905_2041_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_183

@[reducible] noncomputable def ec99905_2041_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_220

@[reducible] noncomputable def ec99905_2041_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_227

@[reducible] noncomputable def ec99905_2041_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_220

@[reducible] noncomputable def ec99905_2041_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_217

@[reducible] noncomputable def ec99905_2041_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_227

@[reducible] noncomputable def ec99905_2041_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_223

@[reducible] noncomputable def ec99905_2041_1_259 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_232

@[reducible] noncomputable def ec99905_2041_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_194

@[reducible] noncomputable def ec99905_2041_1_264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_225

@[reducible] noncomputable def ec99905_2041_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_194

@[reducible] noncomputable def ec99905_2041_1_266 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_183

@[reducible] noncomputable def ec99905_2041_1_267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_213

@[reducible] noncomputable def ec99905_2041_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_213

@[reducible] noncomputable def ec99905_2041_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_217

@[reducible] noncomputable def ec99905_2041_1_272 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2041_1_218

@[reducible] noncomputable def ec99905_2041_1_274 :
    Nat :=
  ec99905_2041_1_249 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_195

@[reducible] noncomputable def ec99905_2041_1_276 :
    Nat :=
  ec99905_2041_1_162 ec99905_2041_1_33

@[reducible] noncomputable def ec99905_2041_1_277 :
    Nat :=
  ec99905_2041_1_254 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_279 :
    Nat :=
  ec99905_2041_1_259 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_280 :
    Nat :=
  ec99905_2041_1_265 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_282 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_2041_1_237

@[reducible] noncomputable def ec99905_2041_1_283 :
    Nat :=
  ec99905_2041_1_151 ec99905_2041_1_32

@[reducible] noncomputable def ec99905_2041_1_285 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_185

@[reducible] noncomputable def ec99905_2041_1_287 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2041_1_95 ec99905_2041_1_46

@[reducible] noncomputable def ec99905_2041_1_288 :
    Nat :=
  Nat.mul (nat_lit 552) ec99905_2041_1_199

@[reducible] noncomputable def ec99905_2041_1_289 :
    Nat :=
  ec99905_2041_1_247 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_291 :
    Nat :=
  ec99905_2041_1_137 ec99905_2041_1_16

@[reducible] noncomputable def ec99905_2041_1_295 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_2041_1_238

@[reducible] noncomputable def ec99905_2041_1_296 :
    Nat :=
  ec99905_2041_1_251 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_298 :
    Nat :=
  ec99905_2041_1_267 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_299 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_2041_1_235

@[reducible] noncomputable def ec99905_2041_1_301 :
    Nat :=
  ec99905_2041_1_257 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_303 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2041_1_239

@[reducible] noncomputable def ec99905_2041_1_305 :
    Nat :=
  ec99905_2041_1_173 ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_307 :
    Nat :=
  ec99905_2041_1_175 ec99905_2041_1_11

@[reducible] noncomputable def ec99905_2041_1_309 :
    Nat :=
  ec99905_2041_1_255 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_310 :
    Nat :=
  ec99905_2041_1_153 ec99905_2041_1_8

@[reducible] noncomputable def ec99905_2041_1_315 :
    Nat :=
  ec99905_2041_1_252 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_316 :
    Nat :=
  ec99905_2041_1_266 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_318 :
    Nat :=
  ec99905_2041_1_270 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_319 :
    Nat :=
  Nat.mul (nat_lit 4611686018427397865472) ec99905_2041_1_215

@[reducible] noncomputable def ec99905_2041_1_322 :
    Nat :=
  ec99905_2041_1_136 ec99905_2041_1_15

@[reducible] noncomputable def ec99905_2041_1_323 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2041_1_240

@[reducible] noncomputable def ec99905_2041_1_324 :
    Nat :=
  ec99905_2041_1_144 ec99905_2041_1_32

@[reducible] noncomputable def ec99905_2041_1_326 :
    Nat :=
  Nat.mul (nat_lit 12800) ec99905_2041_1_180

@[reducible] noncomputable def ec99905_2041_1_327 :
    Nat :=
  Nat.mul (nat_lit 184467440737095516160) ec99905_2041_1_178

@[reducible] noncomputable def ec99905_2041_1_328 :
    Nat :=
  ec99905_2041_1_174 ec99905_2041_1_16

@[reducible] noncomputable def ec99905_2041_1_329 :
    Nat :=
  ec99905_2041_1_176 ec99905_2041_1_8

@[reducible] noncomputable def ec99905_2041_1_331 :
    Nat :=
  ec99905_2041_1_253 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_332 :
    Nat :=
  Nat.mul (nat_lit 9223372036854785769472) ec99905_2041_1_189

@[reducible] noncomputable def ec99905_2041_1_333 :
    Nat :=
  Nat.mul (nat_lit 4611686018427397865472) ec99905_2041_1_190

@[reducible] noncomputable def ec99905_2041_1_334 :
    Nat :=
  ec99905_2041_1_143 ec99905_2041_1_24

@[reducible] noncomputable def ec99905_2041_1_335 :
    Nat :=
  ec99905_2041_1_256 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_337 :
    Nat :=
  ec99905_2041_1_168 ec99905_2041_1_15

@[reducible] noncomputable def ec99905_2041_1_338 :
    Nat :=
  ec99905_2041_1_260 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_341 :
    Nat :=
  ec99905_2041_1_141 ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_342 :
    Nat :=
  ec99905_2041_1_140 ec99905_2041_1_24

@[reducible] noncomputable def ec99905_2041_1_343 :
    Nat :=
  ec99905_2041_1_164 ec99905_2041_1_33

@[reducible] noncomputable def ec99905_2041_1_344 :
    Nat :=
  ec99905_2041_1_269 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_345 :
    Nat :=
  ec99905_2041_1_250 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_346 :
    Nat :=
  ec99905_2041_1_264 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_347 :
    Nat :=
  ec99905_2041_1_177 ec99905_2041_1_26

@[reducible] noncomputable def ec99905_2041_1_348 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2041_1_208

@[reducible] noncomputable def ec99905_2041_1_349 :
    Nat → Nat :=
  Nat.add ec99905_2041_1_341

@[reducible] noncomputable def ec99905_2041_1_353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4722366482869650313930918)) ec99905_2041_1_193

@[reducible] noncomputable def ec99905_2041_1_356 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2257584127)) ec99905_2041_1_224

@[reducible] noncomputable def ec99905_2041_1_357 :
    Nat → Nat :=
  Nat.add ec99905_2041_1_333

@[reducible] noncomputable def ec99905_2041_1_359 :
    Nat :=
  ec99905_2041_1_144 ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_360 :
    Nat :=
  Nat.mul (nat_lit 184467440737095516160) ec99905_2041_1_318

@[reducible] noncomputable def ec99905_2041_1_361 :
    Nat :=
  Nat.mul (nat_lit 4611686018427397865472) ec99905_2041_1_316

@[reducible] noncomputable def ec99905_2041_1_364 :
    Nat :=
  ec99905_2041_1_164 ec99905_2041_1_74

@[reducible] noncomputable def ec99905_2041_1_365 :
    Nat :=
  Nat.mul (nat_lit 9961472) ec99905_2041_1_318

@[reducible] noncomputable def ec99905_2041_1_366 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_334

@[reducible] noncomputable def ec99905_2041_1_367 :
    Nat :=
  ec99905_2041_1_143 ec99905_2041_1_51

@[reducible] noncomputable def ec99905_2041_1_368 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_283

@[reducible] noncomputable def ec99905_2041_1_369 :
    Nat :=
  ec99905_2041_1_267 ec99905_2041_1_21

@[reducible] noncomputable def ec99905_2041_1_370 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2041_1_344

@[reducible] noncomputable def ec99905_2041_1_371 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_329

@[reducible] noncomputable def ec99905_2041_1_372 :
    Nat :=
  ec99905_2041_1_254 ec99905_2041_1_37

@[reducible] noncomputable def ec99905_2041_1_373 :
    Nat :=
  Nat.mul (nat_lit 9223372036854785769472) ec99905_2041_1_346

@[reducible] noncomputable def ec99905_2041_1_374 :
    Nat :=
  Nat.mul (nat_lit 184467440737095516160) ec99905_2041_1_316

@[reducible] noncomputable def ec99905_2041_1_375 :
    Nat :=
  ec99905_2041_1_151 ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_376 :
    Nat :=
  ec99905_2041_1_140 ec99905_2041_1_51

@[reducible] noncomputable def ec99905_2041_1_377 :
    Nat :=
  ec99905_2041_1_141 ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_378 :
    Nat :=
  ec99905_2041_1_147 ec99905_2041_1_47

@[reducible] noncomputable def ec99905_2041_1_379 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2041_1_345

@[reducible] noncomputable def ec99905_2041_1_380 :
    Nat :=
  ec99905_2041_1_259 ec99905_2041_1_30

@[reducible] noncomputable def ec99905_2041_1_381 :
    Nat :=
  ec99905_2041_1_266 ec99905_2041_1_27

@[reducible] noncomputable def ec99905_2041_1_382 :
    Nat :=
  ec99905_2041_1_270 ec99905_2041_1_28

@[reducible] noncomputable def ec99905_2041_1_383 :
    Nat :=
  ec99905_2041_1_172 ec99905_2041_1_55

@[reducible] noncomputable def ec99905_2041_1_384 :
    Nat :=
  Nat.mul (nat_lit 69) ec99905_2041_1_335

@[reducible] noncomputable def ec99905_2041_1_385 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_2041_1_310

@[reducible] noncomputable def ec99905_2041_1_386 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_2041_1_301

@[reducible] noncomputable def ec99905_2041_1_387 :
    Nat :=
  ec99905_2041_1_253 ec99905_2041_1_19

@[reducible] noncomputable def ec99905_2041_1_388 :
    Nat :=
  Nat.mul (nat_lit 5957) ec99905_2041_1_274

@[reducible] noncomputable def ec99905_2041_1_390 :
    Nat :=
  ec99905_2041_1_168 ec99905_2041_1_58

@[reducible] noncomputable def ec99905_2041_1_391 :
    Nat :=
  ec99905_2041_1_173 ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_392 :
    Nat :=
  ec99905_2041_1_174 ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_393 :
    Nat :=
  ec99905_2041_1_257 ec99905_2041_1_39

@[reducible] noncomputable def ec99905_2041_1_394 :
    Nat :=
  ec99905_2041_1_177 ec99905_2041_1_47

@[reducible] noncomputable def ec99905_2041_1_395 :
    Nat :=
  ec99905_2041_1_256 ec99905_2041_1_19

@[reducible] noncomputable def ec99905_2041_1_396 :
    Nat :=
  Nat.mul (nat_lit 833) ec99905_2041_1_345

@[reducible] noncomputable def ec99905_2041_1_397 :
    Nat :=
  ec99905_2041_1_250 ec99905_2041_1_30

@[reducible] noncomputable def ec99905_2041_1_398 :
    Nat :=
  ec99905_2041_1_136 ec99905_2041_1_58

@[reducible] noncomputable def ec99905_2041_1_400 :
    Nat :=
  ec99905_2041_1_153 ec99905_2041_1_61

@[reducible] noncomputable def ec99905_2041_1_401 :
    Nat :=
  Nat.mul (nat_lit 552) ec99905_2041_1_315

@[reducible] noncomputable def ec99905_2041_1_402 :
    Nat :=
  ec99905_2041_1_175 ec99905_2041_1_55

@[reducible] noncomputable def ec99905_2041_1_403 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_291

@[reducible] noncomputable def ec99905_2041_1_404 :
    Nat :=
  ec99905_2041_1_137 ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_405 :
    Nat :=
  ec99905_2041_1_249 ec99905_2041_1_10

@[reducible] noncomputable def ec99905_2041_1_406 :
    Nat :=
  ec99905_2041_1_251 ec99905_2041_1_27

@[reducible] noncomputable def ec99905_2041_1_407 :
    Nat :=
  ec99905_2041_1_264 ec99905_2041_1_10

@[reducible] noncomputable def ec99905_2041_1_408 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_338

@[reducible] noncomputable def ec99905_2041_1_409 :
    Nat :=
  ec99905_2041_1_162 ec99905_2041_1_74

@[reducible] noncomputable def ec99905_2041_1_410 :
    Nat :=
  Nat.mul (nat_lit 4722366482869650313939879) ec99905_2041_1_298

@[reducible] noncomputable def ec99905_2041_1_411 :
    Nat :=
  ec99905_2041_1_269 ec99905_2041_1_21

@[reducible] noncomputable def ec99905_2041_1_412 :
    Nat :=
  ec99905_2041_1_176 ec99905_2041_1_61

@[reducible] noncomputable def ec99905_2041_1_413 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_2041_1_342

@[reducible] noncomputable def ec99905_2041_1_414 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2041_1_289

@[reducible] noncomputable def ec99905_2041_1_415 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_276

@[reducible] noncomputable def ec99905_2041_1_416 :
    Nat :=
  ec99905_2041_1_265 ec99905_2041_1_7

@[reducible] noncomputable def ec99905_2041_1_417 :
    Nat :=
  ec99905_2041_1_247 ec99905_2041_1_39

@[reducible] noncomputable def ec99905_2041_1_418 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_305

@[reducible] noncomputable def ec99905_2041_1_419 :
    Nat :=
  ec99905_2041_1_255 ec99905_2041_1_28

@[reducible] noncomputable def ec99905_2041_1_420 :
    Nat :=
  ec99905_2041_1_260 ec99905_2041_1_7

@[reducible] noncomputable def ec99905_2041_1_421 :
    Nat :=
  ec99905_2041_1_252 ec99905_2041_1_37

@[reducible] noncomputable def ec99905_2041_1_422 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_289

@[reducible] noncomputable def ec99905_2041_1_424 :
    Nat :=
  ec99905_2041_1_249 ec99905_2041_1_75

@[reducible] noncomputable def ec99905_2041_1_425 :
    Nat :=
  ec99905_2041_1_269 ec99905_2041_1_52

@[reducible] noncomputable def ec99905_2041_1_426 :
    Nat :=
  ec99905_2041_1_257 ec99905_2041_1_60

@[reducible] noncomputable def ec99905_2041_1_428 :
    Nat :=
  ec99905_2041_1_254 ec99905_2041_1_72

@[reducible] noncomputable def ec99905_2041_1_429 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_2041_1_367

@[reducible] noncomputable def ec99905_2041_1_430 :
    Nat :=
  ec99905_2041_1_253 ec99905_2041_1_78

@[reducible] noncomputable def ec99905_2041_1_431 :
    Nat :=
  ec99905_2041_1_250 ec99905_2041_1_56

@[reducible] noncomputable def ec99905_2041_1_432 :
    Nat :=
  ec99905_2041_1_252 ec99905_2041_1_72

@[reducible] noncomputable def ec99905_2041_1_434 :
    Nat :=
  ec99905_2041_1_251 ec99905_2041_1_71

@[reducible] noncomputable def ec99905_2041_1_435 :
    Nat :=
  ec99905_2041_1_255 ec99905_2041_1_69

@[reducible] noncomputable def ec99905_2041_1_437 :
    Nat :=
  ec99905_2041_1_259 ec99905_2041_1_56

@[reducible] noncomputable def ec99905_2041_1_438 :
    Nat :=
  ec99905_2041_1_264 ec99905_2041_1_75

@[reducible] noncomputable def ec99905_2041_1_440 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_369

@[reducible] noncomputable def ec99905_2041_1_441 :
    Nat :=
  ec99905_2041_1_267 ec99905_2041_1_52

@[reducible] noncomputable def ec99905_2041_1_442 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_387

@[reducible] noncomputable def ec99905_2041_1_443 :
    Nat :=
  Nat.add ec99905_2041_1_393 (nat_lit 0)

@[reducible] noncomputable def ec99905_2041_1_444 :
    Nat :=
  ec99905_2041_1_256 ec99905_2041_1_78

@[reducible] noncomputable def ec99905_2041_1_445 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_2041_1_411

@[reducible] noncomputable def ec99905_2041_1_446 :
    Nat :=
  ec99905_2041_1_247 ec99905_2041_1_60

@[reducible] noncomputable def ec99905_2041_1_447 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_2041_1_378

@[reducible] noncomputable def ec99905_2041_1_448 :
    Nat :=
  ec99905_2041_1_265 ec99905_2041_1_68

@[reducible] noncomputable def ec99905_2041_1_449 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_405

@[reducible] noncomputable def ec99905_2041_1_450 :
    Nat :=
  ec99905_2041_1_266 ec99905_2041_1_71

@[reducible] noncomputable def ec99905_2041_1_451 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_398

@[reducible] noncomputable def ec99905_2041_1_452 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_404

@[reducible] noncomputable def ec99905_2041_1_453 :
    Nat :=
  ec99905_2041_1_270 ec99905_2041_1_69

@[reducible] noncomputable def ec99905_2041_1_454 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_2041_1_383

@[reducible] noncomputable def ec99905_2041_1_455 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_2041_1_422

@[reducible] noncomputable def ec99905_2041_1_462 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_435

@[reducible] noncomputable def ec99905_2041_1_466 :
    Nat :=
  ec99905_2041_1_259 ec99905_2041_1_117

@[reducible] noncomputable def ec99905_2041_1_468 :
    Nat :=
  ec99905_2041_1_251 ec99905_2041_1_126

@[reducible] noncomputable def ec99905_2041_1_470 :
    Nat :=
  ec99905_2041_1_256 ec99905_2041_1_122

@[reducible] noncomputable def ec99905_2041_1_472 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_428

@[reducible] noncomputable def ec99905_2041_1_473 :
    Nat :=
  ec99905_2041_1_250 ec99905_2041_1_117

@[reducible] noncomputable def ec99905_2041_1_474 :
    Nat :=
  ec99905_2041_1_265 ec99905_2041_1_120

@[reducible] noncomputable def ec99905_2041_1_475 :
    Nat :=
  ec99905_2041_1_266 ec99905_2041_1_126

@[reducible] noncomputable def ec99905_2041_1_476 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_2041_1_431

@[reducible] noncomputable def ec99905_2041_1_477 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_426

@[reducible] noncomputable def ec99905_2041_1_478 :
    Nat :=
  ec99905_2041_1_253 ec99905_2041_1_122

@[reducible] noncomputable def ec99905_2041_1_479 :
    Nat :=
  ec99905_2041_1_269 ec99905_2041_1_101

@[reducible] noncomputable def ec99905_2041_1_480 :
    Nat :=
  ec99905_2041_1_247 ec99905_2041_1_107

@[reducible] noncomputable def ec99905_2041_1_481 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_437

@[reducible] noncomputable def ec99905_2041_1_482 :
    Nat :=
  ec99905_2041_1_254 ec99905_2041_1_116

@[reducible] noncomputable def ec99905_2041_1_483 :
    Nat :=
  ec99905_2041_1_264 ec99905_2041_1_123

@[reducible] noncomputable def ec99905_2041_1_484 :
    Nat :=
  ec99905_2041_1_252 ec99905_2041_1_116

@[reducible] noncomputable def ec99905_2041_1_485 :
    Nat :=
  ec99905_2041_1_255 ec99905_2041_1_127

@[reducible] noncomputable def ec99905_2041_1_486 :
    Nat :=
  ec99905_2041_1_260 ec99905_2041_1_120

@[reducible] noncomputable def ec99905_2041_1_487 :
    Nat :=
  ec99905_2041_1_270 ec99905_2041_1_127

@[reducible] noncomputable def ec99905_2041_1_488 :
    Nat :=
  ec99905_2041_1_267 ec99905_2041_1_101

@[reducible] noncomputable def ec99905_2041_1_489 :
    Nat :=
  Nat.mul (nat_lit 12800) ec99905_2041_1_425

@[reducible] noncomputable def ec99905_2041_1_491 :
    Nat :=
  ec99905_2041_1_249 ec99905_2041_1_123

@[reducible] noncomputable def ec99905_2041_1_492 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_2041_1_446

@[reducible] noncomputable def ec99905_2041_1_496 :
    Nat :=
  ec99905_2041_1_5 ec99905_2041_1_442

@[reducible] noncomputable def ec99905_2041_1_497 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_443

@[reducible] noncomputable def ec99905_2041_1_500 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_482

@[reducible] noncomputable def ec99905_2041_1_501 :
    Nat :=
  Nat.mul (nat_lit 32) ec99905_2041_1_470

@[reducible] noncomputable def ec99905_2041_1_502 :
    Nat :=
  Nat.add ec99905_2041_1_229 ec99905_2041_1_202

@[reducible] noncomputable def ec99905_2041_1_503 :
    Nat :=
  Nat.mul (nat_lit 512) ec99905_2041_1_466

@[reducible] noncomputable def ec99905_2041_1_504 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2041_1_505 :
    Nat :=
  Nat.mul (nat_lit 2560) ec99905_2041_1_483

@[reducible] noncomputable def ec99905_2041_1_508 :
    Nat :=
  Nat.add ec99905_2041_1_222 ec99905_2041_1_205

@[reducible] noncomputable def ec99905_2041_1_510 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2041_1_478

@[reducible] noncomputable def ec99905_2041_1_512 :
    Nat :=
  Nat.mul (nat_lit 25) ec99905_2041_1_468

@[reducible] noncomputable def ec99905_2041_1_514 :
    Real :=
  Real.exp ec99905_2041_1_504

@[reducible] noncomputable def ec99905_2041_1_519 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_472

@[reducible] noncomputable def ec99905_2041_1_522 :
    Nat :=
  ec99905_2041_1_349 ec99905_2041_1_234

@[reducible] noncomputable def ec99905_2041_1_524 :
    Nat :=
  Nat.add ec99905_2041_1_234 ec99905_2041_1_305

@[reducible] noncomputable def ec99905_2041_1_528 :
    Nat :=
  Nat.add ec99905_2041_1_196 ec99905_2041_1_326

@[reducible] noncomputable def ec99905_2041_1_532 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_514

@[reducible] noncomputable def ec99905_2041_1_533 :
    Nat :=
  Nat.add ec99905_2041_1_285 ec99905_2041_1_324

@[reducible] noncomputable def ec99905_2041_1_535 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_536 :
    Nat :=
  Nat.add ec99905_2041_1_307 ec99905_2041_1_282

@[reducible] noncomputable def ec99905_2041_1_538 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_539 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_544 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_546 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_568 :
    Nat :=
  Nat.add ec99905_2041_1_366 ec99905_2041_1_272

@[reducible] noncomputable def ec99905_2041_1_571 :
    Nat :=
  Nat.add ec99905_2041_1_390 ec99905_2041_1_322

@[reducible] noncomputable def ec99905_2041_1_572 :
    Nat :=
  ec99905_2041_1_349 ec99905_2041_1_391

@[reducible] noncomputable def ec99905_2041_1_573 :
    Nat :=
  Nat.add ec99905_2041_1_323 ec99905_2041_1_394

@[reducible] noncomputable def ec99905_2041_1_574 :
    Nat :=
  ec99905_2041_1_357 ec99905_2041_1_403

@[reducible] noncomputable def ec99905_2041_1_578 :
    Nat :=
  Nat.add ec99905_2041_1_288 ec99905_2041_1_371

@[reducible] noncomputable def ec99905_2041_1_579 :
    Nat :=
  Nat.add ec99905_2041_1_409 ec99905_2041_1_343

@[reducible] noncomputable def ec99905_2041_1_581 :
    Nat :=
  Nat.add ec99905_2041_1_392 ec99905_2041_1_291

@[reducible] noncomputable def ec99905_2041_1_582 :
    Nat :=
  Nat.add ec99905_2041_1_415 ec99905_2041_1_303

@[reducible] noncomputable def ec99905_2041_1_584 :
    Nat :=
  Nat.add ec99905_2041_1_295 ec99905_2041_1_402

@[reducible] noncomputable def ec99905_2041_1_585 :
    Nat :=
  Nat.add ec99905_2041_1_412 ec99905_2041_1_299

@[reducible] noncomputable def ec99905_2041_1_587 :
    Nat :=
  Nat.add ec99905_2041_1_328 ec99905_2041_1_404

@[reducible] noncomputable def ec99905_2041_1_590 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_533

@[reducible] noncomputable def ec99905_2041_1_593 :
    Nat :=
  Nat.add ec99905_2041_1_368 ec99905_2041_1_359

@[reducible] noncomputable def ec99905_2041_1_594 :
    Nat :=
  ec99905_2041_1_357 ec99905_2041_1_452

@[reducible] noncomputable def ec99905_2041_1_596 :
    Nat :=
  Nat.add ec99905_2041_1_447 ec99905_2041_1_347

@[reducible] noncomputable def ec99905_2041_1_597 :
    Nat :=
  Nat.add ec99905_2041_1_408 ec99905_2041_1_416

@[reducible] noncomputable def ec99905_2041_1_601 :
    Nat :=
  Nat.add ec99905_2041_1_332 ec99905_2041_1_451

@[reducible] noncomputable def ec99905_2041_1_604 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_2041_1_573

@[reducible] noncomputable def ec99905_2041_1_605 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_571

@[reducible] noncomputable def ec99905_2041_1_606 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_581

@[reducible] noncomputable def ec99905_2041_1_607 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_587

@[reducible] noncomputable def ec99905_2041_1_609 :
    Nat :=
  ec99905_2041_1_1 ec99905_2041_1_578

@[reducible] noncomputable def ec99905_2041_1_610 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec99905_2041_1_568

@[reducible] noncomputable def ec99905_2041_1_611 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_579

@[reducible] noncomputable def ec99905_2041_1_612 :
    Nat :=
  ec99905_2041_1_1 ec99905_2041_1_584

@[reducible] noncomputable def ec99905_2041_1_614 :
    Nat :=
  Nat.add ec99905_2041_1_373 ec99905_2041_1_449

@[reducible] noncomputable def ec99905_2041_1_615 :
    Nat :=
  Nat.add ec99905_2041_1_440 ec99905_2041_1_370

@[reducible] noncomputable def ec99905_2041_1_617 :
    Nat :=
  Nat.add ec99905_2041_1_374 ec99905_2041_1_434

@[reducible] noncomputable def ec99905_2041_1_618 :
    Nat :=
  Nat.add ec99905_2041_1_429 ec99905_2041_1_413

@[reducible] noncomputable def ec99905_2041_1_620 :
    Nat :=
  Nat.add ec99905_2041_1_338 ec99905_2041_1_474

@[reducible] noncomputable def ec99905_2041_1_622 :
    Nat :=
  Nat.add ec99905_2041_1_365 ec99905_2041_1_462

@[reducible] noncomputable def ec99905_2041_1_624 :
    Nat :=
  Nat.add ec99905_2041_1_486 ec99905_2041_1_420

@[reducible] noncomputable def ec99905_2041_1_628 :
    Nat :=
  Nat.add ec99905_2041_1_360 ec99905_2041_1_485

@[reducible] noncomputable def ec99905_2041_1_630 :
    Nat :=
  Nat.add ec99905_2041_1_386 ec99905_2041_1_480

@[reducible] noncomputable def ec99905_2041_1_632 :
    Nat :=
  Nat.add ec99905_2041_1_481 ec99905_2041_1_379

@[reducible] noncomputable def ec99905_2041_1_633 :
    Nat :=
  Nat.add ec99905_2041_1_477 ec99905_2041_1_414

@[reducible] noncomputable def ec99905_2041_1_637 :
    Nat :=
  Nat.add ec99905_2041_1_410 ec99905_2041_1_489

@[reducible] noncomputable def ec99905_2041_1_638 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626

@[reducible] noncomputable def ec99905_2041_1_640 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2041_1_615

@[reducible] noncomputable def ec99905_2041_1_641 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_618

@[reducible] noncomputable def ec99905_2041_1_642 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634

@[reducible] noncomputable def ec99905_2041_1_643 :
    Real :=
  ec99905_2041_1_181 ec99905_2041_1_544

@[reducible] noncomputable def ec99905_2041_1_644 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2559)) ec99905_2041_1_614

@[reducible] noncomputable def ec99905_2041_1_645 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636

@[reducible] noncomputable def ec99905_2041_1_646 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_617

@[reducible] noncomputable def ec99905_2041_1_647 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626

@[reducible] noncomputable def ec99905_2041_1_648 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636

@[reducible] noncomputable def ec99905_2041_1_649 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634

@[reducible] noncomputable def ec99905_2041_1_650 :
    Nat :=
  ec99905_2041_1_645 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_651 :
    Nat :=
  ec99905_2041_1_647 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_652 :
    Nat :=
  ec99905_2041_1_642 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_653 :
    Nat :=
  Nat.add ec99905_2041_1_401 ec99905_2041_1_500

@[reducible] noncomputable def ec99905_2041_1_656 :
    Nat :=
  ec99905_2041_1_638 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_657 :
    Nat :=
  ec99905_2041_1_648 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_658 :
    Nat :=
  Nat.add ec99905_2041_1_484 ec99905_2041_1_432

@[reducible] noncomputable def ec99905_2041_1_659 :
    Nat :=
  Nat.add ec99905_2041_1_450 ec99905_2041_1_475

@[reducible] noncomputable def ec99905_2041_1_660 :
    Nat :=
  Nat.add ec99905_2041_1_503 ec99905_2041_1_396

@[reducible] noncomputable def ec99905_2041_1_661 :
    Nat :=
  Nat.add ec99905_2041_1_384 ec99905_2041_1_510

@[reducible] noncomputable def ec99905_2041_1_663 :
    Nat :=
  Nat.add ec99905_2041_1_479 ec99905_2041_1_445

@[reducible] noncomputable def ec99905_2041_1_664 :
    Nat :=
  ec99905_2041_1_649 (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_665 :
    Nat :=
  Nat.add ec99905_2041_1_361 ec99905_2041_1_512

@[reducible] noncomputable def ec99905_2041_1_667 :
    Nat :=
  Nat.add ec99905_2041_1_395 ec99905_2041_1_501

@[reducible] noncomputable def ec99905_2041_1_668 :
    Nat :=
  Nat.add ec99905_2041_1_424 ec99905_2041_1_491

@[reducible] noncomputable def ec99905_2041_1_669 :
    Nat :=
  Nat.add ec99905_2041_1_453 ec99905_2041_1_487

@[reducible] noncomputable def ec99905_2041_1_670 :
    Nat :=
  Nat.add ec99905_2041_1_505 ec99905_2041_1_388

@[reducible] noncomputable def ec99905_2041_1_671 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec99905_2041_1_632

@[reducible] noncomputable def ec99905_2041_1_672 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_2041_1_633

@[reducible] noncomputable def ec99905_2041_1_673 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_630

@[reducible] noncomputable def ec99905_2041_1_674 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_628

@[reducible] noncomputable def ec99905_2041_1_675 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_637

@[reducible] noncomputable def ec99905_2041_1_677 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_651

@[reducible] noncomputable def ec99905_2041_1_678 :
    Nat :=
  Nat.add ec99905_2041_1_476 ec99905_2041_1_473

@[reducible] noncomputable def ec99905_2041_1_679 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_2041_1_657

@[reducible] noncomputable def ec99905_2041_1_680 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_657

@[reducible] noncomputable def ec99905_2041_1_681 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_656

@[reducible] noncomputable def ec99905_2041_1_682 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_20

@[reducible] noncomputable def ec99905_2041_1_683 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_29

@[reducible] noncomputable def ec99905_2041_1_685 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_29

@[reducible] noncomputable def ec99905_2041_1_686 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_20

@[reducible] noncomputable def ec99905_2041_1_687 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_650

@[reducible] noncomputable def ec99905_2041_1_688 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_664

@[reducible] noncomputable def ec99905_2041_1_689 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_4

@[reducible] noncomputable def ec99905_2041_1_693 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_2041_1_651

@[reducible] noncomputable def ec99905_2041_1_694 :
    Nat :=
  Nat.add ec99905_2041_1_522 ec99905_2041_1_391

@[reducible] noncomputable def ec99905_2041_1_695 :
    Nat :=
  Nat.mul (nat_lit 11) ec99905_2041_1_652

@[reducible] noncomputable def ec99905_2041_1_696 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_4

@[reducible] noncomputable def ec99905_2041_1_698 :
    Nat :=
  ec99905_2041_1_9 ec99905_2041_1_660

@[reducible] noncomputable def ec99905_2041_1_699 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_670

@[reducible] noncomputable def ec99905_2041_1_700 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec99905_2041_1_661

@[reducible] noncomputable def ec99905_2041_1_701 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_65

@[reducible] noncomputable def ec99905_2041_1_702 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_65

@[reducible] noncomputable def ec99905_2041_1_706 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_79

@[reducible] noncomputable def ec99905_2041_1_708 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_689

@[reducible] noncomputable def ec99905_2041_1_709 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_66

@[reducible] noncomputable def ec99905_2041_1_710 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_686

@[reducible] noncomputable def ec99905_2041_1_711 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_2041_1_682

@[reducible] noncomputable def ec99905_2041_1_713 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_66

@[reducible] noncomputable def ec99905_2041_1_714 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_79

@[reducible] noncomputable def ec99905_2041_1_716 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2041_1_682

@[reducible] noncomputable def ec99905_2041_1_718 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_683

@[reducible] noncomputable def ec99905_2041_1_721 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4250129834582680692248909)) ec99905_2041_1_680

@[reducible] noncomputable def ec99905_2041_1_722 :
    Nat → Nat :=
  Nat.add ec99905_2041_1_718

@[reducible] noncomputable def ec99905_2041_1_723 :
    Nat → Nat :=
  Nat.add ec99905_2041_1_709

@[reducible] noncomputable def ec99905_2041_1_724 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7009762748009629614009)) ec99905_2041_1_677

@[reducible] noncomputable def ec99905_2041_1_725 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_131

@[reducible] noncomputable def ec99905_2041_1_726 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_131

@[reducible] noncomputable def ec99905_2041_1_727 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_118

@[reducible] noncomputable def ec99905_2041_1_728 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_108

@[reducible] noncomputable def ec99905_2041_1_729 :
    Nat :=
  Nat.add ec99905_2041_1_454 ec99905_2041_1_536

@[reducible] noncomputable def ec99905_2041_1_731 :
    Nat :=
  Nat.mul (nat_lit 32) ec99905_2041_1_713

@[reducible] noncomputable def ec99905_2041_1_732 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_2041_1_706

@[reducible] noncomputable def ec99905_2041_1_733 :
    Nat :=
  Nat.add ec99905_2041_1_385 ec99905_2041_1_585

@[reducible] noncomputable def ec99905_2041_1_734 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_2041_1_706

@[reducible] noncomputable def ec99905_2041_1_735 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2041_1_701

@[reducible] noncomputable def ec99905_2041_1_736 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_118

@[reducible] noncomputable def ec99905_2041_1_737 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_108

@[reducible] noncomputable def ec99905_2041_1_739 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_2041_1_702

@[reducible] noncomputable def ec99905_2041_1_741 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2041_1_714

@[reducible] noncomputable def ec99905_2041_1_742 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29014219670751100180365311)) ec99905_2041_1_716

@[reducible] noncomputable def ec99905_2041_1_743 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_245

@[reducible] noncomputable def ec99905_2041_1_744 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_210

@[reducible] noncomputable def ec99905_2041_1_748 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_187

@[reducible] noncomputable def ec99905_2041_1_749 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_210

@[reducible] noncomputable def ec99905_2041_1_751 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_187

@[reducible] noncomputable def ec99905_2041_1_752 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_245

@[reducible] noncomputable def ec99905_2041_1_753 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_733

@[reducible] noncomputable def ec99905_2041_1_754 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_2041_1_744

@[reducible] noncomputable def ec99905_2041_1_755 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_300

@[reducible] noncomputable def ec99905_2041_1_756 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_300

@[reducible] noncomputable def ec99905_2041_1_757 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_278

@[reducible] noncomputable def ec99905_2041_1_758 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_314

@[reducible] noncomputable def ec99905_2041_1_759 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_278

@[reducible] noncomputable def ec99905_2041_1_760 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_314

@[reducible] noncomputable def ec99905_2041_1_766 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_363

@[reducible] noncomputable def ec99905_2041_1_767 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_362

@[reducible] noncomputable def ec99905_2041_1_769 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_363

@[reducible] noncomputable def ec99905_2041_1_770 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_362

@[reducible] noncomputable def ec99905_2041_1_772 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_389

@[reducible] noncomputable def ec99905_2041_1_773 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_389

@[reducible] noncomputable def ec99905_2041_1_774 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_436

@[reducible] noncomputable def ec99905_2041_1_776 :
    Nat :=
  Nat.add ec99905_2041_1_659 ec99905_2041_1_406

@[reducible] noncomputable def ec99905_2041_1_777 :
    Nat :=
  Nat.add ec99905_2041_1_669 ec99905_2041_1_419

@[reducible] noncomputable def ec99905_2041_1_778 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_436

@[reducible] noncomputable def ec99905_2041_1_779 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_427

@[reducible] noncomputable def ec99905_2041_1_780 :
    Nat :=
  Nat.add ec99905_2041_1_624 ec99905_2041_1_448

@[reducible] noncomputable def ec99905_2041_1_781 :
    Nat :=
  Nat.add ec99905_2041_1_658 ec99905_2041_1_372

@[reducible] noncomputable def ec99905_2041_1_782 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_439

@[reducible] noncomputable def ec99905_2041_1_783 :
    Nat :=
  Nat.add ec99905_2041_1_407 ec99905_2041_1_668

@[reducible] noncomputable def ec99905_2041_1_785 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_439

@[reducible] noncomputable def ec99905_2041_1_786 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_427

@[reducible] noncomputable def ec99905_2041_1_796 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_465

@[reducible] noncomputable def ec99905_2041_1_797 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_461

@[reducible] noncomputable def ec99905_2041_1_798 :
    Nat :=
  Nat.add ec99905_2041_1_441 ec99905_2041_1_663

@[reducible] noncomputable def ec99905_2041_1_799 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_464

@[reducible] noncomputable def ec99905_2041_1_800 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_464

@[reducible] noncomputable def ec99905_2041_1_801 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_461

@[reducible] noncomputable def ec99905_2041_1_803 :
    Nat :=
  Nat.add ec99905_2041_1_380 ec99905_2041_1_678

@[reducible] noncomputable def ec99905_2041_1_804 :
    Nat :=
  Nat.add ec99905_2041_1_667 ec99905_2041_1_430

@[reducible] noncomputable def ec99905_2041_1_805 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_465

@[reducible] noncomputable def ec99905_2041_1_806 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_777

@[reducible] noncomputable def ec99905_2041_1_807 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_776

@[reducible] noncomputable def ec99905_2041_1_808 :
    Nat :=
  ec99905_2041_1_34 ec99905_2041_1_781

@[reducible] noncomputable def ec99905_2041_1_809 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63999)) ec99905_2041_1_783

@[reducible] noncomputable def ec99905_2041_1_812 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_509

@[reducible] noncomputable def ec99905_2041_1_813 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_511

@[reducible] noncomputable def ec99905_2041_1_814 :
    Nat :=
  Nat.add ec99905_2041_1_673 ec99905_2041_1_455

@[reducible] noncomputable def ec99905_2041_1_815 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_499

@[reducible] noncomputable def ec99905_2041_1_817 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_511

@[reducible] noncomputable def ec99905_2041_1_818 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_499

@[reducible] noncomputable def ec99905_2041_1_819 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_509

@[reducible] noncomputable def ec99905_2041_1_821 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5119)) ec99905_2041_1_803

@[reducible] noncomputable def ec99905_2041_1_822 :
    Nat :=
  ec99905_2041_1_5 ec99905_2041_1_804

@[reducible] noncomputable def ec99905_2041_1_823 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec99905_2041_1_798

@[reducible] noncomputable def ec99905_2041_1_826 :
    Nat :=
  Nat.add ec99905_2041_1_497 ec99905_2041_1_672

@[reducible] noncomputable def ec99905_2041_1_827 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_527

@[reducible] noncomputable def ec99905_2041_1_828 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_527

@[reducible] noncomputable def ec99905_2041_1_829 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_525

@[reducible] noncomputable def ec99905_2041_1_830 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_529

@[reducible] noncomputable def ec99905_2041_1_832 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_529

@[reducible] noncomputable def ec99905_2041_1_833 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_525

@[reducible] noncomputable def ec99905_2041_1_834 :
    Nat :=
  Nat.add ec99905_2041_1_590 ec99905_2041_1_593

@[reducible] noncomputable def ec99905_2041_1_837 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_542

@[reducible] noncomputable def ec99905_2041_1_838 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_549

@[reducible] noncomputable def ec99905_2041_1_839 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_543

@[reducible] noncomputable def ec99905_2041_1_841 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_542

@[reducible] noncomputable def ec99905_2041_1_843 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_549

@[reducible] noncomputable def ec99905_2041_1_845 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_543

@[reducible] noncomputable def ec99905_2041_1_854 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_575

@[reducible] noncomputable def ec99905_2041_1_855 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_570

@[reducible] noncomputable def ec99905_2041_1_862 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_580

@[reducible] noncomputable def ec99905_2041_1_866 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_575

@[reducible] noncomputable def ec99905_2041_1_867 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_570

@[reducible] noncomputable def ec99905_2041_1_875 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_602

@[reducible] noncomputable def ec99905_2041_1_876 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_603

@[reducible] noncomputable def ec99905_2041_1_877 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_598

@[reducible] noncomputable def ec99905_2041_1_878 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_603

@[reducible] noncomputable def ec99905_2041_1_879 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_602

@[reducible] noncomputable def ec99905_2041_1_880 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_598

@[reducible] noncomputable def ec99905_2041_1_884 :
    Nat :=
  ec99905_2041_1_647 ec99905_2041_1_616

@[reducible] noncomputable def ec99905_2041_1_885 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_2041_1_875

@[reducible] noncomputable def ec99905_2041_1_886 :
    Nat :=
  ec99905_2041_1_642 ec99905_2041_1_619

@[reducible] noncomputable def ec99905_2041_1_887 :
    Nat :=
  ec99905_2041_1_648 ec99905_2041_1_613

@[reducible] noncomputable def ec99905_2041_1_888 :
    Nat :=
  ec99905_2041_1_645 ec99905_2041_1_613

@[reducible] noncomputable def ec99905_2041_1_889 :
    Nat :=
  ec99905_2041_1_649 ec99905_2041_1_619

@[reducible] noncomputable def ec99905_2041_1_890 :
    Nat :=
  ec99905_2041_1_638 ec99905_2041_1_616

@[reducible] noncomputable def ec99905_2041_1_892 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_2041_1_888

@[reducible] noncomputable def ec99905_2041_1_895 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2041_1_889

@[reducible] noncomputable def ec99905_2041_1_924 :
    Nat :=
  Nat.add ec99905_2041_1_519 ec99905_2041_1_808

@[reducible] noncomputable def ec99905_2041_1_934 :
    Nat :=
  ec99905_2041_1_723 ec99905_2041_1_711

@[reducible] noncomputable def ec99905_2041_1_935 :
    Nat :=
  Nat.add ec99905_2041_1_741 ec99905_2041_1_679

@[reducible] noncomputable def ec99905_2041_1_936 :
    Nat :=
  Nat.add ec99905_2041_1_735 ec99905_2041_1_693

@[reducible] noncomputable def ec99905_2041_1_939 :
    Nat :=
  Nat.add ec99905_2041_1_597 ec99905_2041_1_780

@[reducible] noncomputable def ec99905_2041_1_940 :
    Nat :=
  ec99905_2041_1_723 ec99905_2041_1_737

@[reducible] noncomputable def ec99905_2041_1_941 :
    Nat :=
  Nat.add ec99905_2041_1_743 ec99905_2041_1_696

@[reducible] noncomputable def ec99905_2041_1_943 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1106)) ec99905_2041_1_935

@[reducible] noncomputable def ec99905_2041_1_944 :
    Nat :=
  Nat.add ec99905_2041_1_687 ec99905_2041_1_759

@[reducible] noncomputable def ec99905_2041_1_953 :
    Nat :=
  ec99905_2041_1_31 ec99905_2041_1_941

@[reducible] noncomputable def ec99905_2041_1_969 :
    Nat :=
  Nat.add ec99905_2041_1_726 ec99905_2041_1_748

@[reducible] noncomputable def ec99905_2041_1_973 :
    Nat :=
  ec99905_2041_1_31 ec99905_2041_1_944

@[reducible] noncomputable def ec99905_2041_1_977 :
    Nat :=
  Nat.add ec99905_2041_1_778 ec99905_2041_1_685

@[reducible] noncomputable def ec99905_2041_1_978 :
    Nat :=
  ec99905_2041_1_722 ec99905_2041_1_766

@[reducible] noncomputable def ec99905_2041_1_983 :
    Nat :=
  Nat.add ec99905_2041_1_644 ec99905_2041_1_809

@[reducible] noncomputable def ec99905_2041_1_988 :
    Nat :=
  Nat.add ec99905_2041_1_665 ec99905_2041_1_807

@[reducible] noncomputable def ec99905_2041_1_989 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_969

@[reducible] noncomputable def ec99905_2041_1_990 :
    Nat :=
  Nat.add ec99905_2041_1_760 ec99905_2041_1_749

@[reducible] noncomputable def ec99905_2041_1_991 :
    Nat :=
  Nat.add ec99905_2041_1_674 ec99905_2041_1_806

@[reducible] noncomputable def ec99905_2041_1_992 :
    Nat :=
  Nat.add ec99905_2041_1_731 ec99905_2041_1_773

@[reducible] noncomputable def ec99905_2041_1_993 :
    Nat :=
  Nat.add ec99905_2041_1_799 ec99905_2041_1_685

@[reducible] noncomputable def ec99905_2041_1_994 :
    Nat :=
  Nat.add ec99905_2041_1_757 ec99905_2041_1_752

@[reducible] noncomputable def ec99905_2041_1_995 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_978

@[reducible] noncomputable def ec99905_2041_1_997 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_977

@[reducible] noncomputable def ec99905_2041_1_998 :
    Nat :=
  Nat.add ec99905_2041_1_675 ec99905_2041_1_823

@[reducible] noncomputable def ec99905_2041_1_999 :
    Nat :=
  Nat.add ec99905_2041_1_681 ec99905_2041_1_815

@[reducible] noncomputable def ec99905_2041_1_1000 :
    Nat :=
  Nat.add ec99905_2041_1_819 ec99905_2041_1_688

@[reducible] noncomputable def ec99905_2041_1_1001 :
    Nat :=
  Nat.add ec99905_2041_1_652 ec99905_2041_1_827

@[reducible] noncomputable def ec99905_2041_1_1004 :
    Nat :=
  ec99905_2041_1_23 ec99905_2041_1_990

@[reducible] noncomputable def ec99905_2041_1_1006 :
    Nat :=
  ec99905_2041_1_3 ec99905_2041_1_993

@[reducible] noncomputable def ec99905_2041_1_1007 :
    Nat :=
  ec99905_2041_1_31 ec99905_2041_1_994

@[reducible] noncomputable def ec99905_2041_1_1010 :
    Nat :=
  Nat.add ec99905_2041_1_700 ec99905_2041_1_822

@[reducible] noncomputable def ec99905_2041_1_1011 :
    Nat :=
  Nat.add ec99905_2041_1_797 ec99905_2041_1_736

@[reducible] noncomputable def ec99905_2041_1_1012 :
    Nat :=
  Nat.add ec99905_2041_1_698 ec99905_2041_1_821

@[reducible] noncomputable def ec99905_2041_1_1014 :
    Nat :=
  Nat.add ec99905_2041_1_755 ec99905_2041_1_769

@[reducible] noncomputable def ec99905_2041_1_1015 :
    Nat :=
  Nat.add ec99905_2041_1_801 ec99905_2041_1_734

@[reducible] noncomputable def ec99905_2041_1_1018 :
    Nat :=
  Nat.add ec99905_2041_1_838 ec99905_2041_1_664

@[reducible] noncomputable def ec99905_2041_1_1020 :
    Nat :=
  ec99905_2041_1_3 ec99905_2041_1_999

@[reducible] noncomputable def ec99905_2041_1_1022 :
    Nat :=
  ec99905_2041_1_23 ec99905_2041_1_1001

@[reducible] noncomputable def ec99905_2041_1_1023 :
    Nat :=
  ec99905_2041_1_23 ec99905_2041_1_1000

@[reducible] noncomputable def ec99905_2041_1_1027 :
    Nat :=
  Nat.add ec99905_2041_1_708 ec99905_2041_1_830

@[reducible] noncomputable def ec99905_2041_1_1030 :
    Nat :=
  Nat.add ec99905_2041_1_756 ec99905_2041_1_774

@[reducible] noncomputable def ec99905_2041_1_1031 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1011

@[reducible] noncomputable def ec99905_2041_1_1032 :
    Nat :=
  ec99905_2041_1_2 ec99905_2041_1_1018

@[reducible] noncomputable def ec99905_2041_1_1033 :
    Nat :=
  Nat.add ec99905_2041_1_696 ec99905_2041_1_854

@[reducible] noncomputable def ec99905_2041_1_1035 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1027

@[reducible] noncomputable def ec99905_2041_1_1036 :
    Nat :=
  Nat.add ec99905_2041_1_710 ec99905_2041_1_855

@[reducible] noncomputable def ec99905_2041_1_1037 :
    Nat :=
  Nat.add ec99905_2041_1_695 ec99905_2041_1_877

@[reducible] noncomputable def ec99905_2041_1_1039 :
    Nat :=
  Nat.add ec99905_2041_1_772 ec99905_2041_1_796

@[reducible] noncomputable def ec99905_2041_1_1047 :
    Nat :=
  Nat.add ec99905_2041_1_817 ec99905_2041_1_770

@[reducible] noncomputable def ec99905_2041_1_1048 :
    Nat :=
  Nat.add ec99905_2041_1_879 ec99905_2041_1_706

@[reducible] noncomputable def ec99905_2041_1_1049 :
    Nat :=
  ec99905_2041_1_722 ec99905_2041_1_876

@[reducible] noncomputable def ec99905_2041_1_1057 :
    Nat :=
  ec99905_2041_1_23 ec99905_2041_1_1037

@[reducible] noncomputable def ec99905_2041_1_1059 :
    Nat :=
  ec99905_2041_1_2 ec99905_2041_1_1036

@[reducible] noncomputable def ec99905_2041_1_1060 :
    Nat :=
  Nat.add ec99905_2041_1_785 ec99905_2041_1_812

@[reducible] noncomputable def ec99905_2041_1_1061 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1048

@[reducible] noncomputable def ec99905_2041_1_1062 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1049

@[reducible] noncomputable def ec99905_2041_1_1063 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1047

@[reducible] noncomputable def ec99905_2041_1_1064 :
    Nat :=
  Nat.add ec99905_2041_1_818 ec99905_2041_1_800

@[reducible] noncomputable def ec99905_2041_1_1065 :
    Nat :=
  Nat.add ec99905_2041_1_782 ec99905_2041_1_828

@[reducible] noncomputable def ec99905_2041_1_1066 :
    Nat :=
  Nat.add ec99905_2041_1_892 ec99905_2041_1_732

@[reducible] noncomputable def ec99905_2041_1_1067 :
    Nat :=
  Nat.add ec99905_2041_1_786 ec99905_2041_1_845

@[reducible] noncomputable def ec99905_2041_1_1070 :
    Nat :=
  ec99905_2041_1_3 ec99905_2041_1_1064

@[reducible] noncomputable def ec99905_2041_1_1076 :
    Nat :=
  ec99905_2041_1_5 ec99905_2041_1_1066

@[reducible] noncomputable def ec99905_2041_1_1085 :
    Nat :=
  Nat.add ec99905_2041_1_841 ec99905_2041_1_833

@[reducible] noncomputable def ec99905_2041_1_1092 :
    Nat :=
  Nat.add ec99905_2041_1_832 ec99905_2041_1_866

@[reducible] noncomputable def ec99905_2041_1_1094 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1085

@[reducible] noncomputable def ec99905_2041_1_1095 :
    Nat :=
  Nat.add ec99905_2041_1_805 ec99905_2041_1_895

@[reducible] noncomputable def ec99905_2041_1_1098 :
    Nat :=
  Nat.add ec99905_2041_1_867 ec99905_2041_1_843

@[reducible] noncomputable def ec99905_2041_1_1099 :
    Nat :=
  Nat.add ec99905_2041_1_829 ec99905_2041_1_884

@[reducible] noncomputable def ec99905_2041_1_1101 :
    Nat :=
  ec99905_2041_1_2 ec99905_2041_1_1098

@[reducible] noncomputable def ec99905_2041_1_1102 :
    Nat :=
  Nat.add ec99905_2041_1_721 ec99905_2041_1_943

@[reducible] noncomputable def ec99905_2041_1_1104 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1099

@[reducible] noncomputable def ec99905_2041_1_1105 :
    Nat :=
  Nat.add ec99905_2041_1_754 ec99905_2041_1_934

@[reducible] noncomputable def ec99905_2041_1_1106 :
    Nat :=
  Nat.add ec99905_2041_1_878 ec99905_2041_1_890

@[reducible] noncomputable def ec99905_2041_1_1107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11)) ec99905_2041_1_1105

@[reducible] noncomputable def ec99905_2041_1_1110 :
    Nat :=
  Nat.add ec99905_2041_1_885 ec99905_2041_1_887

@[reducible] noncomputable def ec99905_2041_1_1130 :
    Nat :=
  Nat.add ec99905_2041_1_727 ec99905_2041_1_1033

@[reducible] noncomputable def ec99905_2041_1_1131 :
    Nat :=
  Nat.add ec99905_2041_1_751 ec99905_2041_1_1030

@[reducible] noncomputable def ec99905_2041_1_1136 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1131

@[reducible] noncomputable def ec99905_2041_1_1137 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1130

@[reducible] noncomputable def ec99905_2041_1_1138 :
    Nat :=
  Nat.add ec99905_2041_1_779 ec99905_2041_1_1015

@[reducible] noncomputable def ec99905_2041_1_1139 :
    Nat :=
  Nat.add ec99905_2041_1_886 ec99905_2041_1_940

@[reducible] noncomputable def ec99905_2041_1_1140 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1138

@[reducible] noncomputable def ec99905_2041_1_1142 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1139

@[reducible] noncomputable def ec99905_2041_1_1145 :
    Nat :=
  Nat.add ec99905_2041_1_1065 ec99905_2041_1_758

@[reducible] noncomputable def ec99905_2041_1_1146 :
    Nat :=
  Nat.add ec99905_2041_1_1014 ec99905_2041_1_837

@[reducible] noncomputable def ec99905_2041_1_1147 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1146

@[reducible] noncomputable def ec99905_2041_1_1148 :
    Nat :=
  ec99905_2041_1_23 ec99905_2041_1_1145

@[reducible] noncomputable def ec99905_2041_1_1149 :
    Nat :=
  Nat.add ec99905_2041_1_767 ec99905_2041_1_1067

@[reducible] noncomputable def ec99905_2041_1_1154 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1149

@[reducible] noncomputable def ec99905_2041_1_1157 :
    Nat :=
  Nat.add ec99905_2041_1_742 ec99905_2041_1_1101

@[reducible] noncomputable def ec99905_2041_1_1158 :
    Nat :=
  Nat.add ec99905_2041_1_880 ec99905_2041_1_1060

@[reducible] noncomputable def ec99905_2041_1_1162 :
    Nat :=
  ec99905_2041_1_23 ec99905_2041_1_1158

@[reducible] noncomputable def ec99905_2041_1_1163 :
    Nat :=
  Nat.add ec99905_2041_1_1092 ec99905_2041_1_813

@[reducible] noncomputable def ec99905_2041_1_1164 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1163

@[reducible] noncomputable def ec99905_2041_1_1165 :
    Nat :=
  Nat.add ec99905_2041_1_995 ec99905_2041_1_997

@[reducible] noncomputable def ec99905_2041_1_1168 :
    Nat :=
  Nat.add ec99905_2041_1_839 ec99905_2041_1_1110

@[reducible] noncomputable def ec99905_2041_1_1169 :
    Nat :=
  Nat.add ec99905_2041_1_1106 ec99905_2041_1_862

@[reducible] noncomputable def ec99905_2041_1_1171 :
    Nat :=
  Nat.add ec99905_2041_1_936 ec99905_2041_1_1070

@[reducible] noncomputable def ec99905_2041_1_1172 :
    Nat :=
  ec99905_2041_1_0 ec99905_2041_1_1168

@[reducible] noncomputable def ec99905_2041_1_1173 :
    Nat :=
  ec99905_2041_1_36 ec99905_2041_1_1169

@[reducible] noncomputable def ec99905_2041_1_1174 :
    Nat :=
  Nat.add ec99905_2041_1_1022 ec99905_2041_1_1032

@[reducible] noncomputable def ec99905_2041_1_1175 :
    Nat :=
  Nat.add ec99905_2041_1_1007 ec99905_2041_1_1035

@[reducible] noncomputable def ec99905_2041_1_1177 :
    Nat :=
  Nat.add ec99905_2041_1_1057 ec99905_2041_1_992

@[reducible] noncomputable def ec99905_2041_1_1190 :
    Nat :=
  Nat.add ec99905_2041_1_1006 ec99905_2041_1_1104

@[reducible] noncomputable def ec99905_2041_1_1192 :
    Nat :=
  Nat.add ec99905_2041_1_1094 ec99905_2041_1_1062

@[reducible] noncomputable def ec99905_2041_1_1193 :
    Nat :=
  Nat.add ec99905_2041_1_953 ec99905_2041_1_1137

@[reducible] noncomputable def ec99905_2041_1_1195 :
    Nat :=
  Nat.add ec99905_2041_1_724 ec99905_2041_1_1171

@[reducible] noncomputable def ec99905_2041_1_1196 :
    Nat :=
  Nat.add ec99905_2041_1_1107 ec99905_2041_1_1059

@[reducible] noncomputable def ec99905_2041_1_1198 :
    Nat :=
  Nat.add ec99905_2041_1_1076 ec99905_2041_1_1102

@[reducible] noncomputable def ec99905_2041_1_1202 :
    Nat :=
  Nat.add ec99905_2041_1_989 ec99905_2041_1_1147

@[reducible] noncomputable def ec99905_2041_1_1204 :
    Nat :=
  Nat.add ec99905_2041_1_1140 ec99905_2041_1_1031

@[reducible] noncomputable def ec99905_2041_1_1205 :
    Nat :=
  Nat.add ec99905_2041_1_1154 ec99905_2041_1_973

@[reducible] noncomputable def ec99905_2041_1_1210 :
    Nat :=
  Nat.add ec99905_2041_1_1148 ec99905_2041_1_1023

@[reducible] noncomputable def ec99905_2041_1_1220 :
    Nat :=
  Nat.add ec99905_2041_1_1004 ec99905_2041_1_1162

@[reducible] noncomputable def ec99905_2041_1_1224 :
    Nat :=
  Nat.add ec99905_2041_1_1039 ec99905_2041_1_1157

@[reducible] noncomputable def ec99905_2041_1_1229 :
    Nat :=
  Nat.add ec99905_2041_1_1095 ec99905_2041_1_1142

@[reducible] noncomputable def ec99905_2041_1_1236 :
    Nat :=
  Nat.add ec99905_2041_1_1164 ec99905_2041_1_1063

@[reducible] noncomputable def ec99905_2041_1_1238 :
    Nat :=
  Nat.add ec99905_2041_1_1173 ec99905_2041_1_1020

@[reducible] noncomputable def ec99905_2041_1_1241 :
    Nat :=
  Nat.add ec99905_2041_1_1172 ec99905_2041_1_1061

@[reducible] noncomputable def ec99905_2041_1_1261 :
    Nat :=
  Nat.add ec99905_2041_1_1136 ec99905_2041_1_1165

@[reducible] noncomputable def ec99905_2041_1_1275 :
    Nat :=
  Nat.add ec99905_2041_1_1196 ec99905_2041_1_1177

@[reducible] noncomputable def ec99905_2041_1_1277 :
    Nat :=
  Nat.add ec99905_2041_1_1210 ec99905_2041_1_1174

@[reducible] noncomputable def ec99905_2041_1_1282 :
    Nat :=
  Nat.add ec99905_2041_1_1192 ec99905_2041_1_1202

@[reducible] noncomputable def ec99905_2041_1_1286 :
    Nat :=
  Nat.add ec99905_2041_1_1175 ec99905_2041_1_1241

@[reducible] noncomputable def ec99905_2041_1_1288 :
    Nat :=
  Nat.add ec99905_2041_1_1205 ec99905_2041_1_1204

@[reducible] noncomputable def ec99905_2041_1_1290 :
    Nat :=
  Nat.add ec99905_2041_1_1190 ec99905_2041_1_1238

@[reducible] noncomputable def ec99905_2041_1_1291 :
    Nat :=
  Nat.add ec99905_2041_1_1193 ec99905_2041_1_1236

@[reducible] noncomputable def ec99905_2041_1_1293 :
    Nat :=
  Nat.add ec99905_2041_1_1229 ec99905_2041_1_1220

@[reducible] noncomputable def ec99905_2041_1_1330 :
    Nat :=
  Nat.add ec99905_2041_1_1195 ec99905_2041_1_1282

@[reducible] noncomputable def ec99905_2041_1_1332 :
    Nat :=
  Nat.add ec99905_2041_1_1198 ec99905_2041_1_1286

@[reducible] noncomputable def ec99905_2041_1_1339 :
    Nat :=
  Nat.add ec99905_2041_1_1224 ec99905_2041_1_1293

@[reducible] noncomputable def ec99905_2041_1_1355 :
    Nat :=
  Nat.add ec99905_2041_1_1261 ec99905_2041_1_1290

@[reducible] noncomputable def ec99905_2041_1_1356 :
    Nat :=
  Nat.add ec99905_2041_1_1277 ec99905_2041_1_1275

@[reducible] noncomputable def ec99905_2041_1_1379 :
    Nat :=
  Nat.add ec99905_2041_1_1291 ec99905_2041_1_1288

@[reducible] noncomputable def ec99905_2545_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_21

@[reducible] noncomputable def ec99905_2545_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_2545_1_12

@[reducible] noncomputable def ec99905_2545_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_21

@[reducible] noncomputable def ec99905_2545_1_30 :
    Nat :=
  ec99905_2545_1_28 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_34 :
    Nat :=
  ec99905_2545_1_24 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_32

@[reducible] noncomputable def ec99905_2545_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_36

@[reducible] noncomputable def ec99905_2545_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_32

@[reducible] noncomputable def ec99905_2545_1_42 :
    Real :=
  ec99905_2545_1_6 ec99905_2545_1_20

@[reducible] noncomputable def ec99905_2545_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_36

@[reducible] noncomputable def ec99905_2545_1_47 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2545_1_30

@[reducible] noncomputable def ec99905_2545_1_48 :
    Nat :=
  ec99905_2545_1_39 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_49 :
    Nat :=
  Nat.mul (nat_lit 200) ec99905_2545_1_34

@[reducible] noncomputable def ec99905_2545_1_51 :
    Nat :=
  ec99905_2545_1_43 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_52 :
    Nat :=
  ec99905_2545_1_41 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_53 :
    Nat :=
  ec99905_2545_1_28 ec99905_2545_1_3

@[reducible] noncomputable def ec99905_2545_1_54 :
    Nat :=
  ec99905_2545_1_40 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_56 :
    Nat :=
  ec99905_2545_1_40 ec99905_2545_1_0

@[reducible] noncomputable def ec99905_2545_1_57 :
    Nat :=
  ec99905_2545_1_43 ec99905_2545_1_0

@[reducible] noncomputable def ec99905_2545_1_58 :
    Nat :=
  ec99905_2545_1_39 ec99905_2545_1_2

@[reducible] noncomputable def ec99905_2545_1_60 :
    Nat :=
  ec99905_2545_1_41 ec99905_2545_1_2

@[reducible] noncomputable def ec99905_2545_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2545_1_48

@[reducible] noncomputable def ec99905_2545_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec99905_2545_1_47

@[reducible] noncomputable def ec99905_2545_1_67 :
    Nat :=
  ec99905_2545_1_39 ec99905_2545_1_16

@[reducible] noncomputable def ec99905_2545_1_68 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2545_1_58

@[reducible] noncomputable def ec99905_2545_1_71 :
    Nat :=
  ec99905_2545_1_40 ec99905_2545_1_22

@[reducible] noncomputable def ec99905_2545_1_79 :
    Nat :=
  Nat.add ec99905_2545_1_49 ec99905_2545_1_53

@[reducible] noncomputable def ec99905_2545_1_85 :
    Nat :=
  Nat.add ec99905_2545_1_57 ec99905_2545_1_51

@[reducible] noncomputable def ec99905_2545_1_86 :
    Nat :=
  Nat.add ec99905_2545_1_54 ec99905_2545_1_57

@[reducible] noncomputable def ec99905_2545_1_90 :
    Nat :=
  Nat.add ec99905_2545_1_60 ec99905_2545_1_52

@[reducible] noncomputable def ec99905_2545_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2545_1_87

@[reducible] noncomputable def ec99905_2545_1_116 :
    Nat :=
  Nat.add ec99905_2545_1_90 ec99905_2545_1_67

@[reducible] noncomputable def ec99905_2545_1_119 :
    Nat :=
  Nat.add ec99905_2545_1_71 ec99905_2545_1_85

@[reducible] noncomputable def ec99905_2545_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124

@[reducible] noncomputable def ec99905_2545_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124

@[reducible] noncomputable def ec99905_2545_1_129 :
    Nat :=
  ec99905_2545_1_127 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_130 :
    Nat :=
  ec99905_2545_1_125 (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_132 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_7

@[reducible] noncomputable def ec99905_2545_1_133 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_7

@[reducible] noncomputable def ec99905_2545_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2545_1_132

@[reducible] noncomputable def ec99905_2545_1_136 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2545_1_133

@[reducible] noncomputable def ec99905_2545_1_137 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_18

@[reducible] noncomputable def ec99905_2545_1_139 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_18

@[reducible] noncomputable def ec99905_2545_1_140 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_2545_1_132

@[reducible] noncomputable def ec99905_2545_1_141 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_37

@[reducible] noncomputable def ec99905_2545_1_143 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_37

@[reducible] noncomputable def ec99905_2545_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1202509)) ec99905_2545_1_135

@[reducible] noncomputable def ec99905_2545_1_148 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_2545_1_141

@[reducible] noncomputable def ec99905_2545_1_149 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_50

@[reducible] noncomputable def ec99905_2545_1_150 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_2545_1_141

@[reducible] noncomputable def ec99905_2545_1_151 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_50

@[reducible] noncomputable def ec99905_2545_1_152 :
    Nat :=
  Nat.add ec99905_2545_1_64 ec99905_2545_1_116

@[reducible] noncomputable def ec99905_2545_1_153 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2545_1_143

@[reducible] noncomputable def ec99905_2545_1_158 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_59

@[reducible] noncomputable def ec99905_2545_1_159 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_59

@[reducible] noncomputable def ec99905_2545_1_160 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_70

@[reducible] noncomputable def ec99905_2545_1_161 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_70

@[reducible] noncomputable def ec99905_2545_1_162 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_2545_1_159

@[reducible] noncomputable def ec99905_2545_1_163 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_72

@[reducible] noncomputable def ec99905_2545_1_164 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_72

@[reducible] noncomputable def ec99905_2545_1_165 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_75

@[reducible] noncomputable def ec99905_2545_1_166 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_2545_1_164

@[reducible] noncomputable def ec99905_2545_1_167 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_75

@[reducible] noncomputable def ec99905_2545_1_168 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_2545_1_163

@[reducible] noncomputable def ec99905_2545_1_169 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_78

@[reducible] noncomputable def ec99905_2545_1_170 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_78

@[reducible] noncomputable def ec99905_2545_1_172 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_89

@[reducible] noncomputable def ec99905_2545_1_173 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_89

@[reducible] noncomputable def ec99905_2545_1_175 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_95

@[reducible] noncomputable def ec99905_2545_1_176 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_95

@[reducible] noncomputable def ec99905_2545_1_177 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_99

@[reducible] noncomputable def ec99905_2545_1_178 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_99

@[reducible] noncomputable def ec99905_2545_1_179 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_104

@[reducible] noncomputable def ec99905_2545_1_180 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_104

@[reducible] noncomputable def ec99905_2545_1_181 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_106

@[reducible] noncomputable def ec99905_2545_1_182 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_106

@[reducible] noncomputable def ec99905_2545_1_184 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_110

@[reducible] noncomputable def ec99905_2545_1_185 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_110

@[reducible] noncomputable def ec99905_2545_1_186 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_2545_1_185

@[reducible] noncomputable def ec99905_2545_1_187 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_115

@[reducible] noncomputable def ec99905_2545_1_188 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_115

@[reducible] noncomputable def ec99905_2545_1_189 :
    Nat :=
  ec99905_2545_1_127 ec99905_2545_1_118

@[reducible] noncomputable def ec99905_2545_1_190 :
    Nat :=
  ec99905_2545_1_125 ec99905_2545_1_118

@[reducible] noncomputable def ec99905_2545_1_192 :
    Nat :=
  Nat.add ec99905_2545_1_153 ec99905_2545_1_140

@[reducible] noncomputable def ec99905_2545_1_193 :
    Nat :=
  Nat.add ec99905_2545_1_139 ec99905_2545_1_151

@[reducible] noncomputable def ec99905_2545_1_194 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1106)) ec99905_2545_1_192

@[reducible] noncomputable def ec99905_2545_1_195 :
    Nat :=
  Nat.add ec99905_2545_1_158 ec99905_2545_1_141

@[reducible] noncomputable def ec99905_2545_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec99905_2545_1_195

@[reducible] noncomputable def ec99905_2545_1_200 :
    Nat :=
  Nat.add ec99905_2545_1_162 ec99905_2545_1_161

@[reducible] noncomputable def ec99905_2545_1_201 :
    Nat :=
  Nat.add ec99905_2545_1_166 ec99905_2545_1_150

@[reducible] noncomputable def ec99905_2545_1_209 :
    Nat :=
  Nat.add ec99905_2545_1_170 ec99905_2545_1_148

@[reducible] noncomputable def ec99905_2545_1_213 :
    Nat :=
  Nat.add ec99905_2545_1_136 ec99905_2545_1_175

@[reducible] noncomputable def ec99905_2545_1_214 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec99905_2545_1_201

@[reducible] noncomputable def ec99905_2545_1_217 :
    Nat :=
  Nat.add ec99905_2545_1_181 ec99905_2545_1_129

@[reducible] noncomputable def ec99905_2545_1_218 :
    Nat :=
  Nat.add ec99905_2545_1_160 ec99905_2545_1_168

@[reducible] noncomputable def ec99905_2545_1_219 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_213

@[reducible] noncomputable def ec99905_2545_1_220 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_218

@[reducible] noncomputable def ec99905_2545_1_221 :
    Nat :=
  Nat.add ec99905_2545_1_137 ec99905_2545_1_184

@[reducible] noncomputable def ec99905_2545_1_222 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_221

@[reducible] noncomputable def ec99905_2545_1_223 :
    Nat :=
  Nat.add ec99905_2545_1_177 ec99905_2545_1_167

@[reducible] noncomputable def ec99905_2545_1_225 :
    Nat :=
  Nat.add ec99905_2545_1_176 ec99905_2545_1_173

@[reducible] noncomputable def ec99905_2545_1_226 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_223

@[reducible] noncomputable def ec99905_2545_1_227 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_225

@[reducible] noncomputable def ec99905_2545_1_228 :
    Nat :=
  Nat.add ec99905_2545_1_169 ec99905_2545_1_187

@[reducible] noncomputable def ec99905_2545_1_229 :
    Nat :=
  Nat.add ec99905_2545_1_172 ec99905_2545_1_184

@[reducible] noncomputable def ec99905_2545_1_230 :
    Nat :=
  Nat.add ec99905_2545_1_130 ec99905_2545_1_193

@[reducible] noncomputable def ec99905_2545_1_231 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_228

@[reducible] noncomputable def ec99905_2545_1_232 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_229

@[reducible] noncomputable def ec99905_2545_1_233 :
    Nat :=
  Nat.add ec99905_2545_1_180 ec99905_2545_1_182

@[reducible] noncomputable def ec99905_2545_1_234 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_230

@[reducible] noncomputable def ec99905_2545_1_236 :
    Nat :=
  Nat.add ec99905_2545_1_186 ec99905_2545_1_179

@[reducible] noncomputable def ec99905_2545_1_238 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_236

@[reducible] noncomputable def ec99905_2545_1_239 :
    Nat :=
  Nat.add ec99905_2545_1_188 ec99905_2545_1_189

@[reducible] noncomputable def ec99905_2545_1_240 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_239

@[reducible] noncomputable def ec99905_2545_1_241 :
    Nat :=
  Nat.add ec99905_2545_1_149 ec99905_2545_1_200

@[reducible] noncomputable def ec99905_2545_1_242 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_241

@[reducible] noncomputable def ec99905_2545_1_244 :
    Nat :=
  Nat.add ec99905_2545_1_165 ec99905_2545_1_209

@[reducible] noncomputable def ec99905_2545_1_246 :
    Nat :=
  Nat.add ec99905_2545_1_222 ec99905_2545_1_144

@[reducible] noncomputable def ec99905_2545_1_247 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_244

@[reducible] noncomputable def ec99905_2545_1_248 :
    Nat :=
  Nat.add ec99905_2545_1_190 ec99905_2545_1_217

@[reducible] noncomputable def ec99905_2545_1_249 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_248

@[reducible] noncomputable def ec99905_2545_1_250 :
    Nat :=
  Nat.add ec99905_2545_1_233 ec99905_2545_1_178

@[reducible] noncomputable def ec99905_2545_1_251 :
    Nat :=
  ec99905_2545_1_1 ec99905_2545_1_250

@[reducible] noncomputable def ec99905_2545_1_252 :
    Nat :=
  Nat.add ec99905_2545_1_198 ec99905_2545_1_220

@[reducible] noncomputable def ec99905_2545_1_253 :
    Nat :=
  Nat.add ec99905_2545_1_194 ec99905_2545_1_227

@[reducible] noncomputable def ec99905_2545_1_255 :
    Nat :=
  Nat.add ec99905_2545_1_214 ec99905_2545_1_232

@[reducible] noncomputable def ec99905_2545_1_256 :
    Nat :=
  Nat.add ec99905_2545_1_219 ec99905_2545_1_238

@[reducible] noncomputable def ec99905_2545_1_258 :
    Nat :=
  Nat.add ec99905_2545_1_226 ec99905_2545_1_247

@[reducible] noncomputable def ec99905_2545_1_259 :
    Nat :=
  Nat.add ec99905_2545_1_240 ec99905_2545_1_242

@[reducible] noncomputable def ec99905_2545_1_262 :
    Nat :=
  Nat.add ec99905_2545_1_249 ec99905_2545_1_234

@[reducible] noncomputable def ec99905_2545_1_265 :
    Nat :=
  Nat.add ec99905_2545_1_246 ec99905_2545_1_253

@[reducible] noncomputable def ec99905_2545_1_267 :
    Nat :=
  Nat.add ec99905_2545_1_231 ec99905_2545_1_259

@[reducible] noncomputable def ec99905_2545_1_268 :
    Nat :=
  Nat.add ec99905_2545_1_252 ec99905_2545_1_255

@[reducible] noncomputable def ec99905_2545_1_273 :
    Nat :=
  Nat.add ec99905_2545_1_251 ec99905_2545_1_258

@[reducible] noncomputable def ec99905_2545_1_277 :
    Nat :=
  Nat.add ec99905_2545_1_256 ec99905_2545_1_267

@[reducible] noncomputable def ec99905_2545_1_293 :
    Nat :=
  Nat.add ec99905_2545_1_262 ec99905_2545_1_273

@[reducible] noncomputable def ec99905_2545_1_295 :
    Nat :=
  Nat.add ec99905_2545_1_265 ec99905_2545_1_277

@[reducible] noncomputable def ec99905_2545_1_296 :
    Nat :=
  Nat.add ec99905_2545_1_268 ec99905_2545_1_293

@[reducible] noncomputable def ec99905_2639_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_39

@[reducible] noncomputable def ec99905_2639_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_34

@[reducible] noncomputable def ec99905_2639_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_38

@[reducible] noncomputable def ec99905_2639_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_39

@[reducible] noncomputable def ec99905_2639_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_34

@[reducible] noncomputable def ec99905_2639_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_37

@[reducible] noncomputable def ec99905_2639_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2639_1_24

@[reducible] noncomputable def ec99905_2639_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2639_1_28

@[reducible] noncomputable def ec99905_2639_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_37

@[reducible] noncomputable def ec99905_2639_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_38

@[reducible] noncomputable def ec99905_2639_1_63 :
    Nat :=
  ec99905_2639_1_48 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_64 :
    Nat :=
  ec99905_2639_1_46 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_67 :
    Nat :=
  ec99905_2639_1_58 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_68 :
    Nat :=
  ec99905_2639_1_54 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_69 :
    Nat :=
  ec99905_2639_1_57 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_71 :
    Nat :=
  ec99905_2639_1_47 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_73 :
    Nat :=
  ec99905_2639_1_51 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_78 :
    Nat :=
  ec99905_2639_1_50 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_65

@[reducible] noncomputable def ec99905_2639_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_61

@[reducible] noncomputable def ec99905_2639_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2993) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_81

@[reducible] noncomputable def ec99905_2639_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_80

@[reducible] noncomputable def ec99905_2639_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 92831744) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_79

@[reducible] noncomputable def ec99905_2639_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_65

@[reducible] noncomputable def ec99905_2639_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_61

@[reducible] noncomputable def ec99905_2639_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_72

@[reducible] noncomputable def ec99905_2639_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_79

@[reducible] noncomputable def ec99905_2639_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_80

@[reducible] noncomputable def ec99905_2639_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_81

@[reducible] noncomputable def ec99905_2639_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_72

@[reducible] noncomputable def ec99905_2639_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6083815931904) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_107 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2639_1_63

@[reducible] noncomputable def ec99905_2639_1_111 :
    Nat :=
  ec99905_2639_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_113 :
    Nat :=
  ec99905_2639_1_89 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_114 :
    Nat :=
  ec99905_2639_1_47 ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_115 :
    Nat :=
  ec99905_2639_1_102 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_116 :
    Nat :=
  ec99905_2639_1_54 ec99905_2639_1_10

@[reducible] noncomputable def ec99905_2639_1_118 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_2639_1_78

@[reducible] noncomputable def ec99905_2639_1_120 :
    Nat :=
  ec99905_2639_1_103 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_121 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2639_1_69

@[reducible] noncomputable def ec99905_2639_1_122 :
    Nat :=
  ec99905_2639_1_48 ec99905_2639_1_2

@[reducible] noncomputable def ec99905_2639_1_123 :
    Nat :=
  ec99905_2639_1_46 ec99905_2639_1_23

@[reducible] noncomputable def ec99905_2639_1_124 :
    Nat :=
  ec99905_2639_1_101 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_125 :
    Nat :=
  ec99905_2639_1_90 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_126 :
    Nat :=
  ec99905_2639_1_51 ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_127 :
    Nat :=
  Nat.mul (nat_lit 6083815931904) ec99905_2639_1_67

@[reducible] noncomputable def ec99905_2639_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2639_1_104

@[reducible] noncomputable def ec99905_2639_1_129 :
    Nat :=
  ec99905_2639_1_95 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_130 :
    Nat :=
  ec99905_2639_1_94 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_133 :
    Nat :=
  ec99905_2639_1_84 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_134 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2639_1_71

@[reducible] noncomputable def ec99905_2639_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2639_1_68

@[reducible] noncomputable def ec99905_2639_1_136 :
    Nat :=
  ec99905_2639_1_50 ec99905_2639_1_23

@[reducible] noncomputable def ec99905_2639_1_138 :
    Nat :=
  ec99905_2639_1_96 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_139 :
    Nat :=
  ec99905_2639_1_83 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_140 :
    Nat :=
  ec99905_2639_1_93 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_132

@[reducible] noncomputable def ec99905_2639_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_132

@[reducible] noncomputable def ec99905_2639_1_147 :
    Nat :=
  ec99905_2639_1_143 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_149 :
    Nat :=
  ec99905_2639_1_89 ec99905_2639_1_19

@[reducible] noncomputable def ec99905_2639_1_150 :
    Nat :=
  ec99905_2639_1_83 ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_151 :
    Nat :=
  ec99905_2639_1_96 ec99905_2639_1_16

@[reducible] noncomputable def ec99905_2639_1_152 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2639_1_139

@[reducible] noncomputable def ec99905_2639_1_154 :
    Nat :=
  Nat.mul (nat_lit 2993) ec99905_2639_1_124

@[reducible] noncomputable def ec99905_2639_1_155 :
    Nat :=
  ec99905_2639_1_95 ec99905_2639_1_3

@[reducible] noncomputable def ec99905_2639_1_156 :
    Nat :=
  ec99905_2639_1_103 ec99905_2639_1_16

@[reducible] noncomputable def ec99905_2639_1_157 :
    Nat :=
  ec99905_2639_1_97 ec99905_2639_1_11

@[reducible] noncomputable def ec99905_2639_1_158 :
    Nat :=
  ec99905_2639_1_93 ec99905_2639_1_11

@[reducible] noncomputable def ec99905_2639_1_159 :
    Nat :=
  ec99905_2639_1_144 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_161 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2639_1_115

@[reducible] noncomputable def ec99905_2639_1_162 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_2639_1_140

@[reducible] noncomputable def ec99905_2639_1_163 :
    Nat :=
  ec99905_2639_1_90 ec99905_2639_1_7

@[reducible] noncomputable def ec99905_2639_1_167 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2639_1_130

@[reducible] noncomputable def ec99905_2639_1_168 :
    Nat :=
  ec99905_2639_1_94 ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_171 :
    Nat :=
  Nat.mul (nat_lit 6083815931904) ec99905_2639_1_133

@[reducible] noncomputable def ec99905_2639_1_173 :
    Nat :=
  ec99905_2639_1_84 ec99905_2639_1_3

@[reducible] noncomputable def ec99905_2639_1_174 :
    Nat :=
  ec99905_2639_1_102 ec99905_2639_1_19

@[reducible] noncomputable def ec99905_2639_1_175 :
    Nat :=
  Nat.mul (nat_lit 92831744) ec99905_2639_1_111

@[reducible] noncomputable def ec99905_2639_1_176 :
    Nat :=
  Nat.mul (nat_lit 92831744) ec99905_2639_1_120

@[reducible] noncomputable def ec99905_2639_1_177 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2639_1_123

@[reducible] noncomputable def ec99905_2639_1_180 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_2639_1_125

@[reducible] noncomputable def ec99905_2639_1_181 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_2639_1_114

@[reducible] noncomputable def ec99905_2639_1_182 :
    Nat :=
  ec99905_2639_1_101 ec99905_2639_1_7

@[reducible] noncomputable def ec99905_2639_1_185 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_2639_1_122

@[reducible] noncomputable def ec99905_2639_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec99905_2639_1_135

@[reducible] noncomputable def ec99905_2639_1_187 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6083815931898)) ec99905_2639_1_107

@[reducible] noncomputable def ec99905_2639_1_188 :
    Nat :=
  ec99905_2639_1_93 ec99905_2639_1_41

@[reducible] noncomputable def ec99905_2639_1_189 :
    Nat :=
  ec99905_2639_1_83 ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_190 :
    Nat :=
  ec99905_2639_1_89 ec99905_2639_1_30

@[reducible] noncomputable def ec99905_2639_1_191 :
    Nat :=
  ec99905_2639_1_84 ec99905_2639_1_33

@[reducible] noncomputable def ec99905_2639_1_192 :
    Nat :=
  ec99905_2639_1_90 ec99905_2639_1_44

@[reducible] noncomputable def ec99905_2639_1_193 :
    Nat :=
  ec99905_2639_1_96 ec99905_2639_1_29

@[reducible] noncomputable def ec99905_2639_1_194 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_2639_1_159

@[reducible] noncomputable def ec99905_2639_1_195 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_2639_1_174

@[reducible] noncomputable def ec99905_2639_1_197 :
    Nat :=
  Nat.mul (nat_lit 300) ec99905_2639_1_147

@[reducible] noncomputable def ec99905_2639_1_198 :
    Nat :=
  ec99905_2639_1_103 ec99905_2639_1_29

@[reducible] noncomputable def ec99905_2639_1_199 :
    Nat :=
  ec99905_2639_1_94 ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_200 :
    Nat :=
  ec99905_2639_1_101 ec99905_2639_1_44

@[reducible] noncomputable def ec99905_2639_1_201 :
    Nat :=
  ec99905_2639_1_144 ec99905_2639_1_21

@[reducible] noncomputable def ec99905_2639_1_203 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_2639_1_155

@[reducible] noncomputable def ec99905_2639_1_204 :
    Nat :=
  ec99905_2639_1_143 ec99905_2639_1_21

@[reducible] noncomputable def ec99905_2639_1_205 :
    Nat :=
  ec99905_2639_1_97 ec99905_2639_1_41

@[reducible] noncomputable def ec99905_2639_1_206 :
    Nat :=
  ec99905_2639_1_95 ec99905_2639_1_33

@[reducible] noncomputable def ec99905_2639_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_202

@[reducible] noncomputable def ec99905_2639_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_202

@[reducible] noncomputable def ec99905_2639_1_209 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2639_1_189

@[reducible] noncomputable def ec99905_2639_1_210 :
    Nat :=
  ec99905_2639_1_208 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_211 :
    Nat :=
  ec99905_2639_1_207 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_212 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_2639_1_188

@[reducible] noncomputable def ec99905_2639_1_213 :
    Nat :=
  ec99905_2639_1_144 ec99905_2639_1_35

@[reducible] noncomputable def ec99905_2639_1_214 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_2639_1_205

@[reducible] noncomputable def ec99905_2639_1_215 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2639_1_201

@[reducible] noncomputable def ec99905_2639_1_218 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_2639_1_200

@[reducible] noncomputable def ec99905_2639_1_219 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_2639_1_193

@[reducible] noncomputable def ec99905_2639_1_220 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_2639_1_192

@[reducible] noncomputable def ec99905_2639_1_221 :
    Nat :=
  ec99905_2639_1_143 ec99905_2639_1_35

@[reducible] noncomputable def ec99905_2639_1_224 :
    Nat :=
  ec99905_2639_1_208 ec99905_2639_1_22

@[reducible] noncomputable def ec99905_2639_1_225 :
    Nat :=
  ec99905_2639_1_144 ec99905_2639_1_77

@[reducible] noncomputable def ec99905_2639_1_226 :
    Nat :=
  ec99905_2639_1_207 ec99905_2639_1_22

@[reducible] noncomputable def ec99905_2639_1_227 :
    Nat :=
  ec99905_2639_1_143 ec99905_2639_1_77

@[reducible] noncomputable def ec99905_2639_1_233 :
    Nat :=
  Nat.add ec99905_2639_1_73 ec99905_2639_1_181

@[reducible] noncomputable def ec99905_2639_1_234 :
    Nat :=
  ec99905_2639_1_208 ec99905_2639_1_31

@[reducible] noncomputable def ec99905_2639_1_237 :
    Nat :=
  Nat.add ec99905_2639_1_121 ec99905_2639_1_116

@[reducible] noncomputable def ec99905_2639_1_249 :
    Nat :=
  Nat.add ec99905_2639_1_127 ec99905_2639_1_185

@[reducible] noncomputable def ec99905_2639_1_250 :
    Nat :=
  ec99905_2639_1_207 ec99905_2639_1_75

@[reducible] noncomputable def ec99905_2639_1_254 :
    Nat :=
  ec99905_2639_1_208 ec99905_2639_1_75

@[reducible] noncomputable def ec99905_2639_1_259 :
    Nat :=
  Nat.add ec99905_2639_1_163 ec99905_2639_1_180

@[reducible] noncomputable def ec99905_2639_1_260 :
    Nat :=
  ec99905_2639_1_207 ec99905_2639_1_137

@[reducible] noncomputable def ec99905_2639_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2639_1_252

@[reducible] noncomputable def ec99905_2639_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2639_1_252

@[reducible] noncomputable def ec99905_2639_1_264 :
    Nat :=
  Nat.add ec99905_2639_1_158 ec99905_2639_1_162

@[reducible] noncomputable def ec99905_2639_1_266 :
    Nat :=
  ec99905_2639_1_208 ec99905_2639_1_137

@[reducible] noncomputable def ec99905_2639_1_267 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2639_1_252

@[reducible] noncomputable def ec99905_2639_1_268 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_2639_1_250

@[reducible] noncomputable def ec99905_2639_1_269 :
    Nat :=
  Nat.add ec99905_2639_1_161 ec99905_2639_1_149

@[reducible] noncomputable def ec99905_2639_1_272 :
    Nat :=
  Nat.add ec99905_2639_1_198 ec99905_2639_1_151

@[reducible] noncomputable def ec99905_2639_1_273 :
    Nat :=
  Nat.add ec99905_2639_1_150 ec99905_2639_1_199

@[reducible] noncomputable def ec99905_2639_1_274 :
    Nat :=
  ec99905_2639_1_207 ec99905_2639_1_169

@[reducible] noncomputable def ec99905_2639_1_275 :
    Nat :=
  Nat.add ec99905_2639_1_173 ec99905_2639_1_206

@[reducible] noncomputable def ec99905_2639_1_278 :
    Nat :=
  Nat.add ec99905_2639_1_171 ec99905_2639_1_203

@[reducible] noncomputable def ec99905_2639_1_280 :
    Nat :=
  Nat.add ec99905_2639_1_199 ec99905_2639_1_168

@[reducible] noncomputable def ec99905_2639_1_281 :
    Nat :=
  ec99905_2639_1_208 ec99905_2639_1_169

@[reducible] noncomputable def ec99905_2639_1_282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99905_2639_1_269

@[reducible] noncomputable def ec99905_2639_1_283 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_279

@[reducible] noncomputable def ec99905_2639_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279

@[reducible] noncomputable def ec99905_2639_1_285 :
    Nat :=
  Nat.add ec99905_2639_1_175 ec99905_2639_1_212

@[reducible] noncomputable def ec99905_2639_1_286 :
    Nat :=
  ec99905_2639_1_283 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_287 :
    Nat :=
  Nat.add ec99905_2639_1_154 ec99905_2639_1_220

@[reducible] noncomputable def ec99905_2639_1_288 :
    Nat :=
  Nat.add ec99905_2639_1_195 ec99905_2639_1_190

@[reducible] noncomputable def ec99905_2639_1_289 :
    Nat :=
  Nat.add ec99905_2639_1_176 ec99905_2639_1_219

@[reducible] noncomputable def ec99905_2639_1_290 :
    Nat :=
  ec99905_2639_1_284 (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_291 :
    Nat :=
  Nat.add ec99905_2639_1_209 ec99905_2639_1_167

@[reducible] noncomputable def ec99905_2639_1_293 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_2639_1_274

@[reducible] noncomputable def ec99905_2639_1_295 :
    Nat :=
  ec99905_2639_1_9 ec99905_2639_1_272

@[reducible] noncomputable def ec99905_2639_1_296 :
    Nat :=
  ec99905_2639_1_13 ec99905_2639_1_273

@[reducible] noncomputable def ec99905_2639_1_297 :
    Nat :=
  ec99905_2639_1_9 ec99905_2639_1_275

@[reducible] noncomputable def ec99905_2639_1_298 :
    Nat → Nat :=
  Nat.add ec99905_2639_1_291

@[reducible] noncomputable def ec99905_2639_1_299 :
    Nat :=
  ec99905_2639_1_13 ec99905_2639_1_280

@[reducible] noncomputable def ec99905_2639_1_301 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_0

@[reducible] noncomputable def ec99905_2639_1_302 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_2639_1_290

@[reducible] noncomputable def ec99905_2639_1_303 :
    Nat :=
  Nat.add ec99905_2639_1_197 ec99905_2639_1_213

@[reducible] noncomputable def ec99905_2639_1_304 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2639_1_286

@[reducible] noncomputable def ec99905_2639_1_305 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_2639_1_290

@[reducible] noncomputable def ec99905_2639_1_306 :
    Nat :=
  Nat.add ec99905_2639_1_221 ec99905_2639_1_204

@[reducible] noncomputable def ec99905_2639_1_307 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_0

@[reducible] noncomputable def ec99905_2639_1_308 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_2639_1_290

@[reducible] noncomputable def ec99905_2639_1_309 :
    Nat :=
  Nat.add ec99905_2639_1_134 ec99905_2639_1_233

@[reducible] noncomputable def ec99905_2639_1_310 :
    Nat :=
  Nat.add ec99905_2639_1_194 ec99905_2639_1_215

@[reducible] noncomputable def ec99905_2639_1_311 :
    Nat :=
  ec99905_2639_1_6 ec99905_2639_1_285

@[reducible] noncomputable def ec99905_2639_1_312 :
    Nat :=
  ec99905_2639_1_6 ec99905_2639_1_287

@[reducible] noncomputable def ec99905_2639_1_313 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_45

@[reducible] noncomputable def ec99905_2639_1_315 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_2639_1_301

@[reducible] noncomputable def ec99905_2639_1_317 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_45

@[reducible] noncomputable def ec99905_2639_1_318 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 297350459)) ec99905_2639_1_305

@[reducible] noncomputable def ec99905_2639_1_319 :
    Nat :=
  ec99905_2639_1_13 ec99905_2639_1_303

@[reducible] noncomputable def ec99905_2639_1_320 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_70

@[reducible] noncomputable def ec99905_2639_1_321 :
    Nat :=
  Nat.add ec99905_2639_1_210 ec99905_2639_1_226

@[reducible] noncomputable def ec99905_2639_1_322 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_2639_1_317

@[reducible] noncomputable def ec99905_2639_1_323 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_70

@[reducible] noncomputable def ec99905_2639_1_324 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_2639_1_313

@[reducible] noncomputable def ec99905_2639_1_325 :
    Nat :=
  Nat.mul (nat_lit 406) ec99905_2639_1_317

@[reducible] noncomputable def ec99905_2639_1_326 :
    Nat → Nat :=
  Nat.add ec99905_2639_1_323

@[reducible] noncomputable def ec99905_2639_1_328 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_2639_1_320

@[reducible] noncomputable def ec99905_2639_1_329 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_131

@[reducible] noncomputable def ec99905_2639_1_330 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_131

@[reducible] noncomputable def ec99905_2639_1_331 :
    Nat :=
  ec99905_2639_1_12 ec99905_2639_1_321

@[reducible] noncomputable def ec99905_2639_1_333 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_153

@[reducible] noncomputable def ec99905_2639_1_334 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_153

@[reducible] noncomputable def ec99905_2639_1_337 :
    Nat :=
  Nat.add ec99905_2639_1_266 ec99905_2639_1_211

@[reducible] noncomputable def ec99905_2639_1_338 :
    Nat :=
  Nat.add ec99905_2639_1_218 ec99905_2639_1_259

@[reducible] noncomputable def ec99905_2639_1_339 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_196

@[reducible] noncomputable def ec99905_2639_1_340 :
    Nat :=
  Nat.add ec99905_2639_1_214 ec99905_2639_1_264

@[reducible] noncomputable def ec99905_2639_1_341 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_196

@[reducible] noncomputable def ec99905_2639_1_351 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_217

@[reducible] noncomputable def ec99905_2639_1_352 :
    Nat :=
  Nat.add ec99905_2639_1_224 ec99905_2639_1_268

@[reducible] noncomputable def ec99905_2639_1_353 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_217

@[reducible] noncomputable def ec99905_2639_1_356 :
    Nat :=
  ec99905_2639_1_9 ec99905_2639_1_340

@[reducible] noncomputable def ec99905_2639_1_358 :
    Nat :=
  ec99905_2639_1_13 ec99905_2639_1_338

@[reducible] noncomputable def ec99905_2639_1_360 :
    Nat :=
  ec99905_2639_1_12 ec99905_2639_1_337

@[reducible] noncomputable def ec99905_2639_1_361 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_228

@[reducible] noncomputable def ec99905_2639_1_362 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_228

@[reducible] noncomputable def ec99905_2639_1_364 :
    Nat :=
  ec99905_2639_1_12 ec99905_2639_1_352

@[reducible] noncomputable def ec99905_2639_1_368 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_2639_1_361

@[reducible] noncomputable def ec99905_2639_1_370 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_236

@[reducible] noncomputable def ec99905_2639_1_373 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_236

@[reducible] noncomputable def ec99905_2639_1_374 :
    Nat :=
  Nat.add ec99905_2639_1_306 ec99905_2639_1_225

@[reducible] noncomputable def ec99905_2639_1_375 :
    Nat :=
  Nat.add ec99905_2639_1_234 ec99905_2639_1_293

@[reducible] noncomputable def ec99905_2639_1_376 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_248

@[reducible] noncomputable def ec99905_2639_1_377 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_248

@[reducible] noncomputable def ec99905_2639_1_380 :
    Nat :=
  ec99905_2639_1_283 ec99905_2639_1_270

@[reducible] noncomputable def ec99905_2639_1_381 :
    Nat :=
  ec99905_2639_1_284 ec99905_2639_1_270

@[reducible] noncomputable def ec99905_2639_1_382 :
    Nat :=
  Nat.add ec99905_2639_1_281 ec99905_2639_1_260

@[reducible] noncomputable def ec99905_2639_1_383 :
    Nat :=
  ec99905_2639_1_13 ec99905_2639_1_374

@[reducible] noncomputable def ec99905_2639_1_389 :
    Nat :=
  ec99905_2639_1_12 ec99905_2639_1_382

@[reducible] noncomputable def ec99905_2639_1_416 :
    Nat :=
  ec99905_2639_1_326 ec99905_2639_1_302

@[reducible] noncomputable def ec99905_2639_1_417 :
    Nat :=
  ec99905_2639_1_326 ec99905_2639_1_307

@[reducible] noncomputable def ec99905_2639_1_418 :
    Nat :=
  Nat.add ec99905_2639_1_324 ec99905_2639_1_308

@[reducible] noncomputable def ec99905_2639_1_421 :
    Nat :=
  Nat.add ec99905_2639_1_315 ec99905_2639_1_325

@[reducible] noncomputable def ec99905_2639_1_428 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58751)) ec99905_2639_1_418

@[reducible] noncomputable def ec99905_2639_1_429 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6399)) ec99905_2639_1_421

@[reducible] noncomputable def ec99905_2639_1_439 :
    Nat :=
  Nat.add ec99905_2639_1_328 ec99905_2639_1_333

@[reducible] noncomputable def ec99905_2639_1_440 :
    Nat :=
  Nat.add ec99905_2639_1_341 ec99905_2639_1_322

@[reducible] noncomputable def ec99905_2639_1_442 :
    Nat :=
  Nat.add ec99905_2639_1_304 ec99905_2639_1_373

@[reducible] noncomputable def ec99905_2639_1_443 :
    Nat :=
  Nat.add ec99905_2639_1_353 ec99905_2639_1_323

@[reducible] noncomputable def ec99905_2639_1_444 :
    Nat :=
  ec99905_2639_1_1 ec99905_2639_1_439

@[reducible] noncomputable def ec99905_2639_1_445 :
    Nat :=
  ec99905_2639_1_4 ec99905_2639_1_443

@[reducible] noncomputable def ec99905_2639_1_446 :
    Nat :=
  ec99905_2639_1_4 ec99905_2639_1_442

@[reducible] noncomputable def ec99905_2639_1_447 :
    Nat :=
  Nat.add ec99905_2639_1_330 ec99905_2639_1_362

@[reducible] noncomputable def ec99905_2639_1_448 :
    Nat :=
  Nat.add ec99905_2639_1_310 ec99905_2639_1_383

@[reducible] noncomputable def ec99905_2639_1_450 :
    Nat :=
  Nat.add ec99905_2639_1_329 ec99905_2639_1_376

@[reducible] noncomputable def ec99905_2639_1_452 :
    Nat :=
  ec99905_2639_1_1 ec99905_2639_1_450

@[reducible] noncomputable def ec99905_2639_1_454 :
    Nat :=
  Nat.add ec99905_2639_1_370 ec99905_2639_1_351

@[reducible] noncomputable def ec99905_2639_1_455 :
    Nat :=
  Nat.add ec99905_2639_1_364 ec99905_2639_1_360

@[reducible] noncomputable def ec99905_2639_1_456 :
    Nat :=
  Nat.add ec99905_2639_1_389 ec99905_2639_1_331

@[reducible] noncomputable def ec99905_2639_1_457 :
    Nat :=
  ec99905_2639_1_4 ec99905_2639_1_454

@[reducible] noncomputable def ec99905_2639_1_462 :
    Nat :=
  Nat.add ec99905_2639_1_377 ec99905_2639_1_381

@[reducible] noncomputable def ec99905_2639_1_463 :
    Nat :=
  Nat.add ec99905_2639_1_318 ec99905_2639_1_428

@[reducible] noncomputable def ec99905_2639_1_464 :
    Nat :=
  ec99905_2639_1_1 ec99905_2639_1_462

@[reducible] noncomputable def ec99905_2639_1_465 :
    Nat :=
  Nat.add ec99905_2639_1_368 ec99905_2639_1_416

@[reducible] noncomputable def ec99905_2639_1_467 :
    Nat :=
  Nat.add ec99905_2639_1_334 ec99905_2639_1_440

@[reducible] noncomputable def ec99905_2639_1_468 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec99905_2639_1_465

@[reducible] noncomputable def ec99905_2639_1_469 :
    Nat :=
  Nat.add ec99905_2639_1_380 ec99905_2639_1_417

@[reducible] noncomputable def ec99905_2639_1_471 :
    Nat :=
  ec99905_2639_1_1 ec99905_2639_1_467

@[reducible] noncomputable def ec99905_2639_1_473 :
    Nat :=
  ec99905_2639_1_1 ec99905_2639_1_469

@[reducible] noncomputable def ec99905_2639_1_476 :
    Nat :=
  Nat.add ec99905_2639_1_339 ec99905_2639_1_447

@[reducible] noncomputable def ec99905_2639_1_482 :
    Nat :=
  ec99905_2639_1_1 ec99905_2639_1_476

@[reducible] noncomputable def ec99905_2639_1_500 :
    Nat :=
  Nat.add ec99905_2639_1_375 ec99905_2639_1_455

@[reducible] noncomputable def ec99905_2639_1_534 :
    Nat :=
  Nat.add ec99905_2639_1_429 ec99905_2639_1_463

@[reducible] noncomputable def ec99905_2639_1_536 :
    Nat :=
  Nat.add ec99905_2639_1_464 ec99905_2639_1_446

@[reducible] noncomputable def ec99905_2639_1_538 :
    Nat :=
  Nat.add ec99905_2639_1_445 ec99905_2639_1_468

@[reducible] noncomputable def ec99905_2639_1_540 :
    Nat :=
  Nat.add ec99905_2639_1_473 ec99905_2639_1_452

@[reducible] noncomputable def ec99905_2639_1_546 :
    Nat :=
  Nat.add ec99905_2639_1_482 ec99905_2639_1_471

@[reducible] noncomputable def ec99905_2639_1_550 :
    Nat :=
  Nat.add ec99905_2639_1_444 ec99905_2639_1_538

@[reducible] noncomputable def ec99905_2639_1_551 :
    Nat :=
  Nat.add ec99905_2639_1_457 ec99905_2639_1_536

@[reducible] noncomputable def ec99905_2639_1_588 :
    Nat :=
  Nat.add ec99905_2639_1_534 ec99905_2639_1_551

@[reducible] noncomputable def ec99905_2639_1_589 :
    Nat :=
  Nat.add ec99905_2639_1_540 ec99905_2639_1_546

@[reducible] noncomputable def ec99905_2639_1_596 :
    Nat :=
  Nat.add ec99905_2639_1_550 ec99905_2639_1_589

@[reducible] noncomputable def ec99905_3645_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_43

@[reducible] noncomputable def ec99905_3645_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_37

@[reducible] noncomputable def ec99905_3645_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_52

@[reducible] noncomputable def ec99905_3645_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_37

@[reducible] noncomputable def ec99905_3645_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_52

@[reducible] noncomputable def ec99905_3645_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_43

@[reducible] noncomputable def ec99905_3645_1_67 :
    Nat :=
  ec99905_3645_1_64 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_74 :
    Nat :=
  ec99905_3645_1_56 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_75 :
    Nat :=
  ec99905_3645_1_59 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_81 :
    Nat :=
  ec99905_3645_1_54 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_85 :
    Nat :=
  ec99905_3645_1_65 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_86 :
    Nat :=
  ec99905_3645_1_57 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_89 :
    Nat :=
  ec99905_3645_1_60 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80

@[reducible] noncomputable def ec99905_3645_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_68

@[reducible] noncomputable def ec99905_3645_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_90

@[reducible] noncomputable def ec99905_3645_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88

@[reducible] noncomputable def ec99905_3645_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_90

@[reducible] noncomputable def ec99905_3645_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5505024) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_72

@[reducible] noncomputable def ec99905_3645_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71

@[reducible] noncomputable def ec99905_3645_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27525120) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_108 :
    Real :=
  ec99905_3645_1_19 ec99905_3645_1_30

@[reducible] noncomputable def ec99905_3645_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_72

@[reducible] noncomputable def ec99905_3645_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1803885215744) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71

@[reducible] noncomputable def ec99905_3645_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_68

@[reducible] noncomputable def ec99905_3645_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88

@[reducible] noncomputable def ec99905_3645_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80

@[reducible] noncomputable def ec99905_3645_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_121 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_74

@[reducible] noncomputable def ec99905_3645_1_124 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_3645_1_67

@[reducible] noncomputable def ec99905_3645_1_126 :
    Nat :=
  ec99905_3645_1_95 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_127 :
    Nat :=
  ec99905_3645_1_56 ec99905_3645_1_25

@[reducible] noncomputable def ec99905_3645_1_130 :
    Nat :=
  ec99905_3645_1_116 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_67

@[reducible] noncomputable def ec99905_3645_1_133 :
    Nat :=
  ec99905_3645_1_110 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_136 :
    Nat :=
  ec99905_3645_1_105 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_137 :
    Nat :=
  ec99905_3645_1_64 ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_138 :
    Nat :=
  ec99905_3645_1_94 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_139 :
    Nat :=
  ec99905_3645_1_92 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_140 :
    Nat :=
  ec99905_3645_1_115 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_144 :
    Nat :=
  ec99905_3645_1_54 ec99905_3645_1_22

@[reducible] noncomputable def ec99905_3645_1_146 :
    Nat :=
  ec99905_3645_1_57 ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_150 :
    Nat :=
  ec99905_3645_1_114 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_151 :
    Nat :=
  ec99905_3645_1_63 ec99905_3645_1_7

@[reducible] noncomputable def ec99905_3645_1_152 :
    Nat :=
  ec99905_3645_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_153 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_3645_1_85

@[reducible] noncomputable def ec99905_3645_1_155 :
    Nat :=
  ec99905_3645_1_106 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_158 :
    Nat :=
  ec99905_3645_1_59 ec99905_3645_1_7

@[reducible] noncomputable def ec99905_3645_1_159 :
    Nat :=
  ec99905_3645_1_117 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_164 :
    Nat :=
  ec99905_3645_1_98 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_165 :
    Nat :=
  ec99905_3645_1_65 ec99905_3645_1_22

@[reducible] noncomputable def ec99905_3645_1_166 :
    Nat :=
  Nat.mul (nat_lit 1803885215744) ec99905_3645_1_89

@[reducible] noncomputable def ec99905_3645_1_167 :
    Nat → Nat :=
  Nat.add ec99905_3645_1_159

@[reducible] noncomputable def ec99905_3645_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_147

@[reducible] noncomputable def ec99905_3645_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_147

@[reducible] noncomputable def ec99905_3645_1_171 :
    Nat :=
  ec99905_3645_1_106 ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_172 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_3645_1_150

@[reducible] noncomputable def ec99905_3645_1_173 :
    Nat :=
  ec99905_3645_1_117 ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_176 :
    Nat :=
  ec99905_3645_1_97 ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_178 :
    Nat :=
  ec99905_3645_1_169 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_179 :
    Nat :=
  ec99905_3645_1_114 ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_180 :
    Nat :=
  Nat.mul (nat_lit 1803885215744) ec99905_3645_1_138

@[reducible] noncomputable def ec99905_3645_1_182 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_3645_1_137

@[reducible] noncomputable def ec99905_3645_1_185 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_3645_1_144

@[reducible] noncomputable def ec99905_3645_1_186 :
    Nat :=
  ec99905_3645_1_168 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_187 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_3645_1_126

@[reducible] noncomputable def ec99905_3645_1_188 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_137

@[reducible] noncomputable def ec99905_3645_1_189 :
    Nat :=
  ec99905_3645_1_115 ec99905_3645_1_13

@[reducible] noncomputable def ec99905_3645_1_190 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_140

@[reducible] noncomputable def ec99905_3645_1_193 :
    Nat :=
  Nat.mul (nat_lit 27525120) ec99905_3645_1_155

@[reducible] noncomputable def ec99905_3645_1_194 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_139

@[reducible] noncomputable def ec99905_3645_1_195 :
    Nat :=
  ec99905_3645_1_116 ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_197 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_3645_1_164

@[reducible] noncomputable def ec99905_3645_1_198 :
    Nat :=
  Nat.mul (nat_lit 5505024) ec99905_3645_1_136

@[reducible] noncomputable def ec99905_3645_1_200 :
    Nat :=
  ec99905_3645_1_92 ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_201 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_151

@[reducible] noncomputable def ec99905_3645_1_202 :
    Nat :=
  ec99905_3645_1_167 (nat_lit 0)

@[reducible] noncomputable def ec99905_3645_1_203 :
    Nat :=
  Nat.mul (nat_lit 1803885215744) ec99905_3645_1_150

@[reducible] noncomputable def ec99905_3645_1_204 :
    Nat :=
  ec99905_3645_1_110 ec99905_3645_1_14

@[reducible] noncomputable def ec99905_3645_1_205 :
    Nat :=
  ec99905_3645_1_98 ec99905_3645_1_26

@[reducible] noncomputable def ec99905_3645_1_209 :
    Nat :=
  ec99905_3645_1_95 ec99905_3645_1_26

@[reducible] noncomputable def ec99905_3645_1_210 :
    Nat → Nat :=
  Nat.add ec99905_3645_1_195

@[reducible] noncomputable def ec99905_3645_1_212 :
    Nat :=
  ec99905_3645_1_3 ec99905_3645_1_121

@[reducible] noncomputable def ec99905_3645_1_214 :
    Nat :=
  ec99905_3645_1_94 ec99905_3645_1_36

@[reducible] noncomputable def ec99905_3645_1_215 :
    Nat :=
  ec99905_3645_1_95 ec99905_3645_1_47

@[reducible] noncomputable def ec99905_3645_1_216 :
    Nat :=
  ec99905_3645_1_116 ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_217 :
    Nat :=
  ec99905_3645_1_168 ec99905_3645_1_1

@[reducible] noncomputable def ec99905_3645_1_218 :
    Nat :=
  ec99905_3645_1_106 ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_220 :
    Nat :=
  ec99905_3645_1_117 ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_221 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_3645_1_178

@[reducible] noncomputable def ec99905_3645_1_222 :
    Nat :=
  ec99905_3645_1_97 ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_223 :
    Nat :=
  ec99905_3645_1_114 ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_225 :
    Nat :=
  ec99905_3645_1_92 ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_226 :
    Nat :=
  ec99905_3645_1_110 ec99905_3645_1_53

@[reducible] noncomputable def ec99905_3645_1_227 :
    Nat :=
  ec99905_3645_1_169 ec99905_3645_1_1

@[reducible] noncomputable def ec99905_3645_1_228 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_3645_1_205

@[reducible] noncomputable def ec99905_3645_1_229 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_3645_1_186

@[reducible] noncomputable def ec99905_3645_1_231 :
    Nat :=
  ec99905_3645_1_105 ec99905_3645_1_53

@[reducible] noncomputable def ec99905_3645_1_232 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_186

@[reducible] noncomputable def ec99905_3645_1_234 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_200

@[reducible] noncomputable def ec99905_3645_1_235 :
    Nat :=
  ec99905_3645_1_3 ec99905_3645_1_190

@[reducible] noncomputable def ec99905_3645_1_237 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_3645_1_218

@[reducible] noncomputable def ec99905_3645_1_241 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_225

@[reducible] noncomputable def ec99905_3645_1_242 :
    Nat :=
  Nat.add ec99905_3645_1_227 (nat_lit 0)

@[reducible] noncomputable def ec99905_3645_1_243 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_3645_1_231

@[reducible] noncomputable def ec99905_3645_1_244 :
    Nat :=
  ec99905_3645_1_169 ec99905_3645_1_31

@[reducible] noncomputable def ec99905_3645_1_245 :
    Nat :=
  ec99905_3645_1_168 ec99905_3645_1_31

@[reducible] noncomputable def ec99905_3645_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_238

@[reducible] noncomputable def ec99905_3645_1_248 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_238

@[reducible] noncomputable def ec99905_3645_1_249 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 551)) ec99905_3645_1_232

@[reducible] noncomputable def ec99905_3645_1_252 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_3645_1_244

@[reducible] noncomputable def ec99905_3645_1_253 :
    Nat :=
  Nat.add ec99905_3645_1_75 ec99905_3645_1_158

@[reducible] noncomputable def ec99905_3645_1_256 :
    Nat :=
  ec99905_3645_1_246 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_257 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_3645_1_245

@[reducible] noncomputable def ec99905_3645_1_258 :
    Nat :=
  ec99905_3645_1_248 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_259 :
    Nat :=
  ec99905_3645_1_168 ec99905_3645_1_73

@[reducible] noncomputable def ec99905_3645_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_251

@[reducible] noncomputable def ec99905_3645_1_261 :
    Nat :=
  ec99905_3645_1_12 ec99905_3645_1_242

@[reducible] noncomputable def ec99905_3645_1_262 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_251

@[reducible] noncomputable def ec99905_3645_1_264 :
    Nat :=
  ec99905_3645_1_262 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_266 :
    Nat :=
  Nat.add ec99905_3645_1_166 ec99905_3645_1_127

@[reducible] noncomputable def ec99905_3645_1_267 :
    Nat :=
  Nat.add ec99905_3645_1_146 ec99905_3645_1_124

@[reducible] noncomputable def ec99905_3645_1_268 :
    Nat :=
  ec99905_3645_1_246 ec99905_3645_1_2

@[reducible] noncomputable def ec99905_3645_1_269 :
    Nat :=
  ec99905_3645_1_248 ec99905_3645_1_2

@[reducible] noncomputable def ec99905_3645_1_271 :
    Nat :=
  ec99905_3645_1_260 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_272 :
    Nat :=
  Nat.add ec99905_3645_1_86 ec99905_3645_1_182

@[reducible] noncomputable def ec99905_3645_1_280 :
    Nat :=
  Nat.add ec99905_3645_1_152 ec99905_3645_1_176

@[reducible] noncomputable def ec99905_3645_1_281 :
    Nat :=
  ec99905_3645_1_246 ec99905_3645_1_34

@[reducible] noncomputable def ec99905_3645_1_284 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_23

@[reducible] noncomputable def ec99905_3645_1_286 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_268

@[reducible] noncomputable def ec99905_3645_1_287 :
    Nat :=
  ec99905_3645_1_167 ec99905_3645_1_173

@[reducible] noncomputable def ec99905_3645_1_288 :
    Nat :=
  ec99905_3645_1_262 ec99905_3645_1_23

@[reducible] noncomputable def ec99905_3645_1_289 :
    Nat :=
  ec99905_3645_1_210 ec99905_3645_1_152

@[reducible] noncomputable def ec99905_3645_1_291 :
    Nat :=
  ec99905_3645_1_248 ec99905_3645_1_34

@[reducible] noncomputable def ec99905_3645_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283

@[reducible] noncomputable def ec99905_3645_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_283

@[reducible] noncomputable def ec99905_3645_1_300 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_3645_1_282

@[reducible] noncomputable def ec99905_3645_1_301 :
    Nat :=
  Nat.add ec99905_3645_1_220 ec99905_3645_1_139

@[reducible] noncomputable def ec99905_3645_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec99905_3645_1_282

@[reducible] noncomputable def ec99905_3645_1_303 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_3645_1_282

@[reducible] noncomputable def ec99905_3645_1_306 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_44

@[reducible] noncomputable def ec99905_3645_1_307 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_3645_1_288

@[reducible] noncomputable def ec99905_3645_1_308 :
    Nat :=
  Nat.add ec99905_3645_1_214 ec99905_3645_1_140

@[reducible] noncomputable def ec99905_3645_1_309 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_3645_1_282

@[reducible] noncomputable def ec99905_3645_1_311 :
    Nat :=
  ec99905_3645_1_262 ec99905_3645_1_44

@[reducible] noncomputable def ec99905_3645_1_312 :
    Nat :=
  Nat.add ec99905_3645_1_222 ec99905_3645_1_152

@[reducible] noncomputable def ec99905_3645_1_313 :
    Nat :=
  Nat.add ec99905_3645_1_130 ec99905_3645_1_222

@[reducible] noncomputable def ec99905_3645_1_314 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_3645_1_282

@[reducible] noncomputable def ec99905_3645_1_315 :
    Nat :=
  ec99905_3645_1_248 ec99905_3645_1_82

@[reducible] noncomputable def ec99905_3645_1_316 :
    Nat :=
  ec99905_3645_1_294 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_318 :
    Nat :=
  Nat.add ec99905_3645_1_180 ec99905_3645_1_189

@[reducible] noncomputable def ec99905_3645_1_319 :
    Nat :=
  ec99905_3645_1_246 ec99905_3645_1_82

@[reducible] noncomputable def ec99905_3645_1_320 :
    Nat :=
  Nat.add ec99905_3645_1_197 ec99905_3645_1_209

@[reducible] noncomputable def ec99905_3645_1_322 :
    Nat :=
  ec99905_3645_1_295 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_323 :
    Nat :=
  Nat.add ec99905_3645_1_179 ec99905_3645_1_172

@[reducible] noncomputable def ec99905_3645_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_3645_1_282

@[reducible] noncomputable def ec99905_3645_1_328 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321

@[reducible] noncomputable def ec99905_3645_1_329 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_321

@[reducible] noncomputable def ec99905_3645_1_331 :
    Nat :=
  ec99905_3645_1_248 ec99905_3645_1_135

@[reducible] noncomputable def ec99905_3645_1_332 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_3645_1_316

@[reducible] noncomputable def ec99905_3645_1_333 :
    Nat :=
  ec99905_3645_1_262 ec99905_3645_1_76

@[reducible] noncomputable def ec99905_3645_1_334 :
    Nat :=
  Nat.add ec99905_3645_1_193 ec99905_3645_1_223

@[reducible] noncomputable def ec99905_3645_1_335 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_0

@[reducible] noncomputable def ec99905_3645_1_336 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_76

@[reducible] noncomputable def ec99905_3645_1_337 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_3645_1_322

@[reducible] noncomputable def ec99905_3645_1_338 :
    Nat :=
  Nat.add ec99905_3645_1_198 ec99905_3645_1_226

@[reducible] noncomputable def ec99905_3645_1_339 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_316

@[reducible] noncomputable def ec99905_3645_1_340 :
    Nat :=
  ec99905_3645_1_329 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_341 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_0

@[reducible] noncomputable def ec99905_3645_1_342 :
    Nat :=
  Nat.add ec99905_3645_1_215 ec99905_3645_1_187

@[reducible] noncomputable def ec99905_3645_1_343 :
    Nat :=
  ec99905_3645_1_328 (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_345 :
    Nat :=
  ec99905_3645_1_4 ec99905_3645_1_320

@[reducible] noncomputable def ec99905_3645_1_346 :
    Nat :=
  ec99905_3645_1_248 ec99905_3645_1_181

@[reducible] noncomputable def ec99905_3645_1_347 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_24

@[reducible] noncomputable def ec99905_3645_1_348 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_41

@[reducible] noncomputable def ec99905_3645_1_349 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_24

@[reducible] noncomputable def ec99905_3645_1_350 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_3645_1_335

@[reducible] noncomputable def ec99905_3645_1_351 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_3645_1_341

@[reducible] noncomputable def ec99905_3645_1_353 :
    Nat :=
  ec99905_3645_1_246 ec99905_3645_1_181

@[reducible] noncomputable def ec99905_3645_1_354 :
    Nat :=
  ec99905_3645_1_262 ec99905_3645_1_149

@[reducible] noncomputable def ec99905_3645_1_355 :
    Nat :=
  Nat.add ec99905_3645_1_243 ec99905_3645_1_204

@[reducible] noncomputable def ec99905_3645_1_356 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_149

@[reducible] noncomputable def ec99905_3645_1_357 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_41

@[reducible] noncomputable def ec99905_3645_1_358 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec99905_3645_1_338

@[reducible] noncomputable def ec99905_3645_1_360 :
    Nat :=
  ec99905_3645_1_4 ec99905_3645_1_334

@[reducible] noncomputable def ec99905_3645_1_362 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2351959869397967831039789)) ec99905_3645_1_339

@[reducible] noncomputable def ec99905_3645_1_363 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_77

@[reducible] noncomputable def ec99905_3645_1_364 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_3645_1_349

@[reducible] noncomputable def ec99905_3645_1_365 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_77

@[reducible] noncomputable def ec99905_3645_1_366 :
    Nat :=
  ec99905_3645_1_246 ec99905_3645_1_224

@[reducible] noncomputable def ec99905_3645_1_367 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_3645_1_347

@[reducible] noncomputable def ec99905_3645_1_368 :
    Nat :=
  ec99905_3645_1_248 ec99905_3645_1_224

@[reducible] noncomputable def ec99905_3645_1_369 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_39

@[reducible] noncomputable def ec99905_3645_1_370 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_39

@[reducible] noncomputable def ec99905_3645_1_371 :
    Nat :=
  ec99905_3645_1_262 ec99905_3645_1_177

@[reducible] noncomputable def ec99905_3645_1_372 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_3645_1_349

@[reducible] noncomputable def ec99905_3645_1_373 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_177

@[reducible] noncomputable def ec99905_3645_1_376 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_141

@[reducible] noncomputable def ec99905_3645_1_377 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_3645_1_370

@[reducible] noncomputable def ec99905_3645_1_380 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_233

@[reducible] noncomputable def ec99905_3645_1_381 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_87

@[reducible] noncomputable def ec99905_3645_1_382 :
    Nat :=
  Nat.add ec99905_3645_1_252 ec99905_3645_1_229

@[reducible] noncomputable def ec99905_3645_1_383 :
    Nat :=
  Nat.add ec99905_3645_1_221 ec99905_3645_1_259

@[reducible] noncomputable def ec99905_3645_1_385 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_87

@[reducible] noncomputable def ec99905_3645_1_386 :
    Nat :=
  ec99905_3645_1_262 ec99905_3645_1_233

@[reducible] noncomputable def ec99905_3645_1_387 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_141

@[reducible] noncomputable def ec99905_3645_1_389 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 467829)) ec99905_3645_1_364

@[reducible] noncomputable def ec99905_3645_1_390 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_3645_1_99 ec99905_3645_1_303

@[reducible] noncomputable def ec99905_3645_1_391 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_120

@[reducible] noncomputable def ec99905_3645_1_394 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_120

@[reducible] noncomputable def ec99905_3645_1_395 :
    Nat :=
  ec99905_3645_1_260 ec99905_3645_1_236

@[reducible] noncomputable def ec99905_3645_1_396 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_174

@[reducible] noncomputable def ec99905_3645_1_397 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_174

@[reducible] noncomputable def ec99905_3645_1_398 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_3645_1_386

@[reducible] noncomputable def ec99905_3645_1_400 :
    Nat :=
  ec99905_3645_1_12 ec99905_3645_1_383

@[reducible] noncomputable def ec99905_3645_1_401 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_3645_1_382

@[reducible] noncomputable def ec99905_3645_1_402 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_3645_1_396

@[reducible] noncomputable def ec99905_3645_1_403 :
    Nat :=
  Nat.add ec99905_3645_1_301 ec99905_3645_1_200

@[reducible] noncomputable def ec99905_3645_1_404 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_208

@[reducible] noncomputable def ec99905_3645_1_407 :
    Nat :=
  Nat.add ec99905_3645_1_287 ec99905_3645_1_225

@[reducible] noncomputable def ec99905_3645_1_408 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_3645_1_391

@[reducible] noncomputable def ec99905_3645_1_409 :
    Nat :=
  Nat.mul (nat_lit 8) ec99905_3645_1_391

@[reducible] noncomputable def ec99905_3645_1_410 :
    Nat :=
  Nat.add ec99905_3645_1_216 ec99905_3645_1_280

@[reducible] noncomputable def ec99905_3645_1_411 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_3645_1_391

@[reducible] noncomputable def ec99905_3645_1_412 :
    Nat :=
  ec99905_3645_1_210 ec99905_3645_1_312

@[reducible] noncomputable def ec99905_3645_1_413 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_219

@[reducible] noncomputable def ec99905_3645_1_414 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_208

@[reducible] noncomputable def ec99905_3645_1_415 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_3645_1_394

@[reducible] noncomputable def ec99905_3645_1_416 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_3645_1_414

@[reducible] noncomputable def ec99905_3645_1_418 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_230

@[reducible] noncomputable def ec99905_3645_1_421 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_239

@[reducible] noncomputable def ec99905_3645_1_423 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_239

@[reducible] noncomputable def ec99905_3645_1_424 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_230

@[reducible] noncomputable def ec99905_3645_1_427 :
    Nat :=
  Nat.add ec99905_3645_1_318 ec99905_3645_1_235

@[reducible] noncomputable def ec99905_3645_1_431 :
    Nat :=
  Nat.add ec99905_3645_1_228 ec99905_3645_1_342

@[reducible] noncomputable def ec99905_3645_1_433 :
    Nat :=
  Nat.add ec99905_3645_1_237 ec99905_3645_1_323

@[reducible] noncomputable def ec99905_3645_1_435 :
    Nat :=
  Nat.add ec99905_3645_1_281 ec99905_3645_1_256

@[reducible] noncomputable def ec99905_3645_1_436 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_254

@[reducible] noncomputable def ec99905_3645_1_437 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_254

@[reducible] noncomputable def ec99905_3645_1_438 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_240

@[reducible] noncomputable def ec99905_3645_1_439 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_240

@[reducible] noncomputable def ec99905_3645_1_441 :
    Nat :=
  ec99905_3645_1_295 ec99905_3645_1_273

@[reducible] noncomputable def ec99905_3645_1_442 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_255

@[reducible] noncomputable def ec99905_3645_1_443 :
    Nat :=
  ec99905_3645_1_294 ec99905_3645_1_273

@[reducible] noncomputable def ec99905_3645_1_444 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_255

@[reducible] noncomputable def ec99905_3645_1_446 :
    Nat :=
  Nat.add ec99905_3645_1_269 ec99905_3645_1_319

@[reducible] noncomputable def ec99905_3645_1_447 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_265

@[reducible] noncomputable def ec99905_3645_1_448 :
    Nat :=
  Nat.add ec99905_3645_1_271 ec99905_3645_1_307

@[reducible] noncomputable def ec99905_3645_1_449 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_265

@[reducible] noncomputable def ec99905_3645_1_456 :
    Nat :=
  Nat.add ec99905_3645_1_336 ec99905_3645_1_264

@[reducible] noncomputable def ec99905_3645_1_459 :
    Nat :=
  ec99905_3645_1_329 ec99905_3645_1_285

@[reducible] noncomputable def ec99905_3645_1_461 :
    Nat :=
  ec99905_3645_1_328 ec99905_3645_1_285

@[reducible] noncomputable def ec99905_3645_1_462 :
    Nat :=
  Nat.add ec99905_3645_1_284 ec99905_3645_1_311

@[reducible] noncomputable def ec99905_3645_1_464 :
    Nat :=
  Nat.add ec99905_3645_1_291 ec99905_3645_1_315

@[reducible] noncomputable def ec99905_3645_1_469 :
    Nat :=
  ec99905_3645_1_11 ec99905_3645_1_448

@[reducible] noncomputable def ec99905_3645_1_477 :
    Nat :=
  Nat.add ec99905_3645_1_366 ec99905_3645_1_258

@[reducible] noncomputable def ec99905_3645_1_478 :
    Nat :=
  Nat.add ec99905_3645_1_202 ec99905_3645_1_403

@[reducible] noncomputable def ec99905_3645_1_480 :
    Nat :=
  ec99905_3645_1_11 ec99905_3645_1_456

@[reducible] noncomputable def ec99905_3645_1_481 :
    Nat :=
  ec99905_3645_1_17 ec99905_3645_1_462

@[reducible] noncomputable def ec99905_3645_1_485 :
    Nat :=
  Nat.add ec99905_3645_1_234 ec99905_3645_1_407

@[reducible] noncomputable def ec99905_3645_1_488 :
    Nat :=
  Nat.add ec99905_3645_1_306 ec99905_3645_1_354

@[reducible] noncomputable def ec99905_3645_1_489 :
    Nat :=
  Nat.add ec99905_3645_1_400 ec99905_3645_1_249

@[reducible] noncomputable def ec99905_3645_1_499 :
    Nat :=
  Nat.add ec99905_3645_1_331 ec99905_3645_1_353

@[reducible] noncomputable def ec99905_3645_1_500 :
    Nat :=
  Nat.add ec99905_3645_1_261 ec99905_3645_1_401

@[reducible] noncomputable def ec99905_3645_1_501 :
    Nat :=
  Nat.add ec99905_3645_1_351 ec99905_3645_1_332

@[reducible] noncomputable def ec99905_3645_1_504 :
    Nat :=
  ec99905_3645_1_17 ec99905_3645_1_488

@[reducible] noncomputable def ec99905_3645_1_505 :
    Nat :=
  Nat.add ec99905_3645_1_373 ec99905_3645_1_333

@[reducible] noncomputable def ec99905_3645_1_506 :
    Nat :=
  Nat.add ec99905_3645_1_357 ec99905_3645_1_350

@[reducible] noncomputable def ec99905_3645_1_507 :
    Nat :=
  Nat.add ec99905_3645_1_337 ec99905_3645_1_365

@[reducible] noncomputable def ec99905_3645_1_508 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99905_3645_1_501

@[reducible] noncomputable def ec99905_3645_1_510 :
    Nat :=
  ec99905_3645_1_11 ec99905_3645_1_505

@[reducible] noncomputable def ec99905_3645_1_511 :
    Nat :=
  ec99905_3645_1_18 ec99905_3645_1_507

@[reducible] noncomputable def ec99905_3645_1_514 :
    Nat :=
  Nat.add ec99905_3645_1_348 ec99905_3645_1_387

@[reducible] noncomputable def ec99905_3645_1_520 :
    Nat :=
  Nat.add ec99905_3645_1_343 ec99905_3645_1_409

@[reducible] noncomputable def ec99905_3645_1_521 :
    Nat :=
  Nat.add ec99905_3645_1_380 ec99905_3645_1_371

@[reducible] noncomputable def ec99905_3645_1_522 :
    Nat :=
  ec99905_3645_1_8 ec99905_3645_1_514

@[reducible] noncomputable def ec99905_3645_1_524 :
    Nat :=
  Nat.add ec99905_3645_1_363 ec99905_3645_1_397

@[reducible] noncomputable def ec99905_3645_1_525 :
    Nat :=
  ec99905_3645_1_11 ec99905_3645_1_521

@[reducible] noncomputable def ec99905_3645_1_526 :
    Nat :=
  Nat.add ec99905_3645_1_404 ec99905_3645_1_369

@[reducible] noncomputable def ec99905_3645_1_527 :
    Nat :=
  Nat.add ec99905_3645_1_415 ec99905_3645_1_372

@[reducible] noncomputable def ec99905_3645_1_528 :
    Nat :=
  ec99905_3645_1_18 ec99905_3645_1_524

@[reducible] noncomputable def ec99905_3645_1_529 :
    Nat :=
  Nat.add ec99905_3645_1_437 ec99905_3645_1_350

@[reducible] noncomputable def ec99905_3645_1_530 :
    Nat :=
  Nat.add ec99905_3645_1_377 ec99905_3645_1_411

@[reducible] noncomputable def ec99905_3645_1_531 :
    Nat :=
  Nat.add ec99905_3645_1_395 ec99905_3645_1_398

@[reducible] noncomputable def ec99905_3645_1_532 :
    Nat :=
  Nat.add ec99905_3645_1_402 ec99905_3645_1_387

@[reducible] noncomputable def ec99905_3645_1_534 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 630)) ec99905_3645_1_527

@[reducible] noncomputable def ec99905_3645_1_535 :
    Nat :=
  Nat.add ec99905_3645_1_360 ec99905_3645_1_433

@[reducible] noncomputable def ec99905_3645_1_536 :
    Nat :=
  Nat.add ec99905_3645_1_416 ec99905_3645_1_381

@[reducible] noncomputable def ec99905_3645_1_537 :
    Nat :=
  Nat.add ec99905_3645_1_443 ec99905_3645_1_350

@[reducible] noncomputable def ec99905_3645_1_539 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25499)) ec99905_3645_1_532

@[reducible] noncomputable def ec99905_3645_1_546 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec99905_3645_1_530

@[reducible] noncomputable def ec99905_3645_1_547 :
    Nat :=
  Nat.add ec99905_3645_1_367 ec99905_3645_1_444

@[reducible] noncomputable def ec99905_3645_1_550 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_536

@[reducible] noncomputable def ec99905_3645_1_551 :
    Nat :=
  Nat.add ec99905_3645_1_424 ec99905_3645_1_404

@[reducible] noncomputable def ec99905_3645_1_553 :
    Nat :=
  Nat.add ec99905_3645_1_413 ec99905_3645_1_421

@[reducible] noncomputable def ec99905_3645_1_554 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_547

@[reducible] noncomputable def ec99905_3645_1_555 :
    Nat :=
  Nat.add ec99905_3645_1_438 ec99905_3645_1_408

@[reducible] noncomputable def ec99905_3645_1_556 :
    Nat :=
  Nat.add ec99905_3645_1_464 ec99905_3645_1_366

@[reducible] noncomputable def ec99905_3645_1_558 :
    Nat :=
  Nat.add ec99905_3645_1_346 ec99905_3645_1_477

@[reducible] noncomputable def ec99905_3645_1_559 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_551

@[reducible] noncomputable def ec99905_3645_1_561 :
    Nat :=
  ec99905_3645_1_8 ec99905_3645_1_553

@[reducible] noncomputable def ec99905_3645_1_571 :
    Nat :=
  Nat.add ec99905_3645_1_442 ec99905_3645_1_418

@[reducible] noncomputable def ec99905_3645_1_572 :
    Nat :=
  Nat.add ec99905_3645_1_449 ec99905_3645_1_404

@[reducible] noncomputable def ec99905_3645_1_581 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_571

@[reducible] noncomputable def ec99905_3645_1_582 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_572

@[reducible] noncomputable def ec99905_3645_1_584 :
    Nat :=
  Nat.add ec99905_3645_1_435 ec99905_3645_1_446

@[reducible] noncomputable def ec99905_3645_1_598 :
    Nat :=
  Nat.add ec99905_3645_1_447 ec99905_3645_1_461

@[reducible] noncomputable def ec99905_3645_1_600 :
    Nat :=
  Nat.add ec99905_3645_1_340 ec99905_3645_1_526

@[reducible] noncomputable def ec99905_3645_1_615 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_600

@[reducible] noncomputable def ec99905_3645_1_633 :
    Nat :=
  Nat.add ec99905_3645_1_441 ec99905_3645_1_506

@[reducible] noncomputable def ec99905_3645_1_634 :
    Nat :=
  Nat.add ec99905_3645_1_286 ec99905_3645_1_558

@[reducible] noncomputable def ec99905_3645_1_639 :
    Nat :=
  ec99905_3645_1_8 ec99905_3645_1_633

@[reducible] noncomputable def ec99905_3645_1_641 :
    Nat :=
  Nat.add ec99905_3645_1_389 ec99905_3645_1_534

@[reducible] noncomputable def ec99905_3645_1_642 :
    Nat :=
  Nat.add ec99905_3645_1_481 ec99905_3645_1_504

@[reducible] noncomputable def ec99905_3645_1_644 :
    Nat :=
  Nat.add ec99905_3645_1_423 ec99905_3645_1_529

@[reducible] noncomputable def ec99905_3645_1_656 :
    Nat :=
  Nat.add ec99905_3645_1_385 ec99905_3645_1_555

@[reducible] noncomputable def ec99905_3645_1_657 :
    Nat :=
  Nat.add ec99905_3645_1_459 ec99905_3645_1_520

@[reducible] noncomputable def ec99905_3645_1_659 :
    Nat :=
  ec99905_3645_1_8 ec99905_3645_1_644

@[reducible] noncomputable def ec99905_3645_1_661 :
    Nat :=
  Nat.add ec99905_3645_1_436 ec99905_3645_1_537

@[reducible] noncomputable def ec99905_3645_1_663 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_657

@[reducible] noncomputable def ec99905_3645_1_664 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_656

@[reducible] noncomputable def ec99905_3645_1_665 :
    Nat :=
  ec99905_3645_1_8 ec99905_3645_1_661

@[reducible] noncomputable def ec99905_3645_1_666 :
    Nat :=
  Nat.add ec99905_3645_1_525 ec99905_3645_1_480

@[reducible] noncomputable def ec99905_3645_1_668 :
    Nat :=
  Nat.add ec99905_3645_1_531 ec99905_3645_1_469

@[reducible] noncomputable def ec99905_3645_1_680 :
    Nat :=
  Nat.add ec99905_3645_1_439 ec99905_3645_1_598

@[reducible] noncomputable def ec99905_3645_1_681 :
    Nat :=
  ec99905_3645_1_5 ec99905_3645_1_680

@[reducible] noncomputable def ec99905_3645_1_682 :
    Nat :=
  Nat.add ec99905_3645_1_522 ec99905_3645_1_539

@[reducible] noncomputable def ec99905_3645_1_684 :
    Nat :=
  Nat.add ec99905_3645_1_665 ec99905_3645_1_362

@[reducible] noncomputable def ec99905_3645_1_685 :
    Nat :=
  Nat.add ec99905_3645_1_528 ec99905_3645_1_561

@[reducible] noncomputable def ec99905_3645_1_686 :
    Nat :=
  Nat.add ec99905_3645_1_554 ec99905_3645_1_550

@[reducible] noncomputable def ec99905_3645_1_688 :
    Nat :=
  Nat.add ec99905_3645_1_499 ec99905_3645_1_634

@[reducible] noncomputable def ec99905_3645_1_690 :
    Nat :=
  Nat.add ec99905_3645_1_556 ec99905_3645_1_584

@[reducible] noncomputable def ec99905_3645_1_692 :
    Nat :=
  Nat.add ec99905_3645_1_559 ec99905_3645_1_615

@[reducible] noncomputable def ec99905_3645_1_695 :
    Nat :=
  Nat.add ec99905_3645_1_510 ec99905_3645_1_666

@[reducible] noncomputable def ec99905_3645_1_705 :
    Nat :=
  Nat.add ec99905_3645_1_582 ec99905_3645_1_641

@[reducible] noncomputable def ec99905_3645_1_708 :
    Nat :=
  Nat.add ec99905_3645_1_508 ec99905_3645_1_685

@[reducible] noncomputable def ec99905_3645_1_710 :
    Nat :=
  Nat.add ec99905_3645_1_639 ec99905_3645_1_659

@[reducible] noncomputable def ec99905_3645_1_711 :
    Nat :=
  Nat.add ec99905_3645_1_668 ec99905_3645_1_642

@[reducible] noncomputable def ec99905_3645_1_712 :
    Nat :=
  Nat.add ec99905_3645_1_664 ec99905_3645_1_663

@[reducible] noncomputable def ec99905_3645_1_716 :
    Nat :=
  Nat.add ec99905_3645_1_581 ec99905_3645_1_686

@[reducible] noncomputable def ec99905_3645_1_724 :
    Nat :=
  Nat.add ec99905_3645_1_546 ec99905_3645_1_692

@[reducible] noncomputable def ec99905_3645_1_729 :
    Nat :=
  Nat.add ec99905_3645_1_511 ec99905_3645_1_710

@[reducible] noncomputable def ec99905_3645_1_742 :
    Nat :=
  Nat.add ec99905_3645_1_684 ec99905_3645_1_708

@[reducible] noncomputable def ec99905_3645_1_745 :
    Nat :=
  Nat.add ec99905_3645_1_681 ec99905_3645_1_712

@[reducible] noncomputable def ec99905_3645_1_757 :
    Nat :=
  Nat.add ec99905_3645_1_682 ec99905_3645_1_729

@[reducible] noncomputable def ec99905_3645_1_760 :
    Nat :=
  Nat.add ec99905_3645_1_705 ec99905_3645_1_716

@[reducible] noncomputable def ec99905_3645_1_800 :
    Nat :=
  Nat.add ec99905_3645_1_724 ec99905_3645_1_745

@[reducible] noncomputable def ec99905_5177_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_36

@[reducible] noncomputable def ec99905_5177_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_36

@[reducible] noncomputable def ec99905_5177_1_51 :
    Nat :=
  ec99905_5177_1_49 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_56 :
    Nat :=
  ec99905_5177_1_47 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_52

@[reducible] noncomputable def ec99905_5177_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_52

@[reducible] noncomputable def ec99905_5177_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_59

@[reducible] noncomputable def ec99905_5177_1_71 :
    Real :=
  ec99905_5177_1_13 ec99905_5177_1_32

@[reducible] noncomputable def ec99905_5177_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_59

@[reducible] noncomputable def ec99905_5177_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_79 :
    Nat :=
  ec99905_5177_1_60 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_85 :
    Nat :=
  ec99905_5177_1_75 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_86 :
    Nat :=
  ec99905_5177_1_49 ec99905_5177_1_16

@[reducible] noncomputable def ec99905_5177_1_87 :
    Nat :=
  ec99905_5177_1_67 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_89 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_5177_1_56

@[reducible] noncomputable def ec99905_5177_1_90 :
    Nat :=
  ec99905_5177_1_65 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_91 :
    Nat :=
  ec99905_5177_1_47 ec99905_5177_1_16

@[reducible] noncomputable def ec99905_5177_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_80

@[reducible] noncomputable def ec99905_5177_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_80

@[reducible] noncomputable def ec99905_5177_1_103 :
    Nat :=
  ec99905_5177_1_96 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_108 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5177_1_87

@[reducible] noncomputable def ec99905_5177_1_111 :
    Nat :=
  ec99905_5177_1_100 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_112 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5177_1_86

@[reducible] noncomputable def ec99905_5177_1_113 :
    Nat :=
  ec99905_5177_1_65 ec99905_5177_1_14

@[reducible] noncomputable def ec99905_5177_1_116 :
    Nat :=
  ec99905_5177_1_75 ec99905_5177_1_5

@[reducible] noncomputable def ec99905_5177_1_119 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5177_1_111

@[reducible] noncomputable def ec99905_5177_1_120 :
    Nat :=
  ec99905_5177_1_60 ec99905_5177_1_39

@[reducible] noncomputable def ec99905_5177_1_121 :
    Nat :=
  ec99905_5177_1_67 ec99905_5177_1_41

@[reducible] noncomputable def ec99905_5177_1_123 :
    Nat :=
  ec99905_5177_1_96 ec99905_5177_1_18

@[reducible] noncomputable def ec99905_5177_1_125 :
    Nat :=
  ec99905_5177_1_75 ec99905_5177_1_41

@[reducible] noncomputable def ec99905_5177_1_126 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_5177_1_111

@[reducible] noncomputable def ec99905_5177_1_127 :
    Nat :=
  ec99905_5177_1_100 ec99905_5177_1_18

@[reducible] noncomputable def ec99905_5177_1_129 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_5177_1_103

@[reducible] noncomputable def ec99905_5177_1_131 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_5177_1_121

@[reducible] noncomputable def ec99905_5177_1_133 :
    Nat :=
  ec99905_5177_1_100 ec99905_5177_1_33

@[reducible] noncomputable def ec99905_5177_1_136 :
    Nat :=
  Nat.add ec99905_5177_1_123 (nat_lit 0)

@[reducible] noncomputable def ec99905_5177_1_137 :
    Nat :=
  ec99905_5177_1_96 ec99905_5177_1_33

@[reducible] noncomputable def ec99905_5177_1_141 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_5177_1_119

@[reducible] noncomputable def ec99905_5177_1_148 :
    Nat :=
  ec99905_5177_1_100 ec99905_5177_1_50

@[reducible] noncomputable def ec99905_5177_1_150 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_5177_1_133

@[reducible] noncomputable def ec99905_5177_1_151 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_5177_1_137

@[reducible] noncomputable def ec99905_5177_1_159 :
    Nat :=
  ec99905_5177_1_8 ec99905_5177_1_136

@[reducible] noncomputable def ec99905_5177_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_163

@[reducible] noncomputable def ec99905_5177_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_163

@[reducible] noncomputable def ec99905_5177_1_179 :
    Nat :=
  ec99905_5177_1_170 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_181 :
    Nat :=
  Nat.add ec99905_5177_1_113 ec99905_5177_1_79

@[reducible] noncomputable def ec99905_5177_1_187 :
    Nat :=
  ec99905_5177_1_171 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_190 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_19

@[reducible] noncomputable def ec99905_5177_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5177_1_195 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_19

@[reducible] noncomputable def ec99905_5177_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5177_1_201 :
    Nat :=
  Nat.add ec99905_5177_1_90 ec99905_5177_1_120

@[reducible] noncomputable def ec99905_5177_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5177_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_202

@[reducible] noncomputable def ec99905_5177_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_202

@[reducible] noncomputable def ec99905_5177_1_213 :
    Nat :=
  ec99905_5177_1_210 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_218 :
    Nat :=
  Nat.add ec99905_5177_1_108 ec99905_5177_1_125

@[reducible] noncomputable def ec99905_5177_1_219 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5177_1_190

@[reducible] noncomputable def ec99905_5177_1_220 :
    Nat :=
  ec99905_5177_1_206 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_223 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_5177_1_190

@[reducible] noncomputable def ec99905_5177_1_225 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_34

@[reducible] noncomputable def ec99905_5177_1_226 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_5177_1_195

@[reducible] noncomputable def ec99905_5177_1_228 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_34

@[reducible] noncomputable def ec99905_5177_1_232 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_17

@[reducible] noncomputable def ec99905_5177_1_233 :
    Nat :=
  Nat.add ec99905_5177_1_131 ec99905_5177_1_116

@[reducible] noncomputable def ec99905_5177_1_234 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_17

@[reducible] noncomputable def ec99905_5177_1_238 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_57

@[reducible] noncomputable def ec99905_5177_1_240 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 922337203685477580729)) ec99905_5177_1_219

@[reducible] noncomputable def ec99905_5177_1_241 :
    Nat :=
  ec99905_5177_1_3 ec99905_5177_1_218

@[reducible] noncomputable def ec99905_5177_1_242 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_78

@[reducible] noncomputable def ec99905_5177_1_243 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_28

@[reducible] noncomputable def ec99905_5177_1_244 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5177_1_234

@[reducible] noncomputable def ec99905_5177_1_245 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_28

@[reducible] noncomputable def ec99905_5177_1_246 :
    Nat :=
  Nat.mul (nat_lit 69) ec99905_5177_1_232

@[reducible] noncomputable def ec99905_5177_1_247 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_78

@[reducible] noncomputable def ec99905_5177_1_250 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5177_1_232

@[reducible] noncomputable def ec99905_5177_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248

@[reducible] noncomputable def ec99905_5177_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_249

@[reducible] noncomputable def ec99905_5177_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_249

@[reducible] noncomputable def ec99905_5177_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248

@[reducible] noncomputable def ec99905_5177_1_255 :
    Nat :=
  ec99905_5177_1_253 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_257 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_115

@[reducible] noncomputable def ec99905_5177_1_258 :
    Nat :=
  ec99905_5177_1_251 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_260 :
    Nat :=
  Nat.add ec99905_5177_1_129 ec99905_5177_1_148

@[reducible] noncomputable def ec99905_5177_1_261 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_58

@[reducible] noncomputable def ec99905_5177_1_262 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_115

@[reducible] noncomputable def ec99905_5177_1_263 :
    Nat :=
  ec99905_5177_1_252 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_265 :
    Nat :=
  Nat.add ec99905_5177_1_151 ec99905_5177_1_126

@[reducible] noncomputable def ec99905_5177_1_266 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5177_1_243

@[reducible] noncomputable def ec99905_5177_1_267 :
    Nat :=
  ec99905_5177_1_254 (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_268 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_58

@[reducible] noncomputable def ec99905_5177_1_269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4985068)) ec99905_5177_1_244

@[reducible] noncomputable def ec99905_5177_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_5177_1_73 ec99905_5177_1_200

@[reducible] noncomputable def ec99905_5177_1_272 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_124

@[reducible] noncomputable def ec99905_5177_1_273 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_5177_1_263

@[reducible] noncomputable def ec99905_5177_1_274 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_5177_1_268

@[reducible] noncomputable def ec99905_5177_1_275 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_6

@[reducible] noncomputable def ec99905_5177_1_276 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5177_1_263

@[reducible] noncomputable def ec99905_5177_1_278 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_124

@[reducible] noncomputable def ec99905_5177_1_279 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5177_1_261

@[reducible] noncomputable def ec99905_5177_1_280 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_5177_1_263

@[reducible] noncomputable def ec99905_5177_1_281 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_88

@[reducible] noncomputable def ec99905_5177_1_282 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_6

@[reducible] noncomputable def ec99905_5177_1_283 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_5177_1_255

@[reducible] noncomputable def ec99905_5177_1_284 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_88

@[reducible] noncomputable def ec99905_5177_1_286 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_7

@[reducible] noncomputable def ec99905_5177_1_287 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_7

@[reducible] noncomputable def ec99905_5177_1_292 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_266

@[reducible] noncomputable def ec99905_5177_1_293 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_5177_1_265

@[reducible] noncomputable def ec99905_5177_1_294 :
    Nat :=
  ec99905_5177_1_8 ec99905_5177_1_260

@[reducible] noncomputable def ec99905_5177_1_298 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_102

@[reducible] noncomputable def ec99905_5177_1_299 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_27

@[reducible] noncomputable def ec99905_5177_1_300 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_135

@[reducible] noncomputable def ec99905_5177_1_301 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5177_1_272

@[reducible] noncomputable def ec99905_5177_1_302 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_27

@[reducible] noncomputable def ec99905_5177_1_303 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_37

@[reducible] noncomputable def ec99905_5177_1_305 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_102

@[reducible] noncomputable def ec99905_5177_1_306 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_135

@[reducible] noncomputable def ec99905_5177_1_307 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_5177_1_278

@[reducible] noncomputable def ec99905_5177_1_309 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_37

@[reducible] noncomputable def ec99905_5177_1_310 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2417833174038440564918059007)) ec99905_5177_1_276

@[reducible] noncomputable def ec99905_5177_1_314 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_118

@[reducible] noncomputable def ec99905_5177_1_315 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_54

@[reducible] noncomputable def ec99905_5177_1_316 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_118

@[reducible] noncomputable def ec99905_5177_1_317 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_55

@[reducible] noncomputable def ec99905_5177_1_318 :
    Nat :=
  ec99905_5177_1_170 ec99905_5177_1_153

@[reducible] noncomputable def ec99905_5177_1_320 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_54

@[reducible] noncomputable def ec99905_5177_1_321 :
    Nat :=
  ec99905_5177_1_171 ec99905_5177_1_153

@[reducible] noncomputable def ec99905_5177_1_322 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5177_1_309

@[reducible] noncomputable def ec99905_5177_1_324 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_82

@[reducible] noncomputable def ec99905_5177_1_325 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_138

@[reducible] noncomputable def ec99905_5177_1_326 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_5177_1_318

@[reducible] noncomputable def ec99905_5177_1_327 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_83

@[reducible] noncomputable def ec99905_5177_1_329 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_83

@[reducible] noncomputable def ec99905_5177_1_330 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_138

@[reducible] noncomputable def ec99905_5177_1_331 :
    Nat :=
  ec99905_5177_1_15 ec99905_5177_1_322

@[reducible] noncomputable def ec99905_5177_1_332 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_147

@[reducible] noncomputable def ec99905_5177_1_333 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5177_1_329

@[reducible] noncomputable def ec99905_5177_1_334 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_104

@[reducible] noncomputable def ec99905_5177_1_335 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_5177_1_327

@[reducible] noncomputable def ec99905_5177_1_336 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_104

@[reducible] noncomputable def ec99905_5177_1_337 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_107

@[reducible] noncomputable def ec99905_5177_1_338 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_5177_1_324

@[reducible] noncomputable def ec99905_5177_1_339 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_107

@[reducible] noncomputable def ec99905_5177_1_340 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_147

@[reducible] noncomputable def ec99905_5177_1_343 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_5177_1_340

@[reducible] noncomputable def ec99905_5177_1_344 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_122

@[reducible] noncomputable def ec99905_5177_1_345 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_162

@[reducible] noncomputable def ec99905_5177_1_346 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_5177_1_332

@[reducible] noncomputable def ec99905_5177_1_347 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_162

@[reducible] noncomputable def ec99905_5177_1_348 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_122

@[reducible] noncomputable def ec99905_5177_1_349 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_128

@[reducible] noncomputable def ec99905_5177_1_350 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_128

@[reducible] noncomputable def ec99905_5177_1_355 :
    Nat :=
  Nat.mul (nat_lit 16) ec99905_5177_1_349

@[reducible] noncomputable def ec99905_5177_1_356 :
    Nat :=
  ec99905_5177_1_210 ec99905_5177_1_176

@[reducible] noncomputable def ec99905_5177_1_357 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_134

@[reducible] noncomputable def ec99905_5177_1_358 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_5177_1_350

@[reducible] noncomputable def ec99905_5177_1_359 :
    Nat :=
  ec99905_5177_1_206 ec99905_5177_1_176

@[reducible] noncomputable def ec99905_5177_1_361 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_139

@[reducible] noncomputable def ec99905_5177_1_363 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_5177_1_348

@[reducible] noncomputable def ec99905_5177_1_364 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_134

@[reducible] noncomputable def ec99905_5177_1_365 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_139

@[reducible] noncomputable def ec99905_5177_1_366 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_145

@[reducible] noncomputable def ec99905_5177_1_367 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_152

@[reducible] noncomputable def ec99905_5177_1_368 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_152

@[reducible] noncomputable def ec99905_5177_1_369 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_145

@[reducible] noncomputable def ec99905_5177_1_371 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_168

@[reducible] noncomputable def ec99905_5177_1_373 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_5177_1_369

@[reducible] noncomputable def ec99905_5177_1_374 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_167

@[reducible] noncomputable def ec99905_5177_1_375 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_167

@[reducible] noncomputable def ec99905_5177_1_377 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_168

@[reducible] noncomputable def ec99905_5177_1_380 :
    Nat :=
  Nat.add ec99905_5177_1_294 ec99905_5177_1_141

@[reducible] noncomputable def ec99905_5177_1_381 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_183

@[reducible] noncomputable def ec99905_5177_1_382 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_178

@[reducible] noncomputable def ec99905_5177_1_383 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_183

@[reducible] noncomputable def ec99905_5177_1_384 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_178

@[reducible] noncomputable def ec99905_5177_1_388 :
    Nat :=
  Nat.add ec99905_5177_1_159 ec99905_5177_1_293

@[reducible] noncomputable def ec99905_5177_1_389 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_203

@[reducible] noncomputable def ec99905_5177_1_390 :
    Nat :=
  Nat.add ec99905_5177_1_257 ec99905_5177_1_179

@[reducible] noncomputable def ec99905_5177_1_391 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_203

@[reducible] noncomputable def ec99905_5177_1_392 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_198

@[reducible] noncomputable def ec99905_5177_1_393 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_198

@[reducible] noncomputable def ec99905_5177_1_395 :
    Nat :=
  Nat.add ec99905_5177_1_250 ec99905_5177_1_213

@[reducible] noncomputable def ec99905_5177_1_396 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_227

@[reducible] noncomputable def ec99905_5177_1_397 :
    Nat :=
  Nat.add ec99905_5177_1_247 ec99905_5177_1_228

@[reducible] noncomputable def ec99905_5177_1_398 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_229

@[reducible] noncomputable def ec99905_5177_1_399 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_229

@[reducible] noncomputable def ec99905_5177_1_400 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_227

@[reducible] noncomputable def ec99905_5177_1_401 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_5177_1_392

@[reducible] noncomputable def ec99905_5177_1_402 :
    Nat :=
  Nat.add ec99905_5177_1_226 ec99905_5177_1_242

@[reducible] noncomputable def ec99905_5177_1_404 :
    Nat :=
  ec99905_5177_1_251 ec99905_5177_1_235

@[reducible] noncomputable def ec99905_5177_1_405 :
    Nat :=
  ec99905_5177_1_254 ec99905_5177_1_235

@[reducible] noncomputable def ec99905_5177_1_407 :
    Nat :=
  ec99905_5177_1_253 ec99905_5177_1_236

@[reducible] noncomputable def ec99905_5177_1_408 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_5177_1_398

@[reducible] noncomputable def ec99905_5177_1_409 :
    Nat :=
  ec99905_5177_1_252 ec99905_5177_1_236

@[reducible] noncomputable def ec99905_5177_1_410 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_397

@[reducible] noncomputable def ec99905_5177_1_411 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_402

@[reducible] noncomputable def ec99905_5177_1_412 :
    Nat :=
  ec99905_5177_1_9 ec99905_5177_1_395

@[reducible] noncomputable def ec99905_5177_1_413 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_5177_1_407

@[reducible] noncomputable def ec99905_5177_1_415 :
    Nat :=
  Nat.add ec99905_5177_1_321 ec99905_5177_1_187

@[reducible] noncomputable def ec99905_5177_1_419 :
    Nat :=
  Nat.add ec99905_5177_1_301 ec99905_5177_1_223

@[reducible] noncomputable def ec99905_5177_1_420 :
    Nat :=
  Nat.add ec99905_5177_1_246 ec99905_5177_1_279

@[reducible] noncomputable def ec99905_5177_1_422 :
    Nat :=
  Nat.add ec99905_5177_1_225 ec99905_5177_1_321

@[reducible] noncomputable def ec99905_5177_1_423 :
    Nat :=
  Nat.add ec99905_5177_1_245 ec99905_5177_1_305

@[reducible] noncomputable def ec99905_5177_1_425 :
    Nat :=
  Nat.add ec99905_5177_1_267 ec99905_5177_1_286

@[reducible] noncomputable def ec99905_5177_1_431 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_422

@[reducible] noncomputable def ec99905_5177_1_433 :
    Nat :=
  Nat.add ec99905_5177_1_269 ec99905_5177_1_292

@[reducible] noncomputable def ec99905_5177_1_434 :
    Nat :=
  Nat.add ec99905_5177_1_281 ec99905_5177_1_274

@[reducible] noncomputable def ec99905_5177_1_436 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_423

@[reducible] noncomputable def ec99905_5177_1_437 :
    Nat :=
  Nat.add ec99905_5177_1_303 ec99905_5177_1_275

@[reducible] noncomputable def ec99905_5177_1_439 :
    Nat :=
  Nat.add ec99905_5177_1_258 ec99905_5177_1_320

@[reducible] noncomputable def ec99905_5177_1_440 :
    Nat :=
  Nat.add ec99905_5177_1_326 ec99905_5177_1_262

@[reducible] noncomputable def ec99905_5177_1_441 :
    Nat :=
  Nat.add ec99905_5177_1_220 ec99905_5177_1_356

@[reducible] noncomputable def ec99905_5177_1_442 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_439

@[reducible] noncomputable def ec99905_5177_1_443 :
    Nat :=
  ec99905_5177_1_15 ec99905_5177_1_437

@[reducible] noncomputable def ec99905_5177_1_444 :
    Nat :=
  Nat.add ec99905_5177_1_316 ec99905_5177_1_298

@[reducible] noncomputable def ec99905_5177_1_446 :
    Nat :=
  ec99905_5177_1_9 ec99905_5177_1_441

@[reducible] noncomputable def ec99905_5177_1_447 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_440

@[reducible] noncomputable def ec99905_5177_1_449 :
    Nat :=
  Nat.add ec99905_5177_1_334 ec99905_5177_1_282

@[reducible] noncomputable def ec99905_5177_1_450 :
    Nat :=
  Nat.add ec99905_5177_1_333 ec99905_5177_1_280

@[reducible] noncomputable def ec99905_5177_1_451 :
    Nat :=
  Nat.add ec99905_5177_1_302 ec99905_5177_1_337

@[reducible] noncomputable def ec99905_5177_1_452 :
    Nat :=
  Nat.add ec99905_5177_1_330 ec99905_5177_1_314

@[reducible] noncomputable def ec99905_5177_1_453 :
    Nat :=
  Nat.add ec99905_5177_1_310 ec99905_5177_1_331

@[reducible] noncomputable def ec99905_5177_1_454 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439)) ec99905_5177_1_450

@[reducible] noncomputable def ec99905_5177_1_455 :
    Nat :=
  Nat.add ec99905_5177_1_287 ec99905_5177_1_364

@[reducible] noncomputable def ec99905_5177_1_456 :
    Nat :=
  Nat.add ec99905_5177_1_315 ec99905_5177_1_338

@[reducible] noncomputable def ec99905_5177_1_457 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_452

@[reducible] noncomputable def ec99905_5177_1_460 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_451

@[reducible] noncomputable def ec99905_5177_1_461 :
    Nat :=
  Nat.add ec99905_5177_1_390 ec99905_5177_1_238

@[reducible] noncomputable def ec99905_5177_1_462 :
    Nat :=
  Nat.add ec99905_5177_1_283 ec99905_5177_1_368

@[reducible] noncomputable def ec99905_5177_1_463 :
    Nat :=
  Nat.add ec99905_5177_1_368 ec99905_5177_1_273

@[reducible] noncomputable def ec99905_5177_1_464 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_455

@[reducible] noncomputable def ec99905_5177_1_465 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_456

@[reducible] noncomputable def ec99905_5177_1_471 :
    Nat :=
  Nat.add ec99905_5177_1_346 ec99905_5177_1_325

@[reducible] noncomputable def ec99905_5177_1_472 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_461

@[reducible] noncomputable def ec99905_5177_1_473 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131070998)) ec99905_5177_1_462

@[reducible] noncomputable def ec99905_5177_1_474 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_471

@[reducible] noncomputable def ec99905_5177_1_476 :
    Nat :=
  Nat.add ec99905_5177_1_347 ec99905_5177_1_343

@[reducible] noncomputable def ec99905_5177_1_477 :
    Nat :=
  Nat.add ec99905_5177_1_359 ec99905_5177_1_340

@[reducible] noncomputable def ec99905_5177_1_478 :
    Nat :=
  Nat.add ec99905_5177_1_339 ec99905_5177_1_358

@[reducible] noncomputable def ec99905_5177_1_479 :
    Nat :=
  Nat.add ec99905_5177_1_419 ec99905_5177_1_240

@[reducible] noncomputable def ec99905_5177_1_480 :
    Nat :=
  ec99905_5177_1_9 ec99905_5177_1_477

@[reducible] noncomputable def ec99905_5177_1_481 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_476

@[reducible] noncomputable def ec99905_5177_1_482 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_478

@[reducible] noncomputable def ec99905_5177_1_483 :
    Nat :=
  Nat.add ec99905_5177_1_409 ec99905_5177_1_273

@[reducible] noncomputable def ec99905_5177_1_484 :
    Nat :=
  Nat.add ec99905_5177_1_367 ec99905_5177_1_361

@[reducible] noncomputable def ec99905_5177_1_485 :
    Nat :=
  Nat.add ec99905_5177_1_357 ec99905_5177_1_366

@[reducible] noncomputable def ec99905_5177_1_486 :
    Nat :=
  Nat.add ec99905_5177_1_404 ec99905_5177_1_299

@[reducible] noncomputable def ec99905_5177_1_487 :
    Nat :=
  Nat.add ec99905_5177_1_344 ec99905_5177_1_381

@[reducible] noncomputable def ec99905_5177_1_488 :
    Nat :=
  Nat.add ec99905_5177_1_306 ec99905_5177_1_415

@[reducible] noncomputable def ec99905_5177_1_489 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_486

@[reducible] noncomputable def ec99905_5177_1_490 :
    Nat :=
  ec99905_5177_1_2 ec99905_5177_1_484

@[reducible] noncomputable def ec99905_5177_1_491 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_485

@[reducible] noncomputable def ec99905_5177_1_492 :
    Nat :=
  Nat.add ec99905_5177_1_355 ec99905_5177_1_382

@[reducible] noncomputable def ec99905_5177_1_503 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_488

@[reducible] noncomputable def ec99905_5177_1_506 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99905_5177_1_492

@[reducible] noncomputable def ec99905_5177_1_507 :
    Nat :=
  Nat.add ec99905_5177_1_413 ec99905_5177_1_336

@[reducible] noncomputable def ec99905_5177_1_508 :
    Nat :=
  Nat.add ec99905_5177_1_373 ec99905_5177_1_382

@[reducible] noncomputable def ec99905_5177_1_509 :
    Nat :=
  Nat.add ec99905_5177_1_384 ec99905_5177_1_371

@[reducible] noncomputable def ec99905_5177_1_510 :
    Nat :=
  Nat.add ec99905_5177_1_365 ec99905_5177_1_409

@[reducible] noncomputable def ec99905_5177_1_511 :
    Nat :=
  Nat.add ec99905_5177_1_377 ec99905_5177_1_389

@[reducible] noncomputable def ec99905_5177_1_512 :
    Nat :=
  ec99905_5177_1_15 ec99905_5177_1_507

@[reducible] noncomputable def ec99905_5177_1_513 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_509

@[reducible] noncomputable def ec99905_5177_1_514 :
    Nat :=
  ec99905_5177_1_2 ec99905_5177_1_510

@[reducible] noncomputable def ec99905_5177_1_515 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_511

@[reducible] noncomputable def ec99905_5177_1_516 :
    Nat :=
  Nat.add ec99905_5177_1_383 ec99905_5177_1_399

@[reducible] noncomputable def ec99905_5177_1_517 :
    Nat :=
  Nat.add ec99905_5177_1_444 ec99905_5177_1_284

@[reducible] noncomputable def ec99905_5177_1_518 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_517

@[reducible] noncomputable def ec99905_5177_1_519 :
    Nat :=
  ec99905_5177_1_15 ec99905_5177_1_516

@[reducible] noncomputable def ec99905_5177_1_520 :
    Nat :=
  Nat.add ec99905_5177_1_408 ec99905_5177_1_393

@[reducible] noncomputable def ec99905_5177_1_521 :
    Nat :=
  Nat.add ec99905_5177_1_434 ec99905_5177_1_345

@[reducible] noncomputable def ec99905_5177_1_523 :
    Nat :=
  Nat.add ec99905_5177_1_449 ec99905_5177_1_317

@[reducible] noncomputable def ec99905_5177_1_524 :
    Nat :=
  Nat.add ec99905_5177_1_396 ec99905_5177_1_405

@[reducible] noncomputable def ec99905_5177_1_525 :
    Nat :=
  ec99905_5177_1_11 ec99905_5177_1_521

@[reducible] noncomputable def ec99905_5177_1_526 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec99905_5177_1_520

@[reducible] noncomputable def ec99905_5177_1_527 :
    Nat :=
  ec99905_5177_1_15 ec99905_5177_1_523

@[reducible] noncomputable def ec99905_5177_1_530 :
    Nat :=
  Nat.add ec99905_5177_1_400 ec99905_5177_1_425

@[reducible] noncomputable def ec99905_5177_1_534 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_530

@[reducible] noncomputable def ec99905_5177_1_537 :
    Nat :=
  Nat.add ec99905_5177_1_410 ec99905_5177_1_447

@[reducible] noncomputable def ec99905_5177_1_538 :
    Nat :=
  Nat.add ec99905_5177_1_446 ec99905_5177_1_412

@[reducible] noncomputable def ec99905_5177_1_539 :
    Nat :=
  Nat.add ec99905_5177_1_436 ec99905_5177_1_433

@[reducible] noncomputable def ec99905_5177_1_540 :
    Nat :=
  Nat.add ec99905_5177_1_363 ec99905_5177_1_483

@[reducible] noncomputable def ec99905_5177_1_541 :
    Nat :=
  Nat.add ec99905_5177_1_401 ec99905_5177_1_463

@[reducible] noncomputable def ec99905_5177_1_543 :
    Nat :=
  ec99905_5177_1_3 ec99905_5177_1_540

@[reducible] noncomputable def ec99905_5177_1_544 :
    Nat :=
  Nat.add ec99905_5177_1_472 ec99905_5177_1_411

@[reducible] noncomputable def ec99905_5177_1_545 :
    Nat :=
  Nat.add ec99905_5177_1_375 ec99905_5177_1_487

@[reducible] noncomputable def ec99905_5177_1_546 :
    Nat :=
  ec99905_5177_1_15 ec99905_5177_1_545

@[reducible] noncomputable def ec99905_5177_1_551 :
    Nat :=
  Nat.add ec99905_5177_1_465 ec99905_5177_1_460

@[reducible] noncomputable def ec99905_5177_1_554 :
    Nat :=
  Nat.add ec99905_5177_1_431 ec99905_5177_1_503

@[reducible] noncomputable def ec99905_5177_1_555 :
    Nat :=
  Nat.add ec99905_5177_1_391 ec99905_5177_1_524

@[reducible] noncomputable def ec99905_5177_1_557 :
    Nat :=
  ec99905_5177_1_0 ec99905_5177_1_555

@[reducible] noncomputable def ec99905_5177_1_559 :
    Nat :=
  Nat.add ec99905_5177_1_454 ec99905_5177_1_490

@[reducible] noncomputable def ec99905_5177_1_561 :
    Nat :=
  Nat.add ec99905_5177_1_481 ec99905_5177_1_480

@[reducible] noncomputable def ec99905_5177_1_563 :
    Nat :=
  Nat.add ec99905_5177_1_515 ec99905_5177_1_464

@[reducible] noncomputable def ec99905_5177_1_564 :
    Nat :=
  Nat.add ec99905_5177_1_457 ec99905_5177_1_525

@[reducible] noncomputable def ec99905_5177_1_565 :
    Nat :=
  Nat.add ec99905_5177_1_420 ec99905_5177_1_538

@[reducible] noncomputable def ec99905_5177_1_566 :
    Nat :=
  Nat.add ec99905_5177_1_513 ec99905_5177_1_489

@[reducible] noncomputable def ec99905_5177_1_567 :
    Nat :=
  Nat.add ec99905_5177_1_506 ec99905_5177_1_508

@[reducible] noncomputable def ec99905_5177_1_570 :
    Nat :=
  Nat.add ec99905_5177_1_443 ec99905_5177_1_541

@[reducible] noncomputable def ec99905_5177_1_572 :
    Nat :=
  Nat.add ec99905_5177_1_543 ec99905_5177_1_453

@[reducible] noncomputable def ec99905_5177_1_573 :
    Nat :=
  Nat.add ec99905_5177_1_526 ec99905_5177_1_512

@[reducible] noncomputable def ec99905_5177_1_574 :
    Nat :=
  Nat.add ec99905_5177_1_479 ec99905_5177_1_537

@[reducible] noncomputable def ec99905_5177_1_575 :
    Nat :=
  Nat.add ec99905_5177_1_519 ec99905_5177_1_527

@[reducible] noncomputable def ec99905_5177_1_578 :
    Nat :=
  Nat.add ec99905_5177_1_546 ec99905_5177_1_473

@[reducible] noncomputable def ec99905_5177_1_579 :
    Nat :=
  Nat.add ec99905_5177_1_442 ec99905_5177_1_551

@[reducible] noncomputable def ec99905_5177_1_585 :
    Nat :=
  Nat.add ec99905_5177_1_474 ec99905_5177_1_561

@[reducible] noncomputable def ec99905_5177_1_588 :
    Nat :=
  Nat.add ec99905_5177_1_482 ec99905_5177_1_563

@[reducible] noncomputable def ec99905_5177_1_602 :
    Nat :=
  Nat.add ec99905_5177_1_557 ec99905_5177_1_534

@[reducible] noncomputable def ec99905_5177_1_603 :
    Nat :=
  Nat.add ec99905_5177_1_491 ec99905_5177_1_566

@[reducible] noncomputable def ec99905_5177_1_604 :
    Nat :=
  Nat.add ec99905_5177_1_518 ec99905_5177_1_564

@[reducible] noncomputable def ec99905_5177_1_606 :
    Nat :=
  Nat.add ec99905_5177_1_554 ec99905_5177_1_544

@[reducible] noncomputable def ec99905_5177_1_608 :
    Nat :=
  Nat.add ec99905_5177_1_514 ec99905_5177_1_570

@[reducible] noncomputable def ec99905_5177_1_610 :
    Nat :=
  Nat.add ec99905_5177_1_539 ec99905_5177_1_565

@[reducible] noncomputable def ec99905_5177_1_632 :
    Nat :=
  Nat.add ec99905_5177_1_559 ec99905_5177_1_573

@[reducible] noncomputable def ec99905_5177_1_638 :
    Nat :=
  Nat.add ec99905_5177_1_575 ec99905_5177_1_578

@[reducible] noncomputable def ec99905_5177_1_654 :
    Nat :=
  Nat.add ec99905_5177_1_602 ec99905_5177_1_567

@[reducible] noncomputable def ec99905_5177_1_657 :
    Nat :=
  Nat.add ec99905_5177_1_603 ec99905_5177_1_579

@[reducible] noncomputable def ec99905_5177_1_659 :
    Nat :=
  Nat.add ec99905_5177_1_585 ec99905_5177_1_604

@[reducible] noncomputable def ec99905_5177_1_660 :
    Nat :=
  Nat.add ec99905_5177_1_572 ec99905_5177_1_632

@[reducible] noncomputable def ec99905_5177_1_663 :
    Nat :=
  Nat.add ec99905_5177_1_608 ec99905_5177_1_638

@[reducible] noncomputable def ec99905_5177_1_664 :
    Nat :=
  Nat.add ec99905_5177_1_588 ec99905_5177_1_654

@[reducible] noncomputable def ec99905_5981_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_15

@[reducible] noncomputable def ec99905_5981_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_15

@[reducible] noncomputable def ec99905_5981_1_31 :
    Nat :=
  ec99905_5981_1_23 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_34 :
    Nat :=
  ec99905_5981_1_27 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_33

@[reducible] noncomputable def ec99905_5981_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_33

@[reducible] noncomputable def ec99905_5981_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_45 :
    Nat :=
  ec99905_5981_1_27 ec99905_5981_1_4

@[reducible] noncomputable def ec99905_5981_1_48 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_5981_1_31

@[reducible] noncomputable def ec99905_5981_1_49 :
    Nat :=
  ec99905_5981_1_36 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_51 :
    Nat :=
  ec99905_5981_1_40 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_52 :
    Nat :=
  ec99905_5981_1_23 ec99905_5981_1_4

@[reducible] noncomputable def ec99905_5981_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_50

@[reducible] noncomputable def ec99905_5981_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_50

@[reducible] noncomputable def ec99905_5981_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_53

@[reducible] noncomputable def ec99905_5981_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_53

@[reducible] noncomputable def ec99905_5981_1_60 :
    Nat :=
  ec99905_5981_1_55 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_61 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5981_1_45

@[reducible] noncomputable def ec99905_5981_1_62 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_5981_1_49

@[reducible] noncomputable def ec99905_5981_1_64 :
    Nat :=
  ec99905_5981_1_40 ec99905_5981_1_5

@[reducible] noncomputable def ec99905_5981_1_65 :
    Nat :=
  ec99905_5981_1_54 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_68 :
    Nat :=
  ec99905_5981_1_56 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_70 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5981_1_65

@[reducible] noncomputable def ec99905_5981_1_71 :
    Nat :=
  ec99905_5981_1_55 ec99905_5981_1_9

@[reducible] noncomputable def ec99905_5981_1_72 :
    Nat :=
  ec99905_5981_1_57 ec99905_5981_1_1

@[reducible] noncomputable def ec99905_5981_1_73 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_5981_1_65

@[reducible] noncomputable def ec99905_5981_1_74 :
    Nat :=
  ec99905_5981_1_56 ec99905_5981_1_1

@[reducible] noncomputable def ec99905_5981_1_75 :
    Nat :=
  ec99905_5981_1_36 ec99905_5981_1_13

@[reducible] noncomputable def ec99905_5981_1_76 :
    Nat :=
  ec99905_5981_1_54 ec99905_5981_1_9

@[reducible] noncomputable def ec99905_5981_1_77 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_5981_1_60

@[reducible] noncomputable def ec99905_5981_1_79 :
    Nat :=
  ec99905_5981_1_40 ec99905_5981_1_13

@[reducible] noncomputable def ec99905_5981_1_80 :
    Nat :=
  ec99905_5981_1_57 ec99905_5981_1_20

@[reducible] noncomputable def ec99905_5981_1_81 :
    Nat :=
  Nat.add ec99905_5981_1_71 (nat_lit 0)

@[reducible] noncomputable def ec99905_5981_1_82 :
    Nat :=
  ec99905_5981_1_54 ec99905_5981_1_16

@[reducible] noncomputable def ec99905_5981_1_84 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_5981_1_75

@[reducible] noncomputable def ec99905_5981_1_85 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_5981_1_70

@[reducible] noncomputable def ec99905_5981_1_91 :
    Nat :=
  ec99905_5981_1_55 ec99905_5981_1_28

@[reducible] noncomputable def ec99905_5981_1_92 :
    Nat :=
  ec99905_5981_1_54 ec99905_5981_1_28

@[reducible] noncomputable def ec99905_5981_1_93 :
    Nat :=
  ec99905_5981_1_56 ec99905_5981_1_29

@[reducible] noncomputable def ec99905_5981_1_94 :
    Nat :=
  ec99905_5981_1_57 ec99905_5981_1_29

@[reducible] noncomputable def ec99905_5981_1_95 :
    Nat :=
  ec99905_5981_1_7 ec99905_5981_1_81

@[reducible] noncomputable def ec99905_5981_1_97 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_5981_1_91

@[reducible] noncomputable def ec99905_5981_1_98 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_5981_1_92

@[reducible] noncomputable def ec99905_5981_1_100 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_5981_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_99

@[reducible] noncomputable def ec99905_5981_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_99

@[reducible] noncomputable def ec99905_5981_1_104 :
    Real :=
  Real.exp ec99905_5981_1_100

@[reducible] noncomputable def ec99905_5981_1_106 :
    Nat :=
  ec99905_5981_1_103 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_107 :
    Nat :=
  ec99905_5981_1_102 (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5981_1_104

@[reducible] noncomputable def ec99905_5981_1_111 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_5981_1_107

@[reducible] noncomputable def ec99905_5981_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_5981_1_108

@[reducible] noncomputable def ec99905_5981_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_5981_1_108

@[reducible] noncomputable def ec99905_5981_1_115 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_2

@[reducible] noncomputable def ec99905_5981_1_116 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_2

@[reducible] noncomputable def ec99905_5981_1_117 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_5981_1_106

@[reducible] noncomputable def ec99905_5981_1_126 :
    Nat :=
  Nat.add ec99905_5981_1_62 ec99905_5981_1_79

@[reducible] noncomputable def ec99905_5981_1_127 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_14

@[reducible] noncomputable def ec99905_5981_1_128 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_14

@[reducible] noncomputable def ec99905_5981_1_129 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 147573952589676412927)) ec99905_5981_1_117

@[reducible] noncomputable def ec99905_5981_1_131 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_30

@[reducible] noncomputable def ec99905_5981_1_132 :
    Nat :=
  Nat.add ec99905_5981_1_84 ec99905_5981_1_64

@[reducible] noncomputable def ec99905_5981_1_133 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_30

@[reducible] noncomputable def ec99905_5981_1_134 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_5981_1_126

@[reducible] noncomputable def ec99905_5981_1_137 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_47

@[reducible] noncomputable def ec99905_5981_1_138 :
    Nat :=
  Nat.add ec99905_5981_1_68 ec99905_5981_1_94

@[reducible] noncomputable def ec99905_5981_1_139 :
    Nat :=
  Nat.add ec99905_5981_1_74 ec99905_5981_1_80

@[reducible] noncomputable def ec99905_5981_1_140 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_47

@[reducible] noncomputable def ec99905_5981_1_141 :
    Nat :=
  Nat.add ec99905_5981_1_77 ec99905_5981_1_82

@[reducible] noncomputable def ec99905_5981_1_142 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_59

@[reducible] noncomputable def ec99905_5981_1_143 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_59

@[reducible] noncomputable def ec99905_5981_1_144 :
    Nat :=
  Nat.add ec99905_5981_1_93 ec99905_5981_1_72

@[reducible] noncomputable def ec99905_5981_1_145 :
    Nat :=
  ec99905_5981_1_7 ec99905_5981_1_141

@[reducible] noncomputable def ec99905_5981_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_5981_1_35 ec99905_5981_1_112

@[reducible] noncomputable def ec99905_5981_1_147 :
    Nat :=
  Nat.add ec99905_5981_1_97 ec99905_5981_1_73

@[reducible] noncomputable def ec99905_5981_1_148 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_78

@[reducible] noncomputable def ec99905_5981_1_149 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_78

@[reducible] noncomputable def ec99905_5981_1_155 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_5981_1_148

@[reducible] noncomputable def ec99905_5981_1_156 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_5981_1_149

@[reducible] noncomputable def ec99905_5981_1_158 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_83

@[reducible] noncomputable def ec99905_5981_1_159 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_83

@[reducible] noncomputable def ec99905_5981_1_162 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_5981_1_147

@[reducible] noncomputable def ec99905_5981_1_165 :
    Nat :=
  ec99905_5981_1_102 ec99905_5981_1_90

@[reducible] noncomputable def ec99905_5981_1_166 :
    Nat :=
  ec99905_5981_1_103 ec99905_5981_1_90

@[reducible] noncomputable def ec99905_5981_1_175 :
    Nat :=
  Nat.add ec99905_5981_1_145 ec99905_5981_1_85

@[reducible] noncomputable def ec99905_5981_1_177 :
    Nat :=
  Nat.add ec99905_5981_1_116 ec99905_5981_1_137

@[reducible] noncomputable def ec99905_5981_1_178 :
    Nat :=
  Nat.add ec99905_5981_1_127 ec99905_5981_1_131

@[reducible] noncomputable def ec99905_5981_1_179 :
    Nat :=
  Nat.add ec99905_5981_1_95 ec99905_5981_1_162

@[reducible] noncomputable def ec99905_5981_1_182 :
    Nat :=
  Nat.add ec99905_5981_1_142 ec99905_5981_1_133

@[reducible] noncomputable def ec99905_5981_1_184 :
    Nat :=
  Nat.add ec99905_5981_1_111 ec99905_5981_1_166

@[reducible] noncomputable def ec99905_5981_1_185 :
    Nat :=
  Nat.add ec99905_5981_1_155 ec99905_5981_1_128

@[reducible] noncomputable def ec99905_5981_1_186 :
    Nat :=
  Nat.add ec99905_5981_1_139 ec99905_5981_1_144

@[reducible] noncomputable def ec99905_5981_1_187 :
    Nat :=
  ec99905_5981_1_0 ec99905_5981_1_184

@[reducible] noncomputable def ec99905_5981_1_194 :
    Nat :=
  Nat.add ec99905_5981_1_143 ec99905_5981_1_156

@[reducible] noncomputable def ec99905_5981_1_195 :
    Nat :=
  Nat.add ec99905_5981_1_159 ec99905_5981_1_149

@[reducible] noncomputable def ec99905_5981_1_196 :
    Nat :=
  ec99905_5981_1_0 ec99905_5981_1_195

@[reducible] noncomputable def ec99905_5981_1_197 :
    Nat :=
  Nat.add ec99905_5981_1_165 ec99905_5981_1_158

@[reducible] noncomputable def ec99905_5981_1_198 :
    Nat :=
  ec99905_5981_1_0 ec99905_5981_1_197

@[reducible] noncomputable def ec99905_5981_1_199 :
    Nat :=
  Nat.add ec99905_5981_1_178 ec99905_5981_1_115

@[reducible] noncomputable def ec99905_5981_1_201 :
    Nat :=
  Nat.add ec99905_5981_1_177 ec99905_5981_1_129

@[reducible] noncomputable def ec99905_5981_1_204 :
    Nat :=
  Nat.add ec99905_5981_1_140 ec99905_5981_1_182

@[reducible] noncomputable def ec99905_5981_1_220 :
    Nat :=
  Nat.add ec99905_5981_1_198 ec99905_5981_1_185

@[reducible] noncomputable def ec99905_5981_1_221 :
    Nat :=
  Nat.add ec99905_5981_1_194 ec99905_5981_1_196

@[reducible] noncomputable def ec99905_5981_1_223 :
    Nat :=
  Nat.add ec99905_5981_1_204 ec99905_5981_1_187

@[reducible] noncomputable def ec99905_5981_1_234 :
    Nat :=
  Nat.add ec99905_5981_1_201 ec99905_5981_1_220

@[reducible] noncomputable def ec99905_5981_1_235 :
    Nat :=
  Nat.add ec99905_5981_1_199 ec99905_5981_1_223

@[reducible] noncomputable def ec99905_5981_1_252 :
    Nat :=
  Nat.add ec99905_5981_1_221 ec99905_5981_1_235

@[reducible] noncomputable def ec99905_6225_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6761_1_29 :
    Real :=
  ec99905_6761_1_5 ec99905_6761_1_9

@[reducible] noncomputable def ec99905_7019_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_119 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_7019_1_121 :
    Real :=
  Real.exp ec99905_7019_1_119

@[reducible] noncomputable def ec99905_7019_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_7019_1_121

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1580546916352) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 24117248) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12058624) ec99905_8209_1_86

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8566_1_14

@[reducible] noncomputable def ec99905_8828_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_98 :
    Real :=
  ec99905_8828_1_12 ec99905_8828_1_59

@[reducible] noncomputable def ec99905_8828_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_222 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_8828_1_232 :
    Real :=
  Real.exp ec99905_8828_1_222

@[reducible] noncomputable def ec99905_8828_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_232

@[reducible] noncomputable def ec99905_9030_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9030_1_22

@[reducible] noncomputable def ec99905_9176_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1288284029321216) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_85 :
    Real :=
  ec99905_9176_1_15 ec99905_9176_1_40

@[reducible] noncomputable def ec99905_9176_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19657654272) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_214 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9176_1_219 :
    Real :=
  Real.exp ec99905_9176_1_214

@[reducible] noncomputable def ec99905_9176_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9176_1_219

@[reducible] noncomputable def ec99905_9416_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20069) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9642_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9642_1_13

@[reducible] noncomputable def ec99905_9724_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9724_1_20

@[reducible] noncomputable def ec99905_9818_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9818_1_13

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25000) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1637351424) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20000) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_158

@[reducible] noncomputable def ec99905_10398_1_351 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_172 ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10578_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_196 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_10578_1_203 :
    Real :=
  Real.exp ec99905_10578_1_196

@[reducible] noncomputable def ec99905_10578_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10578_1_203

@[reducible] noncomputable def ec99905_11045_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_11045_1_36

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout}
  {w : e.WorldData}

section Demo

@[reducible] noncomputable def ec12990_1245_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1245_1_14

@[reducible] noncomputable def ec12990_1337_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1337_1_32

@[reducible] noncomputable def ec12990_1337_1_45 :
    Real :=
  ec12990_1337_1_1 ec12990_1337_1_26

@[reducible] noncomputable def ec12990_1786_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_114 :
    Real :=
  ec12990_1786_1_12 ec12990_1786_1_54

@[reducible] noncomputable def ec12990_1786_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_251 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_1786_1_263 :
    Real :=
  Real.exp ec12990_1786_1_251

@[reducible] noncomputable def ec12990_1786_1_274 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_263

variable {M : Matrix e.B e.B ℂ}
  {T : Finset e.SampleIdx}

@[reducible] noncomputable def ec12990_2713_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_158 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_2713_1_167 :
    Real :=
  Real.exp ec12990_2713_1_158

@[reducible] noncomputable def ec12990_2713_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2713_1_167

@[reducible] noncomputable def ec12990_2926_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_3722_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262169) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_116 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_3722_1_118 :
    Real :=
  Real.exp ec12990_3722_1_116

@[reducible] noncomputable def ec12990_3722_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_3722_1_118

@[reducible] noncomputable def ec12990_3847_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_3847_1_22

end Demo

variable {z : e.SampleData}

/-! ## Amplification -/

variable {F U : ℝ}

@[reducible] noncomputable def ec12990_5829_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_6413_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_6413_1_13

@[reducible] noncomputable def ec12990_6844_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_123 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_6844_1_125 :
    Real :=
  Real.exp ec12990_6844_1_123

@[reducible] noncomputable def ec12990_6844_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6844_1_125

@[reducible] noncomputable def ec12990_7330_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 72535549176877750481321984) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1106804644422573096960) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_126 :
    Real → Real :=
  fun (U : Real) ↦ ec12990_7330_1_64 U ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_151 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7330_1_154 :
    Real :=
  Real.exp ec12990_7330_1_151

@[reducible] noncomputable def ec12990_7330_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7330_1_154

@[reducible] noncomputable def ec12990_7543_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_7543_1_24

@[reducible] noncomputable def ec12990_7844_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_91 :
    Real :=
  ec12990_7844_1_21 ec12990_7844_1_59

@[reducible] noncomputable def ec12990_7844_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_184 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7844_1_197 :
    Real :=
  Real.exp ec12990_7844_1_184

@[reducible] noncomputable def ec12990_7844_1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7844_1_197

@[reducible] noncomputable def ec12990_8035_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_8035_1_12

@[reducible] noncomputable def ec12990_8766_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_8766_1_13

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout}
  {w w' : e.WorldData}
  {z z' : e.SampleData}
  {t r : ℝ}
  {K : Type}
  [NormedField K]
  [CharZero K]

@[reducible] noncomputable def ec48820_1754_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48820_1754_1_12

@[reducible] noncomputable def ec48820_2358_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48820_2358_1_35

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {e : Layout}
  {w : e.WorldData}
  {z : e.SampleData}
  {t r : ℝ}

@[reducible] noncomputable def ec23643_5585_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1993) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60063724) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60063744) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_6442_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_6442_1_13

@[reducible] noncomputable def ec23643_6659_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_7481_1_5 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_22 :
    Real :=
  ec23643_7481_1_5 (nat_lit 4)

@[reducible] noncomputable def ec23643_7481_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_24 :
    Real :=
  ec23643_7481_1_5 (nat_lit 2)

@[reducible] noncomputable def ec23643_7481_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_177 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_7481_1_183 :
    Real :=
  Real.exp ec23643_7481_1_177

@[reducible] noncomputable def ec23643_7481_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_179

@[reducible] noncomputable def ec23643_7481_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_183

@[reducible] noncomputable def ec23643_7481_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_215 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_78 ec23643_7481_1_217

@[reducible] noncomputable def ec23643_8471_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec23643_8471_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_8471_1_23

@[reducible] noncomputable def ec23643_8471_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec23643_8471_1_22

@[reducible] noncomputable def ec23643_8471_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_8471_1_24

@[reducible] noncomputable def ec23643_8471_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 23823644403) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1421) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2317) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18612224) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_8471_1_83

@[reducible] noncomputable def ec23643_8471_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_8471_1_77

@[reducible] noncomputable def ec23643_8471_1_283 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_8471_1_284 :
    Real :=
  Real.exp ec23643_8471_1_283

@[reducible] noncomputable def ec23643_8471_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_276

@[reducible] noncomputable def ec23643_8471_1_293 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_275

@[reducible] noncomputable def ec23643_8471_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_284

@[reducible] noncomputable def ec23643_8471_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_305 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_311 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_312 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec23643_8471_1_292

@[reducible] noncomputable def ec23643_8471_1_313 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_387 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_8471_1_99 ec23643_8471_1_313

/-! ## The mobile obstruction -/

@[reducible] noncomputable def ec23643_11235_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_57 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_29 d)

@[reducible] noncomputable def ec23643_11235_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_104 :
    Real :=
  @ec23643_11235_1_2 (@ec23643_11235_1_27 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec23643_11235_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18612224) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551615) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_11235_1_106

@[reducible] noncomputable def ec23643_11235_1_184 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_29 d) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_306 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_291 d)

@[reducible] noncomputable def ec23643_11235_1_308 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_11235_1_314 :
    Real :=
  Real.exp ec23643_11235_1_308

@[reducible] noncomputable def ec23643_11235_1_318 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@ec23643_11235_1_2 (@ec23643_11235_1_27 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec23643_11235_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_11235_1_314

@[reducible] noncomputable def ec23643_11235_1_330 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_11235_1_314

@[reducible] noncomputable def ec23643_11235_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_343 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_344 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_346 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_101 ec23643_11235_1_342

@[reducible] noncomputable def ec23643_11235_1_501 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_330 ec23643_11235_1_345

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_SplitDrop
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The drop after splitting

Here we use the **p-adic** smallness of the values in the trial.

* The graph samples belong to a hyperplane, varying the point of the hyperplane
  independently at each sample.
* Good grid: detect order n^(r+1) different hyperplanes using stability and the
  definition of W. Here r is the rank of the quotient by W'.
* Over p, apply the splitting bridge and choose new hyperplane samples to fit
  the de Rham change, up to a tiny error. The new hyperplanes must contain W'.
* Terminal: for the new hyperplane samples we can only detect order n^r different
  hyperplanes.

This produces an impossible drop at the mobile sensor.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Trial

open Mobile Filter Matrix Box
open Arith
open Real (exp log)

/-! ## Uniformity conventions and bounds -/

variable {p : ℕ}
  [Fact p.Prime]
  {K : IntermediateField ℚ ℂ}
  {I : Type}
  [Fintype I]
  {d : I →₀ ℕ}
  {r : ℕ}
  {c : Config}

/-! ## Terminal planes -/

section Lift

variable {n : ℕ} [NeZero n]

def stdLift {B : Type} (x : B → ZMod n) : B → ℤ := fun i => (x i).val

end Lift

/-! ## Sample bridge -/

/-! ## Good grid -/

abbrev Grid (n r : ℕ) := Fin n × (Fin r → Fin n)

/-! ## Choosing the scales -/

structure Levels (p b r s k n : ℕ) : Prop where
  many : 200 * b * k ≤ n ^ (r+1)
  few : (n : ℝ)^r ≤ (k : ℝ) ^ (1 - (s : ℝ)⁻¹)
  coprime : n.Coprime p
  minN : exp ((s : ℝ)^250) ≤ n
  minK : exp ((s : ℝ)^1000) ≤ k
  logN : log n ≤ exp s
  logK : log k ≤ exp s

end OAI.NumberTheory.Transcendence.PadicLogarithms.Trial
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

/-! ## Explicit-layer API -/

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end

section -- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace Fermion

open Matrix Finset

noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end


