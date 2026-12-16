-- Prove2me | Definitions.hex_22.hex_4a.Def_OAIQ844VE397
-- name    : OAIQ844VE397
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:53:32.644166+00:00
-- url     : https://prove2.me/theorems/224aad25-bd99-5ffc-9ec6-9f8ef7eb8ab5
-- title:
--   Definitions bundle OAIQ844VE397 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 416 declarations of OpenAI's Lean: 144 definitions and 272 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_274`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_299` and 104 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE376`, `OAIQ844VE388`, `OAIQ844VE389`, `OAIQ844VE390` and `OAIQ844VE391` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE406`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_26.Def_OAIQ844VE376
import Definitions.hex_f2.hex_f4.Def_OAIQ844VE388
import Definitions.hex_75.hex_91.Def_OAIQ844VE389
import Definitions.hex_fc.hex_a7.Def_OAIQ844VE390
import Definitions.hex_6a.hex_8e.Def_OAIQ844VE391

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

@[reducible] noncomputable def ec98438_982_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_982_1_72

@[reducible] noncomputable def ec98438_982_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_982_1_72

@[reducible] noncomputable def ec98438_982_1_75 :
    Nat :=
  ec98438_982_1_74 (nat_lit 1)

@[reducible] noncomputable def ec98438_982_1_76 :
    Nat :=
  ec98438_982_1_73 (nat_lit 1)

@[reducible] noncomputable def ec98438_982_1_78 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_7

@[reducible] noncomputable def ec98438_982_1_79 :
    Nat :=
  Nat.mul (nat_lit 3) ec98438_982_1_76

@[reducible] noncomputable def ec98438_982_1_80 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_7

@[reducible] noncomputable def ec98438_982_1_82 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_22

@[reducible] noncomputable def ec98438_982_1_83 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec98438_982_1_80

@[reducible] noncomputable def ec98438_982_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec98438_982_1_80

@[reducible] noncomputable def ec98438_982_1_85 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_22

@[reducible] noncomputable def ec98438_982_1_86 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec98438_982_1_78

@[reducible] noncomputable def ec98438_982_1_88 :
    Nat :=
  Nat.mul (nat_lit 4) ec98438_982_1_85

@[reducible] noncomputable def ec98438_982_1_89 :
    Nat :=
  Nat.mul (nat_lit 65536) ec98438_982_1_82

@[reducible] noncomputable def ec98438_982_1_91 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_35

@[reducible] noncomputable def ec98438_982_1_92 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_35

@[reducible] noncomputable def ec98438_982_1_94 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638369996854271)) ec98438_982_1_84

@[reducible] noncomputable def ec98438_982_1_96 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_44

@[reducible] noncomputable def ec98438_982_1_97 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_44

@[reducible] noncomputable def ec98438_982_1_99 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_52

@[reducible] noncomputable def ec98438_982_1_100 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_52

@[reducible] noncomputable def ec98438_982_1_104 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_56

@[reducible] noncomputable def ec98438_982_1_106 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_56

@[reducible] noncomputable def ec98438_982_1_110 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_61

@[reducible] noncomputable def ec98438_982_1_111 :
    Nat :=
  Nat.mul (nat_lit 10) ec98438_982_1_104

@[reducible] noncomputable def ec98438_982_1_112 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_61

@[reducible] noncomputable def ec98438_982_1_113 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_63

@[reducible] noncomputable def ec98438_982_1_115 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_63

@[reducible] noncomputable def ec98438_982_1_117 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_65

@[reducible] noncomputable def ec98438_982_1_120 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_65

@[reducible] noncomputable def ec98438_982_1_122 :
    Nat :=
  ec98438_982_1_73 ec98438_982_1_69

@[reducible] noncomputable def ec98438_982_1_123 :
    Nat :=
  ec98438_982_1_74 ec98438_982_1_69

@[reducible] noncomputable def ec98438_982_1_129 :
    Nat :=
  Nat.add ec98438_982_1_75 ec98438_982_1_88

theorem ec98438_982_1_132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_982_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127

theorem ec98438_982_1_133 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_982_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127

@[reducible] noncomputable def ec98438_982_1_134 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49151)) ec98438_982_1_129

@[reducible] noncomputable def ec98438_982_1_135 :
    Nat :=
  Nat.add ec98438_982_1_86 ec98438_982_1_96

@[reducible] noncomputable def ec98438_982_1_137 :
    Nat :=
  Nat.add ec98438_982_1_99 ec98438_982_1_83

@[reducible] noncomputable def ec98438_982_1_138 :
    Nat :=
  ec98438_982_1_9 ec98438_982_1_135

@[reducible] noncomputable def ec98438_982_1_139 :
    Nat :=
  Nat.add ec98438_982_1_97 ec98438_982_1_99

@[reducible] noncomputable def ec98438_982_1_141 :
    Nat :=
  Nat.add ec98438_982_1_91 ec98438_982_1_112

@[reducible] noncomputable def ec98438_982_1_142 :
    Nat :=
  ec98438_982_1_9 ec98438_982_1_139

@[reducible] noncomputable def ec98438_982_1_143 :
    Nat :=
  Nat.add ec98438_982_1_123 ec98438_982_1_79

@[reducible] noncomputable def ec98438_982_1_144 :
    Nat :=
  Nat.add ec98438_982_1_100 ec98438_982_1_106

@[reducible] noncomputable def ec98438_982_1_145 :
    Nat :=
  ec98438_982_1_8 ec98438_982_1_141

@[reducible] noncomputable def ec98438_982_1_147 :
    Nat :=
  Nat.add ec98438_982_1_117 ec98438_982_1_92

@[reducible] noncomputable def ec98438_982_1_148 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163839)) ec98438_982_1_144

@[reducible] noncomputable def ec98438_982_1_149 :
    Nat :=
  ec98438_982_1_8 ec98438_982_1_143

@[reducible] noncomputable def ec98438_982_1_150 :
    Nat :=
  ec98438_982_1_8 ec98438_982_1_147

@[reducible] noncomputable def ec98438_982_1_151 :
    Nat :=
  Nat.add ec98438_982_1_110 ec98438_982_1_115

@[reducible] noncomputable def ec98438_982_1_152 :
    Nat :=
  Nat.add ec98438_982_1_113 ec98438_982_1_111

@[reducible] noncomputable def ec98438_982_1_153 :
    Nat :=
  ec98438_982_1_8 ec98438_982_1_152

@[reducible] noncomputable def ec98438_982_1_154 :
    Nat :=
  ec98438_982_1_8 ec98438_982_1_151

@[reducible] noncomputable def ec98438_982_1_155 :
    Nat :=
  Nat.add ec98438_982_1_122 ec98438_982_1_120

@[reducible] noncomputable def ec98438_982_1_156 :
    Nat :=
  ec98438_982_1_8 ec98438_982_1_155

@[reducible] noncomputable def ec98438_982_1_157 :
    Nat :=
  Nat.add ec98438_982_1_89 ec98438_982_1_137

@[reducible] noncomputable def ec98438_982_1_158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec98438_982_1_157

@[reducible] noncomputable def ec98438_982_1_159 :
    Nat :=
  Nat.add ec98438_982_1_94 ec98438_982_1_142

@[reducible] noncomputable def ec98438_982_1_161 :
    Nat :=
  Nat.add ec98438_982_1_134 ec98438_982_1_145

theorem ec98438_982_1_162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec98438_982_1_126 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec98438_982_1_109 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98438_982_1_126 g) (ec98438_982_1_109 g) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98438_982_1_29 (ec98438_982_1_109 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec98438_982_1_163 :
    Nat :=
  Nat.add ec98438_982_1_138 ec98438_982_1_150

@[reducible] noncomputable def ec98438_982_1_167 :
    Nat :=
  Nat.add ec98438_982_1_156 ec98438_982_1_153

@[reducible] noncomputable def ec98438_982_1_169 :
    Nat :=
  Nat.add ec98438_982_1_158 ec98438_982_1_159

@[reducible] noncomputable def ec98438_982_1_170 :
    Nat :=
  Nat.add ec98438_982_1_149 ec98438_982_1_161

@[reducible] noncomputable def ec98438_982_1_171 :
    Nat :=
  Nat.add ec98438_982_1_148 ec98438_982_1_163

@[reducible] noncomputable def ec98438_982_1_173 :
    Nat :=
  Nat.add ec98438_982_1_154 ec98438_982_1_167

@[reducible] noncomputable def ec98438_982_1_177 :
    Nat :=
  Nat.add ec98438_982_1_169 ec98438_982_1_171

theorem ec98438_982_1_178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_72 (ec98438_982_1_176 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)

theorem ec98438_982_1_179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)

theorem ec98438_982_1_180 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_982_1_72 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)

theorem ec98438_982_1_182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_982_1_72 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)

theorem ec98438_982_1_183 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98438_982_1_181 g)

theorem ec98438_982_1_184 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98438_982_1_181 g)

theorem ec98438_982_1_186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98438_982_1_181 g)

theorem ec98438_982_1_187 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98438_982_1_181 g)

theorem ec98438_982_1_188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98438_982_1_181 g)

theorem ec98438_982_1_189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98438_982_1_181 g)

theorem ec98438_982_1_190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98438_982_1_181 g)

@[reducible] noncomputable def ec98438_982_1_191 :
    Nat :=
  Nat.add ec98438_982_1_173 ec98438_982_1_170

theorem ec98438_982_1_192 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_69 (ec98438_982_1_175 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_69 (ec98438_982_1_108 g) (ec98438_982_1_175 g) (ec98438_982_1_178 g)

theorem ec98438_982_1_193 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_982_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127 (Nat.add ec98438_982_1_54 ec98438_982_1_67) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_982_1_101 (nat_lit 0) (ec98438_982_1_30 ec98438_982_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec98438_982_1_130) (ec98438_982_1_132 ec98438_982_1_6 ec98438_982_1_101 ec98438_982_1_50 ec98438_982_1_131) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98438_982_1_130 ec98438_982_1_54 ec98438_982_1_67 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98438_982_1_130 ec98438_982_1_42 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98438_982_1_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_982_1_29 (nat_lit 0) ec98438_982_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec98438_982_1_130) (ec98438_982_1_133 (nat_lit 1) ec98438_982_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec98438_982_1_165) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98438_982_1_130 ec98438_982_1_41 ec98438_982_1_101 ec98438_982_1_45 ec98438_982_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98438_982_1_130 ec98438_982_1_29 ec98438_982_1_36 (nat_lit 10000000000) (ec98438_982_1_132 (nat_lit 1) ec98438_982_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec98438_982_1_165)) (ec98438_982_1_133 ec98438_982_1_6 ec98438_982_1_101 ec98438_982_1_50 ec98438_982_1_131) ec98438_982_1_146))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec98438_982_1_194 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_65 (ec98438_982_1_174 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_65 (ec98438_982_1_114 g) (ec98438_982_1_174 g) (ec98438_982_1_192 g)

theorem ec98438_982_1_195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_63 (ec98438_982_1_172 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_63 (ec98438_982_1_90 g) (ec98438_982_1_172 g) (ec98438_982_1_194 g)

theorem ec98438_982_1_196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_61 (ec98438_982_1_168 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_61 (ec98438_982_1_98 g) (ec98438_982_1_168 g) (ec98438_982_1_195 g)

theorem ec98438_982_1_197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_56 (ec98438_982_1_166 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_56 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_982_1_166 g) (ec98438_982_1_196 g)

theorem ec98438_982_1_199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_52 (ec98438_982_1_164 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec98438_982_1_164 g) (ec98438_982_1_197 g)

theorem ec98438_982_1_200 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_44 (ec98438_982_1_160 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_44 ec98438_982_1_101 (ec98438_982_1_160 g) (ec98438_982_1_199 g)

theorem ec98438_982_1_201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_35 (ec98438_982_1_124 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_35 (ec98438_982_1_128 g) (ec98438_982_1_124 g) (ec98438_982_1_200 g)

theorem ec98438_982_1_202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_22 (ec98438_982_1_103 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_22 (ec98438_982_1_16 g) (ec98438_982_1_103 g) (ec98438_982_1_201 g)

theorem ec98438_982_1_203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)) ec98438_982_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_982_1_72 ec98438_982_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_180 g ec98438_982_1_7 ec98438_982_1_29 (ec98438_982_1_77 g) (ec98438_982_1_202 g)

theorem ec98438_982_1_204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) ec98438_982_1_7 (ec98438_982_1_77 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_179 g ec98438_982_1_7 ec98438_982_1_29 (ec98438_982_1_77 g) (ec98438_982_1_202 g)

theorem ec98438_982_1_205 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.mul (Nat.succ (nat_lit 16383)) ec98438_982_1_143) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_186 g ec98438_982_1_143 Bool.false (nat_lit 16383) (ec98438_982_1_188 g (ec98438_982_1_108 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec98438_982_1_70 g)) ec98438_982_1_123 ec98438_982_1_79 (ec98438_982_1_182 g ec98438_982_1_69 (ec98438_982_1_108 g) (ec98438_982_1_175 g) (ec98438_982_1_178 g)) (ec98438_982_1_183 g (ec98438_982_1_70 g) ec98438_982_1_76 (nat_lit 3) (ec98438_982_1_180 g (nat_lit 1) (ec98438_982_1_70 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553480003276788)) (ec98438_982_1_204 g))) (ec98438_982_1_87 g).2.1)

theorem ec98438_982_1_209 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_161 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_149 ec98438_982_1_161) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_149 ec98438_982_1_161 Bool.false Bool.true (ec98438_982_1_205 g)

theorem ec98438_982_1_215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_156 ec98438_982_1_153) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_156 ec98438_982_1_153 Bool.false Bool.false (ec98438_982_1_186 g ec98438_982_1_155 Bool.false (nat_lit 16383) (ec98438_982_1_190 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_982_1_108 g)) (ec98438_982_1_114 g) ec98438_982_1_122 ec98438_982_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec98438_982_1_181 g) (ec98438_982_1_108 g) ec98438_982_1_122 (ec98438_982_1_180 g ec98438_982_1_69 (ec98438_982_1_108 g) (ec98438_982_1_175 g) (ec98438_982_1_178 g))) (ec98438_982_1_180 g ec98438_982_1_65 (ec98438_982_1_114 g) (ec98438_982_1_174 g) (ec98438_982_1_192 g)) (ec98438_982_1_107 g).1)) (ec98438_982_1_186 g ec98438_982_1_152 Bool.false (nat_lit 16383) (ec98438_982_1_188 g (ec98438_982_1_90 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) ec98438_982_1_113 ec98438_982_1_111 (ec98438_982_1_182 g ec98438_982_1_63 (ec98438_982_1_90 g) (ec98438_982_1_172 g) (ec98438_982_1_194 g)) (ec98438_982_1_187 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_982_1_104 (nat_lit 10) (ec98438_982_1_182 g ec98438_982_1_56 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_982_1_166 g) (ec98438_982_1_196 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98438_982_1_90 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98438_982_1_71 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98438_982_1_64 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))

theorem ec98438_982_1_217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec98438_982_1_70 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec98438_982_1_16 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_75 ec98438_982_1_88) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_188 g (ec98438_982_1_70 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec98438_982_1_16 g)) ec98438_982_1_75 ec98438_982_1_88 (ec98438_982_1_182 g (nat_lit 1) (ec98438_982_1_70 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553480003276788)) (ec98438_982_1_204 g)) (ec98438_982_1_183 g (ec98438_982_1_16 g) ec98438_982_1_85 (nat_lit 4) (ec98438_982_1_180 g ec98438_982_1_22 (ec98438_982_1_16 g) (ec98438_982_1_103 g) (ec98438_982_1_201 g)))

theorem ec98438_982_1_218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_75 ec98438_982_1_88) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_217 g (ec98438_982_1_55 g).2.1

theorem ec98438_982_1_219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.mul (Nat.succ (nat_lit 49151)) ec98438_982_1_129) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_186 g ec98438_982_1_129 Bool.false (nat_lit 49151) (ec98438_982_1_218 g)

theorem ec98438_982_1_220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_145 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_134 ec98438_982_1_145) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_134 ec98438_982_1_145 Bool.false Bool.true (ec98438_982_1_219 g)

theorem ec98438_982_1_225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_154 ec98438_982_1_167) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_154 ec98438_982_1_167 Bool.false Bool.false (ec98438_982_1_186 g ec98438_982_1_151 Bool.false (nat_lit 16383) (ec98438_982_1_188 g (ec98438_982_1_98 g) (ec98438_982_1_90 g) ec98438_982_1_110 ec98438_982_1_115 (ec98438_982_1_182 g ec98438_982_1_61 (ec98438_982_1_98 g) (ec98438_982_1_168 g) (ec98438_982_1_195 g)) (ec98438_982_1_180 g ec98438_982_1_63 (ec98438_982_1_90 g) (ec98438_982_1_172 g) (ec98438_982_1_194 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98438_982_1_90 g)).2)) (ec98438_982_1_215 g)

theorem ec98438_982_1_227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_170 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_173 ec98438_982_1_170) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_173 ec98438_982_1_170 Bool.false Bool.true (ec98438_982_1_225 g)

@[reducible] noncomputable def ec98438_1632_1_88 :
    Nat :=
  ec98438_1632_1_69 ec98438_1632_1_12

@[reducible] noncomputable def ec98438_1632_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec98438_1632_1_76

theorem ec98438_1632_1_111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_56 g v T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_58 g v i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_56 g v T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_58 g v i) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_58 g v i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_58 g v i))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)).2.2.2.2.2

theorem ec98438_1632_1_115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_58 g v i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_56 g v T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_58 g v i) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_58 g v i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_58 g v i)))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ (ec98438_1632_1_111 g v T i).2

theorem ec98438_1632_1_145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) {b c : Real}, @Eq.{1} Real (ec98438_1632_1_139 g v T i) b → @Eq.{1} Real b c → @Eq.{1} Real (ec98438_1632_1_139 g v T i) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @Eq.trans.{1} Real (ec98438_1632_1_139 g v T i)

@[reducible] noncomputable def ec98438_1632_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146

@[reducible] noncomputable def ec98438_1632_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146

@[reducible] noncomputable def ec98438_1632_1_153 :
    Nat :=
  ec98438_1632_1_148 (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_154 :
    Nat :=
  ec98438_1632_1_147 (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_169 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_18

@[reducible] noncomputable def ec98438_1632_1_170 :
    Nat :=
  Nat.add (nat_lit 0) ec98438_1632_1_153

@[reducible] noncomputable def ec98438_1632_1_171 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_18

@[reducible] noncomputable def ec98438_1632_1_173 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec98438_1632_1_154

@[reducible] noncomputable def ec98438_1632_1_174 :
    Nat :=
  Nat.mul (nat_lit 70) ec98438_1632_1_153

@[reducible] noncomputable def ec98438_1632_1_182 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_33

@[reducible] noncomputable def ec98438_1632_1_183 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_33

@[reducible] noncomputable def ec98438_1632_1_187 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 139999999999929)) ec98438_1632_1_170

@[reducible] noncomputable def ec98438_1632_1_188 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_50

@[reducible] noncomputable def ec98438_1632_1_189 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_50

theorem ec98438_1632_1_195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_157 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_157 g) → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_157 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_157 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_157 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_157 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_157 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_157 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_157 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_157 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_157 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_157 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_197 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_64

@[reducible] noncomputable def ec98438_1632_1_199 :
    Nat :=
  Nat.mul (nat_lit 1) ec98438_1632_1_189

@[reducible] noncomputable def ec98438_1632_1_200 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_64

@[reducible] noncomputable def ec98438_1632_1_202 :
    Nat :=
  Nat.mul (nat_lit 100) ec98438_1632_1_188

@[reducible] noncomputable def ec98438_1632_1_203 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_73

@[reducible] noncomputable def ec98438_1632_1_211 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_73

@[reducible] noncomputable def ec98438_1632_1_214 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_87

@[reducible] noncomputable def ec98438_1632_1_215 :
    Nat :=
  Nat.add ec98438_1632_1_91 ec98438_1632_1_144

@[reducible] noncomputable def ec98438_1632_1_222 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_87

@[reducible] noncomputable def ec98438_1632_1_228 :
    Nat :=
  Nat.mul (nat_lit 160) ec98438_1632_1_214

@[reducible] noncomputable def ec98438_1632_1_229 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_98

@[reducible] noncomputable def ec98438_1632_1_230 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_98

@[reducible] noncomputable def ec98438_1632_1_233 :
    Nat :=
  Nat.mul (nat_lit 300) ec98438_1632_1_222

@[reducible] noncomputable def ec98438_1632_1_234 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_102

@[reducible] noncomputable def ec98438_1632_1_235 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_102

theorem ec98438_1632_1_239 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_217 g T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_217 g T) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_217 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_217 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_217 g T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_217 g T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_217 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_217 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_217 g T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_217 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_217 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_217 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_242 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_105

@[reducible] noncomputable def ec98438_1632_1_243 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_105

@[reducible] noncomputable def ec98438_1632_1_247 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_117

@[reducible] noncomputable def ec98438_1632_1_249 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_117

@[reducible] noncomputable def ec98438_1632_1_256 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_125

@[reducible] noncomputable def ec98438_1632_1_257 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_125

@[reducible] noncomputable def ec98438_1632_1_266 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_136

@[reducible] noncomputable def ec98438_1632_1_271 :
    Nat :=
  ec98438_1632_1_148 ec98438_1632_1_140

@[reducible] noncomputable def ec98438_1632_1_274 :
    Nat :=
  ec98438_1632_1_147 ec98438_1632_1_140

@[reducible] noncomputable def ec98438_1632_1_295 :
    Nat :=
  Nat.add ec98438_1632_1_202 ec98438_1632_1_174

@[reducible] noncomputable def ec98438_1632_1_299 :
    Nat :=
  Nat.add ec98438_1632_1_173 ec98438_1632_1_211

@[reducible] noncomputable def ec98438_1632_1_301 :
    Nat :=
  ec98438_1632_1_181 ec98438_1632_1_216

@[reducible] noncomputable def ec98438_1632_1_303 :
    Nat :=
  ec98438_1632_1_2 ec98438_1632_1_299

@[reducible] noncomputable def ec98438_1632_1_304 :
    Nat :=
  Nat.add ec98438_1632_1_230 ec98438_1632_1_171

@[reducible] noncomputable def ec98438_1632_1_305 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_304

@[reducible] noncomputable def ec98438_1632_1_309 :
    Nat :=
  Nat.add ec98438_1632_1_169 ec98438_1632_1_249

@[reducible] noncomputable def ec98438_1632_1_310 :
    Nat :=
  Nat.add ec98438_1632_1_203 ec98438_1632_1_214

@[reducible] noncomputable def ec98438_1632_1_313 :
    Nat :=
  ec98438_1632_1_2 ec98438_1632_1_310

@[reducible] noncomputable def ec98438_1632_1_315 :
    Nat :=
  Nat.add ec98438_1632_1_228 ec98438_1632_1_229

@[reducible] noncomputable def ec98438_1632_1_316 :
    Nat :=
  Nat.add ec98438_1632_1_197 ec98438_1632_1_256

@[reducible] noncomputable def ec98438_1632_1_318 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_315

@[reducible] noncomputable def ec98438_1632_1_319 :
    Nat :=
  Nat.add ec98438_1632_1_243 ec98438_1632_1_233

@[reducible] noncomputable def ec98438_1632_1_322 :
    Nat :=
  Nat.add ec98438_1632_1_235 ec98438_1632_1_242

@[reducible] noncomputable def ec98438_1632_1_324 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_319

@[reducible] noncomputable def ec98438_1632_1_326 :
    Nat :=
  Nat.add ec98438_1632_1_234 ec98438_1632_1_247

@[reducible] noncomputable def ec98438_1632_1_327 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_322

@[reducible] noncomputable def ec98438_1632_1_331 :
    Nat :=
  Nat.add ec98438_1632_1_274 ec98438_1632_1_257

@[reducible] noncomputable def ec98438_1632_1_339 :
    Nat :=
  Nat.add ec98438_1632_1_187 ec98438_1632_1_313

theorem ec98438_1632_1_342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec98438_1632_1_195 g T).1 (ec98438_1632_1_166 g).1 (ec98438_1632_1_269 T hT)

@[reducible] noncomputable def ec98438_1632_1_345 :
    Nat :=
  Nat.add ec98438_1632_1_182 ec98438_1632_1_316

@[reducible] noncomputable def ec98438_1632_1_346 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_345

@[reducible] noncomputable def ec98438_1632_1_349 :
    Nat :=
  Nat.add ec98438_1632_1_200 ec98438_1632_1_326

@[reducible] noncomputable def ec98438_1632_1_352 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_349

@[reducible] noncomputable def ec98438_1632_1_353 :
    Nat :=
  Nat.add ec98438_1632_1_309 ec98438_1632_1_271

@[reducible] noncomputable def ec98438_1632_1_356 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_353

@[reducible] noncomputable def ec98438_1632_1_361 :
    Nat :=
  Nat.add ec98438_1632_1_331 ec98438_1632_1_266

@[reducible] noncomputable def ec98438_1632_1_362 :
    Nat :=
  ec98438_1632_1_4 ec98438_1632_1_361

theorem ec98438_1632_1_364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec98438_1632_1_239 g T).1 (ec98438_1632_1_342 g T hT) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_pos g)

@[reducible] noncomputable def ec98438_1632_1_366 :
    Nat :=
  Nat.add ec98438_1632_1_305 ec98438_1632_1_318

@[reducible] noncomputable def ec98438_1632_1_370 :
    Nat :=
  Nat.add ec98438_1632_1_295 ec98438_1632_1_339

@[reducible] noncomputable def ec98438_1632_1_378 :
    Nat :=
  Nat.add ec98438_1632_1_324 ec98438_1632_1_356

theorem ec98438_1632_1_384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_67 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)

theorem ec98438_1632_1_385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_381 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_381 g v T i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98438_1632_1_381 g v T i)

theorem ec98438_1632_1_386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98438_1632_1_381 g v T i)

@[reducible] noncomputable def ec98438_1632_1_388 :
    Nat :=
  Nat.add ec98438_1632_1_303 ec98438_1632_1_366

theorem ec98438_1632_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) ec98438_1632_1_172 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_172 l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_386 g v T i ec98438_1632_1_172

@[reducible] noncomputable def ec98438_1632_1_395 :
    Nat :=
  Nat.add ec98438_1632_1_362 ec98438_1632_1_346

@[reducible] noncomputable def ec98438_1632_1_398 :
    Nat :=
  Nat.add ec98438_1632_1_327 ec98438_1632_1_378

@[reducible] noncomputable def ec98438_1632_1_407 :
    Nat :=
  Nat.add ec98438_1632_1_352 ec98438_1632_1_395

@[reducible] noncomputable def ec98438_1632_1_408 :
    Nat :=
  Nat.add ec98438_1632_1_370 ec98438_1632_1_388

theorem ec98438_1632_1_417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)

theorem ec98438_1632_1_418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)

theorem ec98438_1632_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)

theorem ec98438_1632_1_421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_146 (ec98438_1632_1_416 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)

theorem ec98438_1632_1_422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98438_1632_1_419 g T)

theorem ec98438_1632_1_430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98438_1632_1_419 g T)

@[reducible] noncomputable def ec98438_1632_1_436 :
    Nat :=
  Nat.add ec98438_1632_1_398 ec98438_1632_1_407

theorem ec98438_1632_1_447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) ec98438_1632_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul n ec98438_1632_1_254) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_449 g v T i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_254

theorem ec98438_1632_1_455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_126 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_67 ec98438_1632_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_384 g v T i ec98438_1632_1_12 (ec98438_1632_1_126 g v T i) (ec98438_1632_1_270 g T) (ec98438_1632_1_453 g v T i)

theorem ec98438_1632_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_140 (ec98438_1632_1_413 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_140 (ec98438_1632_1_231 g T) (ec98438_1632_1_413 g T) (ec98438_1632_1_421 g T)

theorem ec98438_1632_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_136 (ec98438_1632_1_409 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_136 (ec98438_1632_1_260 g T) (ec98438_1632_1_409 g T) (ec98438_1632_1_458 g T)

theorem ec98438_1632_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_125 (ec98438_1632_1_406 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_125 (ec98438_1632_1_23 g) (ec98438_1632_1_406 g T) (ec98438_1632_1_460 g T)

theorem ec98438_1632_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_101 ec98438_1632_1_135) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98438_1632_1_381 g v T i) (ec98438_1632_1_306 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_251 g T) (ec98438_1632_1_126 g v T i)) ec98438_1632_1_101 ec98438_1632_1_135 (ec98438_1632_1_384 g v T i ec98438_1632_1_49 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_355 g v T i) (ec98438_1632_1_380 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98438_1632_1_381 g v T i) (ec98438_1632_1_251 g T) (ec98438_1632_1_126 g v T i) ec98438_1632_1_76 ec98438_1632_1_85 (ec98438_1632_1_457 g v T i) (ec98438_1632_1_382 g v T i ec98438_1632_1_12 (ec98438_1632_1_126 g v T i) (ec98438_1632_1_270 g T) (ec98438_1632_1_453 g v T i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec98438_1632_1_251 g T) (ec98438_1632_1_126 g v T i))

theorem ec98438_1632_1_464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_117 (ec98438_1632_1_404 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_117 (ec98438_1632_1_47 T) (ec98438_1632_1_404 g T) (ec98438_1632_1_462 g T)

theorem ec98438_1632_1_466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_105 (ec98438_1632_1_400 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_105 (ec98438_1632_1_156 g) (ec98438_1632_1_400 g T) (ec98438_1632_1_464 g T)

theorem ec98438_1632_1_468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_102 (ec98438_1632_1_396 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_102 (ec98438_1632_1_175 g) (ec98438_1632_1_396 g T) (ec98438_1632_1_466 g T)

theorem ec98438_1632_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_98 (ec98438_1632_1_389 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_98 (ec98438_1632_1_151 g) (ec98438_1632_1_389 g T) (ec98438_1632_1_468 g T)

theorem ec98438_1632_1_471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_87 (ec98438_1632_1_383 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_383 g T) (ec98438_1632_1_469 g T)

theorem ec98438_1632_1_472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 ec98438_1632_1_87) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T ec98438_1632_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_383 g T) (ec98438_1632_1_469 g T)

theorem ec98438_1632_1_474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 160) ec98438_1632_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_422 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_214 (nat_lit 160) (ec98438_1632_1_472 g T)

theorem ec98438_1632_1_475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 300) ec98438_1632_1_222) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_428 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_222 (nat_lit 300) (ec98438_1632_1_417 g T ec98438_1632_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_383 g T) (ec98438_1632_1_469 g T))

theorem ec98438_1632_1_476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98438_1632_1_186) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 ec98438_1632_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_417 g T ec98438_1632_1_73 ec98438_1632_1_186 (ec98438_1632_1_369 g T) (ec98438_1632_1_471 g T)

theorem ec98438_1632_1_477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_73 (ec98438_1632_1_369 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_73 ec98438_1632_1_186 (ec98438_1632_1_369 g T) (ec98438_1632_1_471 g T)

theorem ec98438_1632_1_478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) ec98438_1632_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 ec98438_1632_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T ec98438_1632_1_73 ec98438_1632_1_186 (ec98438_1632_1_369 g T) (ec98438_1632_1_471 g T)

theorem ec98438_1632_1_482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_27 g))) ec98438_1632_1_228 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec98438_1632_1_419 g T) (ec98438_1632_1_27 g) ec98438_1632_1_228 (ec98438_1632_1_474 g T)

theorem ec98438_1632_1_483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_214 → @LE.le.{0} Real Real.instLE ec98438_1632_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_203 ec98438_1632_1_214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98438_1632_1_419 g T) ec98438_1632_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_203 ec98438_1632_1_214 (ec98438_1632_1_476 g T)

theorem ec98438_1632_1_484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_177 g) (ec98438_1632_1_155 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_287 ec98438_1632_1_297) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_177 g) (ec98438_1632_1_155 g) ec98438_1632_1_287 ec98438_1632_1_297 (ec98438_1632_1_438 g v T i ec98438_1632_1_142 (ec98438_1632_1_177 g) (ec98438_1632_1_414 g v T i) (ec98438_1632_1_465 g v T i)) (ec98438_1632_1_439 g v T i ec98438_1632_1_184 (ec98438_1632_1_155 g) (ec98438_1632_1_435 g v T i) (ec98438_1632_1_441 g v T i))

theorem ec98438_1632_1_485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_287 ec98438_1632_1_297) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_484 g v T i (ec98438_1632_1_163 g).2

theorem ec98438_1632_1_486 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_64 (ec98438_1632_1_350 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_64 (ec98438_1632_1_225 g T) (ec98438_1632_1_350 g T) (ec98438_1632_1_477 g T)

theorem ec98438_1632_1_487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (ec98438_1632_1_225 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 ec98438_1632_1_64) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T ec98438_1632_1_64 (ec98438_1632_1_225 g T) (ec98438_1632_1_350 g T) (ec98438_1632_1_477 g T)

theorem ec98438_1632_1_488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_225 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 ec98438_1632_1_64) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_417 g T ec98438_1632_1_64 (ec98438_1632_1_225 g T) (ec98438_1632_1_350 g T) (ec98438_1632_1_477 g T)

theorem ec98438_1632_1_489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_260 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_231 g T) (ec98438_1632_1_23 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_331 ec98438_1632_1_266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_430 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_231 g T) (ec98438_1632_1_23 g)) (ec98438_1632_1_260 g T) ec98438_1632_1_331 ec98438_1632_1_266 (ec98438_1632_1_425 g T (ec98438_1632_1_231 g T) (ec98438_1632_1_23 g) ec98438_1632_1_274 ec98438_1632_1_257 (ec98438_1632_1_417 g T ec98438_1632_1_140 (ec98438_1632_1_231 g T) (ec98438_1632_1_413 g T) (ec98438_1632_1_421 g T)) (ec98438_1632_1_417 g T ec98438_1632_1_125 (ec98438_1632_1_23 g) (ec98438_1632_1_406 g T) (ec98438_1632_1_460 g T))) (ec98438_1632_1_418 g T ec98438_1632_1_136 (ec98438_1632_1_260 g T) (ec98438_1632_1_409 g T) (ec98438_1632_1_458 g T))

theorem ec98438_1632_1_490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_331 ec98438_1632_1_266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_489 g T ((ec98438_1632_1_239 g T).2.2.2.2.2.2.2.2.2.2.1 (ec98438_1632_1_364 g T hT))

theorem ec98438_1632_1_491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (ec98438_1632_1_151 g) ec98438_1632_1_229 → @Eq.{1} Real (ec98438_1632_1_151 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_27 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_228 ec98438_1632_1_229) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_430 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_27 g)) (ec98438_1632_1_151 g) ec98438_1632_1_228 ec98438_1632_1_229 (ec98438_1632_1_482 g T)

theorem ec98438_1632_1_493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_180 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_127) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_127 (ec98438_1632_1_180 g) (ec98438_1632_1_405 g v T i) (ec98438_1632_1_479 g v T i)

theorem ec98438_1632_1_495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) ec98438_1632_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 ec98438_1632_1_50) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T ec98438_1632_1_50 ec98438_1632_1_112 (ec98438_1632_1_332 g T) (ec98438_1632_1_486 g T)

theorem ec98438_1632_1_496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98438_1632_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 ec98438_1632_1_50) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_417 g T ec98438_1632_1_50 ec98438_1632_1_112 (ec98438_1632_1_332 g T) (ec98438_1632_1_486 g T)

theorem ec98438_1632_1_497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_50 (ec98438_1632_1_332 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_50 ec98438_1632_1_112 (ec98438_1632_1_332 g T) (ec98438_1632_1_486 g T)

theorem ec98438_1632_1_498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (ec98438_1632_1_23 g) ec98438_1632_1_256 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g)) (Nat.add ec98438_1632_1_197 ec98438_1632_1_256) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_429 g T (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g) ec98438_1632_1_197 ec98438_1632_1_256 (ec98438_1632_1_487 g T)

theorem ec98438_1632_1_499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (ec98438_1632_1_204 g T) ec98438_1632_1_326 → @Eq.{1} Real (ec98438_1632_1_225 g T) (ec98438_1632_1_204 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_200 ec98438_1632_1_326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_424 g T (ec98438_1632_1_225 g T) (ec98438_1632_1_204 g T) ec98438_1632_1_200 ec98438_1632_1_326 (ec98438_1632_1_488 g T)

theorem ec98438_1632_1_500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_361) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_427 g T ec98438_1632_1_361 Bool.false (nat_lit 99) (ec98438_1632_1_490 g T hT)

theorem ec98438_1632_1_501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_351 ec98438_1632_1_343) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_351 ec98438_1632_1_343 Bool.false Bool.false (ec98438_1632_1_485 g v T i)

theorem ec98438_1632_1_502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec98438_1632_1_112) (Nat.mul (nat_lit 1) ec98438_1632_1_189) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_422 g T ec98438_1632_1_112 ec98438_1632_1_189 (nat_lit 1) (ec98438_1632_1_495 g T)

theorem ec98438_1632_1_503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98438_1632_1_112)) (Nat.mul (nat_lit 100) ec98438_1632_1_188) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_428 g T ec98438_1632_1_112 ec98438_1632_1_188 (nat_lit 100) (ec98438_1632_1_496 g T)

theorem ec98438_1632_1_504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_33 (ec98438_1632_1_244 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_33 (ec98438_1632_1_259 g T) (ec98438_1632_1_244 g) (ec98438_1632_1_497 g T)

theorem ec98438_1632_1_505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_259 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 ec98438_1632_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_417 g T ec98438_1632_1_33 (ec98438_1632_1_259 g T) (ec98438_1632_1_244 g) (ec98438_1632_1_497 g T)

theorem ec98438_1632_1_506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (ec98438_1632_1_259 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 ec98438_1632_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T ec98438_1632_1_33 (ec98438_1632_1_259 g T) (ec98438_1632_1_244 g) (ec98438_1632_1_497 g T)

theorem ec98438_1632_1_508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_152 g) ec98438_1632_1_293 → @Eq.{1} Real (ec98438_1632_1_180 g) (ec98438_1632_1_152 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_280 ec98438_1632_1_293) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_180 g) (ec98438_1632_1_152 g) ec98438_1632_1_280 ec98438_1632_1_293 (ec98438_1632_1_493 g v T i)

theorem ec98438_1632_1_512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_362 ec98438_1632_1_346) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_426 g T ec98438_1632_1_362 ec98438_1632_1_346 Bool.false Bool.false (ec98438_1632_1_500 g T hT)

theorem ec98438_1632_1_513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) ec98438_1632_1_18 ec98438_1632_1_77 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_420 g T ec98438_1632_1_18 (ec98438_1632_1_176 g) ec98438_1632_1_77 (ec98438_1632_1_504 g T)

theorem ec98438_1632_1_514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (ec98438_1632_1_176 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 ec98438_1632_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T ec98438_1632_1_18 (ec98438_1632_1_176 g) ec98438_1632_1_77 (ec98438_1632_1_504 g T)

theorem ec98438_1632_1_515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_176 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 ec98438_1632_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_417 g T ec98438_1632_1_18 (ec98438_1632_1_176 g) ec98438_1632_1_77 (ec98438_1632_1_504 g T)

theorem ec98438_1632_1_516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98438_1632_1_46) ec98438_1632_1_174 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98438_1632_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98438_1632_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_202 ec98438_1632_1_174) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_423 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98438_1632_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98438_1632_1_46) ec98438_1632_1_202 ec98438_1632_1_174 (ec98438_1632_1_503 g T)

theorem ec98438_1632_1_517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) ec98438_1632_1_123 ec98438_1632_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_259 g T) ec98438_1632_1_123) (Nat.add ec98438_1632_1_183 ec98438_1632_1_199) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_429 g T (ec98438_1632_1_259 g T) ec98438_1632_1_123 ec98438_1632_1_183 ec98438_1632_1_199 (ec98438_1632_1_506 g T)

theorem ec98438_1632_1_518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (ec98438_1632_1_245 g T) ec98438_1632_1_316 → @Eq.{1} Real (ec98438_1632_1_259 g T) (ec98438_1632_1_245 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_182 ec98438_1632_1_316) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_424 g T (ec98438_1632_1_259 g T) (ec98438_1632_1_245 g T) ec98438_1632_1_182 ec98438_1632_1_316 (ec98438_1632_1_505 g T)

theorem ec98438_1632_1_519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_175 g) (ec98438_1632_1_47 T)) (Nat.add ec98438_1632_1_234 ec98438_1632_1_247) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_429 g T (ec98438_1632_1_175 g) (ec98438_1632_1_47 T) ec98438_1632_1_234 ec98438_1632_1_247 (ec98438_1632_1_418 g T ec98438_1632_1_102 (ec98438_1632_1_175 g) (ec98438_1632_1_396 g T) (ec98438_1632_1_466 g T)) (ec98438_1632_1_418 g T ec98438_1632_1_117 (ec98438_1632_1_47 T) (ec98438_1632_1_404 g T) (ec98438_1632_1_462 g T))

theorem ec98438_1632_1_520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98438_1632_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_146 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_417 g T (nat_lit 1) ec98438_1632_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 560000000180400)) (ec98438_1632_1_513 g T)

theorem ec98438_1632_1_521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) ec98438_1632_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_146 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_418 g T (nat_lit 1) ec98438_1632_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 560000000180400)) (ec98438_1632_1_513 g T)

theorem ec98438_1632_1_523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_47 T)) ec98438_1632_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_176 g) (ec98438_1632_1_47 T))) (Nat.add ec98438_1632_1_169 ec98438_1632_1_249) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_425 g T (ec98438_1632_1_176 g) (ec98438_1632_1_47 T) ec98438_1632_1_169 ec98438_1632_1_249 (ec98438_1632_1_515 g T)

theorem ec98438_1632_1_525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_156 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_104 (ec98438_1632_1_156 g) (ec98438_1632_1_397 g v T i) (ec98438_1632_1_511 g v T i)

theorem ec98438_1632_1_528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_175 g) (ec98438_1632_1_156 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_235 ec98438_1632_1_242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_424 g T (ec98438_1632_1_175 g) (ec98438_1632_1_156 g) ec98438_1632_1_235 ec98438_1632_1_242 (ec98438_1632_1_417 g T ec98438_1632_1_102 (ec98438_1632_1_175 g) (ec98438_1632_1_396 g T) (ec98438_1632_1_466 g T)) (ec98438_1632_1_418 g T ec98438_1632_1_105 (ec98438_1632_1_156 g) (ec98438_1632_1_400 g T) (ec98438_1632_1_464 g T))

theorem ec98438_1632_1_529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec98438_1632_1_46)) (Nat.mul (nat_lit 10000000000) ec98438_1632_1_154) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_428 g T ec98438_1632_1_46 ec98438_1632_1_154 (nat_lit 10000000000) (ec98438_1632_1_520 g T)

theorem ec98438_1632_1_530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98438_1632_1_46) (Nat.mul (nat_lit 70) ec98438_1632_1_153) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_422 g T ec98438_1632_1_46 ec98438_1632_1_153 (nat_lit 70) (ec98438_1632_1_521 g T)

theorem ec98438_1632_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_235 ec98438_1632_1_242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_528 g T (ec98438_1632_1_167 g)

theorem ec98438_1632_1_532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_175 g) ec98438_1632_1_268 → @Eq.{1} Real (ec98438_1632_1_175 g) (ec98438_1632_1_156 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_273 ec98438_1632_1_268) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_444 g v T i (ec98438_1632_1_156 g) (ec98438_1632_1_175 g) ec98438_1632_1_273 ec98438_1632_1_268 (ec98438_1632_1_525 g v T i)

theorem ec98438_1632_1_533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_1632_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add (nat_lit 0) ec98438_1632_1_153) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_423 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_1632_1_46 (nat_lit 0) ec98438_1632_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98438_1632_1_419 g T)) (ec98438_1632_1_521 g T)

theorem ec98438_1632_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add (nat_lit 0) ec98438_1632_1_153) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_533 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec98438_1632_1_535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_175 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_103 (ec98438_1632_1_175 g) (ec98438_1632_1_392 g v T i) (ec98438_1632_1_526 g v T i)

theorem ec98438_1632_1_538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) ec98438_1632_1_186 ec98438_1632_1_211 → @Eq.{1} Real ec98438_1632_1_186 ec98438_1632_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_173 ec98438_1632_1_211) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_430 g T ec98438_1632_1_59 ec98438_1632_1_186 ec98438_1632_1_173 ec98438_1632_1_211 (ec98438_1632_1_529 g T)

theorem ec98438_1632_1_539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_322) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_322 Bool.false (nat_lit 99) (ec98438_1632_1_531 g T)

theorem ec98438_1632_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 139999999999929)) ec98438_1632_1_170) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_170 Bool.true (nat_lit 139999999999929) (ec98438_1632_1_534 g T)

theorem ec98438_1632_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g)) (Nat.add ec98438_1632_1_197 ec98438_1632_1_256) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_498 g T (ec98438_1632_1_418 g T ec98438_1632_1_125 (ec98438_1632_1_23 g) (ec98438_1632_1_406 g T) (ec98438_1632_1_460 g T))

theorem ec98438_1632_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_327 ec98438_1632_1_378) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_327 ec98438_1632_1_378 Bool.false Bool.false (ec98438_1632_1_539 g T)

theorem ec98438_1632_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_97) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_97 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_387 g v T i) (ec98438_1632_1_536 g v T i)

theorem ec98438_1632_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_187 ec98438_1632_1_313) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_187 ec98438_1632_1_313 Bool.true Bool.false (ec98438_1632_1_540 g T)

theorem ec98438_1632_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_180 g) (ec98438_1632_1_152 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_280 ec98438_1632_1_293) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_508 g v T i (ec98438_1632_1_439 g v T i ec98438_1632_1_168 (ec98438_1632_1_152 g) (ec98438_1632_1_433 g v T i) (ec98438_1632_1_459 g v T i))

theorem ec98438_1632_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_280 ec98438_1632_1_293) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_548 g v T i (ec98438_1632_1_165 g).2

theorem ec98438_1632_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_156 g) (ec98438_1632_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_243 ec98438_1632_1_233) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_424 g T (ec98438_1632_1_156 g) (ec98438_1632_1_40 g) ec98438_1632_1_243 ec98438_1632_1_233 (ec98438_1632_1_417 g T ec98438_1632_1_105 (ec98438_1632_1_156 g) (ec98438_1632_1_400 g T) (ec98438_1632_1_464 g T)) (ec98438_1632_1_475 g T)

theorem ec98438_1632_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_243 ec98438_1632_1_233) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_550 g T (ec98438_1632_1_314 g)

theorem ec98438_1632_1_552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 399) ec98438_1632_1_254) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_452 g v T i (nat_lit 399) (ec98438_1632_1_545 g v T i)

theorem ec98438_1632_1_554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 10) ec98438_1632_1_254) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_452 g v T i (nat_lit 10) (ec98438_1632_1_545 g v T i)

theorem ec98438_1632_1_555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) ec98438_1632_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_86) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_86 ec98438_1632_1_186 (ec98438_1632_1_371 g v T i) (ec98438_1632_1_544 g v T i)

theorem ec98438_1632_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98438_1632_1_186) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_86) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_86 ec98438_1632_1_186 (ec98438_1632_1_371 g v T i) (ec98438_1632_1_544 g v T i)

theorem ec98438_1632_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_319) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_319 Bool.false (nat_lit 99) (ec98438_1632_1_551 g T)

theorem ec98438_1632_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_258 → @LE.le.{0} Real Real.instLE ec98438_1632_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_250 ec98438_1632_1_258) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_445 g v T i ec98438_1632_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_250 ec98438_1632_1_258 (ec98438_1632_1_557 g v T i)

theorem ec98438_1632_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_356 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_324 ec98438_1632_1_356) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_324 ec98438_1632_1_356 Bool.false Bool.false (ec98438_1632_1_558 g T)

theorem ec98438_1632_1_566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_176 g) (ec98438_1632_1_47 T))) (Nat.add ec98438_1632_1_169 ec98438_1632_1_249) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_523 g T (ec98438_1632_1_417 g T ec98438_1632_1_117 (ec98438_1632_1_47 T) (ec98438_1632_1_404 g T) (ec98438_1632_1_462 g T))

theorem ec98438_1632_1_571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_151 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_27 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_228 ec98438_1632_1_229) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_491 g T (ec98438_1632_1_418 g T ec98438_1632_1_98 (ec98438_1632_1_151 g) (ec98438_1632_1_389 g T) (ec98438_1632_1_468 g T))

theorem ec98438_1632_1_572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_228 ec98438_1632_1_229) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_571 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98438_1632_1_151 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 160) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98438_1632_1_121 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 160) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98438_1632_1_108 Bool.false (nat_lit 160) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 160)))))

theorem ec98438_1632_1_573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec98438_1632_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_203 ec98438_1632_1_214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_483 g T (ec98438_1632_1_472 g T)

theorem ec98438_1632_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_203 ec98438_1632_1_214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_573 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)

theorem ec98438_1632_1_575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (ec98438_1632_1_231 g T) ec98438_1632_1_271 → @Eq.{1} Real (ec98438_1632_1_231 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_176 g) (ec98438_1632_1_47 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_309 ec98438_1632_1_271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_430 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_176 g) (ec98438_1632_1_47 T)) (ec98438_1632_1_231 g T) ec98438_1632_1_309 ec98438_1632_1_271 (ec98438_1632_1_566 g T)

theorem ec98438_1632_1_576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_315) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_315 Bool.false (nat_lit 99) (ec98438_1632_1_572 g T)

theorem ec98438_1632_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 13999)) ec98438_1632_1_310) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_310 Bool.false (nat_lit 13999) (ec98438_1632_1_574 g T)

theorem ec98438_1632_1_583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_296 ec98438_1632_1_264) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) ec98438_1632_1_296 ec98438_1632_1_264 (ec98438_1632_1_438 g v T i ec98438_1632_1_184 (ec98438_1632_1_155 g) (ec98438_1632_1_435 g v T i) (ec98438_1632_1_441 g v T i)) (ec98438_1632_1_552 g v T i)

theorem ec98438_1632_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_296 ec98438_1632_1_264) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_583 g v T i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98438_1632_1_155 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 399) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98438_1632_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98438_1632_1_109 Bool.false (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 399)))))

theorem ec98438_1632_1_589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_231 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_176 g) (ec98438_1632_1_47 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_309 ec98438_1632_1_271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_575 g T (ec98438_1632_1_418 g T ec98438_1632_1_140 (ec98438_1632_1_231 g T) (ec98438_1632_1_413 g T) (ec98438_1632_1_421 g T))

theorem ec98438_1632_1_590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_333 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_344 ec98438_1632_1_333) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_344 ec98438_1632_1_333 Bool.false Bool.false (ec98438_1632_1_584 g v T i)

theorem ec98438_1632_1_591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_309 ec98438_1632_1_271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_589 g T ((ec98438_1632_1_195 g T).2.2.2.2.2.2.2.2.2.2.1 (ec98438_1632_1_342 g T hT))

theorem ec98438_1632_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_176 g) (ec98438_1632_1_151 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_230 ec98438_1632_1_171) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_430 g T (ec98438_1632_1_151 g) (ec98438_1632_1_176 g) ec98438_1632_1_230 ec98438_1632_1_171 (ec98438_1632_1_417 g T ec98438_1632_1_98 (ec98438_1632_1_151 g) (ec98438_1632_1_389 g T) (ec98438_1632_1_468 g T)) (ec98438_1632_1_514 g T)

theorem ec98438_1632_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_230 ec98438_1632_1_171) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_592 g T (ec98438_1632_1_166 g).2

theorem ec98438_1632_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_292 ec98438_1632_1_265) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) ec98438_1632_1_292 ec98438_1632_1_265 (ec98438_1632_1_438 g v T i ec98438_1632_1_168 (ec98438_1632_1_152 g) (ec98438_1632_1_433 g v T i) (ec98438_1632_1_459 g v T i)) (ec98438_1632_1_554 g v T i)

theorem ec98438_1632_1_597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_9 ec98438_1632_1_72 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_9 (ec98438_1632_1_259 g T) ec98438_1632_1_72 (ec98438_1632_1_587 g v T i)

theorem ec98438_1632_1_598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_292 ec98438_1632_1_265) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_594 g v T i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98438_1632_1_152 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98438_1632_1_122 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98438_1632_1_107 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

theorem ec98438_1632_1_601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_427 g T ec98438_1632_1_353 Bool.false (nat_lit 99) (ec98438_1632_1_591 g T hT)

theorem ec98438_1632_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_304 Bool.false (nat_lit 99) (ec98438_1632_1_593 g T)

theorem ec98438_1632_1_603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98438_1632_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i (nat_lit 1) ec98438_1632_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4360000002132)) (ec98438_1632_1_597 g v T i)

theorem ec98438_1632_1_604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) ec98438_1632_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i (nat_lit 1) ec98438_1632_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4360000002132)) (ec98438_1632_1_597 g v T i)

theorem ec98438_1632_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_305 ec98438_1632_1_318) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_305 ec98438_1632_1_318 Bool.false Bool.false (ec98438_1632_1_602 g T)

theorem ec98438_1632_1_609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec98438_1632_1_46)) (Nat.mul (nat_lit 10000000000) ec98438_1632_1_201) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_449 g v T i ec98438_1632_1_46 ec98438_1632_1_201 (nat_lit 10000000000) (ec98438_1632_1_603 g v T i)

theorem ec98438_1632_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_1632_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add (nat_lit 0) ec98438_1632_1_198) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98438_1632_1_442 g v T i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_1632_1_46 (nat_lit 0) ec98438_1632_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98438_1632_1_442 g v T i)) (ec98438_1632_1_604 g v T i)

theorem ec98438_1632_1_611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add (nat_lit 0) ec98438_1632_1_198) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_610 g v T i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec98438_1632_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_225 g T) (ec98438_1632_1_204 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_200 ec98438_1632_1_326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_499 g T (ec98438_1632_1_519 g T)

theorem ec98438_1632_1_613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) ec98438_1632_1_186 ec98438_1632_1_248 → @Eq.{1} Real ec98438_1632_1_186 ec98438_1632_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_209 ec98438_1632_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_444 g v T i ec98438_1632_1_59 ec98438_1632_1_186 ec98438_1632_1_209 ec98438_1632_1_248 (ec98438_1632_1_609 g v T i)

theorem ec98438_1632_1_615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec98438_1632_1_186 ec98438_1632_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_173 ec98438_1632_1_211) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_538 g T (ec98438_1632_1_478 g T)

theorem ec98438_1632_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_200 ec98438_1632_1_326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_612 g T (ec98438_1632_1_363 g T hT)

theorem ec98438_1632_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_173 ec98438_1632_1_211) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_615 g T ec98438_1632_1_298

theorem ec98438_1632_1_618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_259 g T) ec98438_1632_1_123) (Nat.add ec98438_1632_1_183 ec98438_1632_1_199) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_517 g T (ec98438_1632_1_502 g T)

theorem ec98438_1632_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.mul (Nat.succ (nat_lit 1089999999999)) ec98438_1632_1_208) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_447 g v T i ec98438_1632_1_208 Bool.true (nat_lit 1089999999999) (ec98438_1632_1_611 g v T i)

theorem ec98438_1632_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 13999)) ec98438_1632_1_299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_427 g T ec98438_1632_1_299 Bool.false (nat_lit 13999) (ec98438_1632_1_617 g T)

theorem ec98438_1632_1_621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_349) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_427 g T ec98438_1632_1_349 Bool.false (nat_lit 99) (ec98438_1632_1_616 g T hT)

theorem ec98438_1632_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_303 ec98438_1632_1_366) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_303 ec98438_1632_1_366 Bool.false Bool.false (ec98438_1632_1_620 g T)

theorem ec98438_1632_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_352 ec98438_1632_1_395) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_426 g T ec98438_1632_1_352 ec98438_1632_1_395 Bool.false Bool.false (ec98438_1632_1_621 g T hT)

theorem ec98438_1632_1_626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98438_1632_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98438_1632_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_202 ec98438_1632_1_174) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_516 g T (ec98438_1632_1_530 g T)

theorem ec98438_1632_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_202 ec98438_1632_1_174) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_626 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec98438_1632_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_260 g T)) (ec98438_1632_1_147 ec98438_1632_1_136) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 560000000180400) ec98438_1632_1_146 (Nat.add (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) (Nat.mul (Nat.succ n) (Nat.add (ec98438_1632_1_147 ec98438_1632_1_136) (Nat.add ec98438_1632_1_183 ec98438_1632_1_199))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) Bool.true → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_302 g T) (ec98438_1632_1_260 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) (ec98438_1632_1_302 g T) (ec98438_1632_1_260 g T) (Nat.add ec98438_1632_1_183 ec98438_1632_1_199) (ec98438_1632_1_147 ec98438_1632_1_136) (ec98438_1632_1_618 g T)

theorem ec98438_1632_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_339 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_295 ec98438_1632_1_339) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_295 ec98438_1632_1_339 Bool.true Bool.true (ec98438_1632_1_627 g T)

theorem ec98438_1632_1_632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec98438_1632_1_259 g T) (ec98438_1632_1_245 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_182 ec98438_1632_1_316) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_518 g T (ec98438_1632_1_541 g T)

theorem ec98438_1632_1_634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_182 ec98438_1632_1_316) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_632 g T (ec98438_1632_1_373 g T hT)

theorem ec98438_1632_1_635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_175 g) (ec98438_1632_1_156 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_273 ec98438_1632_1_268) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_532 g v T i (ec98438_1632_1_535 g v T i)

theorem ec98438_1632_1_636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.mul (Nat.succ (nat_lit 99)) ec98438_1632_1_345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_427 g T ec98438_1632_1_345 Bool.false (nat_lit 99) (ec98438_1632_1_634 g T hT)

theorem ec98438_1632_1_637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_273 ec98438_1632_1_268) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_635 g v T i (ec98438_1632_1_167 g)

theorem ec98438_1632_1_638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 560000000180400) ec98438_1632_1_146 (Nat.add (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) (Nat.mul (Nat.succ n) (Nat.add (ec98438_1632_1_147 ec98438_1632_1_136) (Nat.add ec98438_1632_1_183 ec98438_1632_1_199))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) Bool.true → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_302 g T) (ec98438_1632_1_260 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_628 g T (ec98438_1632_1_417 g T ec98438_1632_1_136 (ec98438_1632_1_260 g T) (ec98438_1632_1_409 g T) (ec98438_1632_1_458 g T))

theorem ec98438_1632_1_639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 560000000180400) ec98438_1632_1_146 (Nat.add (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (ec98438_1632_1_147 ec98438_1632_1_136) (Nat.add ec98438_1632_1_183 ec98438_1632_1_199))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) Bool.true → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_302 g T) (ec98438_1632_1_260 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_638 g T (nat_lit 99)

theorem ec98438_1632_1_640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) Bool.true → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_302 g T) (ec98438_1632_1_260 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_639 g T (@Eq.refl.{1} Bool Bool.true)

theorem ec98438_1632_1_645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_351 ec98438_1632_1_343) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_501 g v T i (ec98438_1632_1_598 g v T i)

theorem ec98438_1632_1_646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @LE.le.{0} Real Real.instLE ec98438_1632_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_250 ec98438_1632_1_258) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_560 g v T i (ec98438_1632_1_546 g v T i)

theorem ec98438_1632_1_647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_250 ec98438_1632_1_258) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_646 g v T i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)

theorem ec98438_1632_1_648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.mul (Nat.succ (nat_lit 108)) ec98438_1632_1_328) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_447 g v T i ec98438_1632_1_328 Bool.false (nat_lit 108) (ec98438_1632_1_647 g v T i)

theorem ec98438_1632_1_649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_391 ec98438_1632_1_377) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_391 ec98438_1632_1_377 Bool.false Bool.false (ec98438_1632_1_645 g v T i)

theorem ec98438_1632_1_652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_224 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_330 ec98438_1632_1_224) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_330 ec98438_1632_1_224 Bool.false Bool.true (ec98438_1632_1_648 g v T i)

theorem ec98438_1632_1_653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_187 ec98438_1632_1_313) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_547 g T (ec98438_1632_1_582 g T)

theorem ec98438_1632_1_655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_324 ec98438_1632_1_356) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_564 g T (ec98438_1632_1_601 g T hT)

theorem ec98438_1632_1_656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real ec98438_1632_1_186 ec98438_1632_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_209 ec98438_1632_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_613 g v T i (ec98438_1632_1_555 g v T i)

theorem ec98438_1632_1_657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_209 ec98438_1632_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_656 g v T i ec98438_1632_1_298

theorem ec98438_1632_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_362 ec98438_1632_1_346) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_512 g T hT (ec98438_1632_1_636 g T hT)

theorem ec98438_1632_1_659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.mul (Nat.succ (nat_lit 108)) ec98438_1632_1_317) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_447 g v T i ec98438_1632_1_317 Bool.false (nat_lit 108) (ec98438_1632_1_657 g v T i)

theorem ec98438_1632_1_661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_305 ec98438_1632_1_318) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_606 g T (ec98438_1632_1_576 g T)

theorem ec98438_1632_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_320 ec98438_1632_1_347) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_320 ec98438_1632_1_347 Bool.false Bool.false (ec98438_1632_1_659 g v T i)

theorem ec98438_1632_1_667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_344 ec98438_1632_1_333) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_590 g v T i (ec98438_1632_1_637 g v T i)

theorem ec98438_1632_1_669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_327 ec98438_1632_1_378) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_543 g T (ec98438_1632_1_655 g T hT)

theorem ec98438_1632_1_670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_407 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_398 ec98438_1632_1_407) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_426 g T ec98438_1632_1_398 ec98438_1632_1_407 Bool.false Bool.false (ec98438_1632_1_669 g T hT)

theorem ec98438_1632_1_672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_320 ec98438_1632_1_347) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_662 g v T i (ec98438_1632_1_549 g v T i)

theorem ec98438_1632_1_673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_330 ec98438_1632_1_224) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_652 g v T i (ec98438_1632_1_619 g v T i)

theorem ec98438_1632_1_674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_357 ec98438_1632_1_374) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_357 ec98438_1632_1_374 Bool.true Bool.false (ec98438_1632_1_673 g v T i)

theorem ec98438_1632_1_675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_295 ec98438_1632_1_339) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_631 g T (ec98438_1632_1_653 g T)

theorem ec98438_1632_1_676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_370 ec98438_1632_1_388) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_370 ec98438_1632_1_388 Bool.true Bool.false (ec98438_1632_1_675 g T)

theorem ec98438_1632_1_677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_352 ec98438_1632_1_395) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_624 g T hT (ec98438_1632_1_658 g T hT)

theorem ec98438_1632_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_303 ec98438_1632_1_366) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_623 g T (ec98438_1632_1_661 g T)

theorem ec98438_1632_1_682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_391 ec98438_1632_1_377) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_649 g v T i (ec98438_1632_1_667 g v T i)

theorem ec98438_1632_1_683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_357 ec98438_1632_1_374) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_674 g v T i (ec98438_1632_1_672 g v T i)

theorem ec98438_1632_1_684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_403 ec98438_1632_1_411) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_403 ec98438_1632_1_411 Bool.true Bool.false (ec98438_1632_1_683 g v T i)

theorem ec98438_1632_1_685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_398 ec98438_1632_1_407) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_670 g T hT (ec98438_1632_1_677 g T hT)

theorem ec98438_1632_1_686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_370 ec98438_1632_1_388) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_676 g T (ec98438_1632_1_679 g T)

theorem ec98438_1632_1_687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) ec98438_1632_1_436 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_426 g T ec98438_1632_1_408 ec98438_1632_1_436 Bool.true Bool.false (ec98438_1632_1_686 g T)

theorem ec98438_1632_1_688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_394 ec98438_1632_1_401) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_680 g v T hT i (ec98438_1632_1_681 g v T hT i)

theorem ec98438_1632_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_431 ec98438_1632_1_415) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_431 ec98438_1632_1_415 Bool.false Bool.false (ec98438_1632_1_688 g v T hT i)

theorem ec98438_1632_1_690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_403 ec98438_1632_1_411) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_684 g v T i (ec98438_1632_1_682 g v T i)

theorem ec98438_1632_1_691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_451 ec98438_1632_1_454) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_451 ec98438_1632_1_454 Bool.true Bool.false (ec98438_1632_1_690 g v T i)

theorem ec98438_1632_1_692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_419 g T) (Nat.add ec98438_1632_1_408 ec98438_1632_1_436) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_687 g T (ec98438_1632_1_685 g T hT)

theorem ec98438_1632_1_693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_302 g T) (ec98438_1632_1_260 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec98438_1632_1_640 g T (ec98438_1632_1_692 g T hT)

theorem ec98438_1632_1_694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98438_1632_1_252 g T) (ec98438_1632_1_261 g T) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98438_1632_1_252 g T) (ec98438_1632_1_261 g T)) (ec98438_1632_1_260 g T) (ec98438_1632_1_302 g T) (ec98438_1632_1_36 (nat_lit 1) (ec98438_1632_1_252 g T) (ec98438_1632_1_251 g T) (ec98438_1632_1_364 g T hT)) (ec98438_1632_1_693 g T hT)

theorem ec98438_1632_1_695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_261 g T) (ec98438_1632_1_252 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec98438_1632_1_252 g T) (ec98438_1632_1_261 g T) (ec98438_1632_1_694 g T hT)

theorem ec98438_1632_1_696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_90 ec98438_1632_1_94) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_385 g v T i (ec98438_1632_1_261 g T) (ec98438_1632_1_252 g T) ec98438_1632_1_90 ec98438_1632_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98438_1632_1_381 g v T i) (ec98438_1632_1_251 g T) ec98438_1632_1_79 (nat_lit 2) (ec98438_1632_1_384 g v T i (nat_lit 1) (ec98438_1632_1_251 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec98438_1632_1_456 g v T i))) (ec98438_1632_1_382 g v T i ec98438_1632_1_34 (ec98438_1632_1_252 g T) (ec98438_1632_1_311 g v T i) (ec98438_1632_1_434 g v T i)) (ec98438_1632_1_695 g T hT)

theorem ec98438_1632_1_697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_91 ec98438_1632_1_144) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_386 g v T i ec98438_1632_1_91 ec98438_1632_1_144 Bool.true Bool.true (ec98438_1632_1_385 g v T i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_251 g T) (nat_lit 0) ec98438_1632_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98438_1632_1_381 g v T i)) (ec98438_1632_1_457 g v T i) (ec98438_1632_1_365 g T hT)) (ec98438_1632_1_696 g v T hT i)

theorem ec98438_1632_1_698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_216 ec98438_1632_1_144) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_386 g v T i ec98438_1632_1_216 ec98438_1632_1_144 Bool.false Bool.true (ec98438_1632_1_463 g v T i) (ec98438_1632_1_696 g v T hT i)

theorem ec98438_1632_1_703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) ec98438_1632_1_172 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_172 l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_393 g v T i

theorem ec98438_1632_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_58 g v i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_56 g v T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_56 g v T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_58 g v i) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_58 g v i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_58 g v i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_58 g v i)))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_115 g v T i

theorem ec98438_1632_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_126 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_67 ec98438_1632_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_455 g v T i

theorem ec98438_1632_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i

theorem ec98438_1632_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_381 g v T i) (Nat.add ec98438_1632_1_93 ec98438_1632_1_100) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (h : Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T))) ↦ ec98438_1632_1_385 g v T i (ec98438_1632_1_700 g T) (ec98438_1632_1_706 g v T i) ec98438_1632_1_93 ec98438_1632_1_100 (ec98438_1632_1_384 g v T i ec98438_1632_1_34 (ec98438_1632_1_700 g T) (ec98438_1632_1_311 g v T i) (ec98438_1632_1_434 g v T i)) (ec98438_1632_1_382 g v T i ec98438_1632_1_49 (ec98438_1632_1_706 g v T i) (ec98438_1632_1_355 g v T i) (ec98438_1632_1_380 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec98438_1632_1_706 g v T i) (ec98438_1632_1_700 g T) h)

theorem ec98438_1632_1_711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_705 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (h : Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_708 g v T i) (Nat.add ec98438_1632_1_301 ec98438_1632_1_215) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_705 g v T i) (nat_lit 0) ec98438_1632_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec98438_1632_1_381 g v T i)) (ec98438_1632_1_707 g v T i) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec98438_1632_1_386 g v T i ec98438_1632_1_301 ec98438_1632_1_215 Bool.true Bool.true (ec98438_1632_1_703 g v T i ec98438_1632_1_216 Bool.true Bool.false (ec98438_1632_1_710 g v T i h) (ec98438_1632_1_463 g v T i)) (ec98438_1632_1_697 g v T hT i))

theorem ec98438_1632_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_702 g v i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (h : Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec98438_1632_1_702 g v i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98438_1632_1_702 g v i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec98438_1632_1_705 g v T i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec98438_1632_1_111 g v T i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec98438_1632_1_42 g v T)).1) (ec98438_1632_1_711 g v T hT i h))

theorem ec98438_1632_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (h : Not (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) (Nat.add ec98438_1632_1_451 ec98438_1632_1_454) (ec98438_1632_1_691 g v T i (ec98438_1632_1_689 g v T hT i (ec98438_1632_1_709 g v T i ec98438_1632_1_390 ec98438_1632_1_399 Bool.false Bool.false (ec98438_1632_1_668 g v T hT i (ec98438_1632_1_643 g v T i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98438_1632_1_701 g v T) (ec98438_1632_1_213 g T) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prec_le g v T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec98438_1632_1_701 g v T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98438_1632_1_701 g v T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec98438_1632_1_705 g v T i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98438_1632_1_701 g v T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_702 g v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98438_1632_1_705 g v T i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec98438_1632_1_704 g v T i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_702 g v i) (ec98438_1632_1_712 g v T hT i h))) (ec98438_1632_1_711 g v T hT i h)))))) (ec98438_1632_1_709 g v T i ec98438_1632_1_336 ec98438_1632_1_375 Bool.false Bool.false (ec98438_1632_1_629 g v T i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98438_1632_1_702 g v i) (ec98438_1632_1_210 g) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime_hi g v i) (ec98438_1632_1_712 g v T hT i h))) (ec98438_1632_1_709 g v T i ec98438_1632_1_354 ec98438_1632_1_312 Bool.false Bool.false (ec98438_1632_1_671 g v T i ((ec98438_1632_1_704 g v T i).2.2.2.2.1 (ec98438_1632_1_711 g v T hT i h))) (ec98438_1632_1_660 g v T i (ec98438_1632_1_36 (nat_lit 0) (ec98438_1632_1_699 g T) (ec98438_1632_1_705 g v T i) (ec98438_1632_1_365 g T hT) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_708 g v T i) (ec98438_1632_1_181 ec98438_1632_1_294) (ec98438_1632_1_699 g T) (ec98438_1632_1_705 g v T i) ec98438_1632_1_76 ec98438_1632_1_88 (ec98438_1632_1_457 g v T i) (ec98438_1632_1_707 g v T i) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec98438_1632_1_703 g v T i ec98438_1632_1_294 Bool.true Bool.true (ec98438_1632_1_710 g v T i h) (ec98438_1632_1_698 g v T hT i)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec98438_1632_1_714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @Classical.byContradiction (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) (ec98438_1632_1_713 g v T hT i)

theorem ec98438_1632_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), ec98438_1632_1_37 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @Eq.mpr.{0} (ec98438_1632_1_37 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_37 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T))) (@congrArg.{1, 1} Prop Prop (ec98438_1632_1_13 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) (fun (_a : Prop) ↦ _a) (@propext (ec98438_1632_1_13 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T)) (@Real.exp_le_exp (ec98438_1632_1_306 g v T i) (ec98438_1632_1_252 g T))))) (ec98438_1632_1_714 g v T hT i)

theorem ec98438_1632_1_716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), ec98438_1632_1_37 (ec98438_1632_1_308 g v T i) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @Eq.mpr.{0} (ec98438_1632_1_37 (ec98438_1632_1_308 g v T i) (ec98438_1632_1_253 g T)) (ec98438_1632_1_37 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_37 (ec98438_1632_1_308 g v T i) (ec98438_1632_1_253 g T)) (ec98438_1632_1_37 (ec98438_1632_1_307 g v T i) (ec98438_1632_1_253 g T))) (@ec98438_1632_1_5 (ec98438_1632_1_308 g v T i) (ec98438_1632_1_307 g v T i) (ec98438_1632_1_278 g T) (@Eq.symm.{1} Real (ec98438_1632_1_307 g v T i) (ec98438_1632_1_308 g v T i) (Real.exp_add (ec98438_1632_1_251 g T) (ec98438_1632_1_126 g v T i))))) (ec98438_1632_1_715 g v T hT i)

theorem ec98438_1632_1_717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec98438_1632_1_52 (ec98438_1632_1_205 g v T i a b) (ec98438_1632_1_132 g v T i)) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v)) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ @ec98438_1632_1_1 (ec98438_1632_1_52 (ec98438_1632_1_205 g v T i a b) (ec98438_1632_1_132 g v T i)) (ec98438_1632_1_308 g v T i) (ec98438_1632_1_253 g T) (@mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder (ec98438_1632_1_132 g v T i) (ec98438_1632_1_205 g v T i a b) (ec98438_1632_1_255 g T) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.tiny g T hT (ec98438_1632_1_31 g v i) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.tiny g v i hi) a b) (@LT.lt.le.{0} Real Real.instPreorder (@ec98438_1632_1_3 (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_132 g v T i) (Real.exp_pos (ec98438_1632_1_126 g v T i)))) (ec98438_1632_1_716 g v T hT i)

theorem ec98438_1632_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), ec98438_1632_1_37 (ec98438_1632_1_300 g v T i a b) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v)) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ @Eq.mpr.{0} (ec98438_1632_1_37 (ec98438_1632_1_300 g v T i a b) (ec98438_1632_1_253 g T)) (ec98438_1632_1_37 (ec98438_1632_1_325 g v T i a b) (ec98438_1632_1_253 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_37 (ec98438_1632_1_300 g v T i a b) (ec98438_1632_1_253 g T)) (ec98438_1632_1_37 (ec98438_1632_1_325 g v T i a b) (ec98438_1632_1_253 g T))) (@ec98438_1632_1_5 (ec98438_1632_1_323 g v T i a b) (ec98438_1632_1_325 g v T i a b) (ec98438_1632_1_278 g T) (@Eq.symm.{1} Real (ec98438_1632_1_325 g v T i a b) (ec98438_1632_1_323 g v T i a b) (@Finset.sum_mul.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real ec98438_1632_1_66 (ec98438_1632_1_92 g T) (ec98438_1632_1_130 g v T i a b) (ec98438_1632_1_132 g v T i))))) (ec98438_1632_1_717 g v T hT i hi a b)

theorem ec98438_1632_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) {b c : Real}, @Eq.{1} Real (ec98438_1632_1_139 g v T i) b → @Eq.{1} Real b c → @Eq.{1} Real (ec98438_1632_1_139 g v T i) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @ec98438_1632_1_145 g v T i

theorem ec98438_1632_1_745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) {b c : Real}, @Eq.{1} Real (ec98438_1632_1_139 g v T i) b → @Eq.{1} Real b c → @Eq.{1} Real (ec98438_1632_1_139 g v T i) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @ec98438_1632_1_729 g v T i

theorem ec98438_1632_1_763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) {b c_1 : Prop}, @Eq.{1} Prop (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i)) b → @Eq.{1} Prop b c_1 → @Eq.{1} Prop (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i)) c_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Eq.trans.{1} Prop (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i))

theorem ec98438_1632_1_764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v) → ∀ (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int), (∀ (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (k : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Int Int.instLEInt (@abs.{0} Int instLatticeInt Int.instAddGroup (M j k)) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T))) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec98438_1632_1_113 g T (ec98438_1632_1_246 g v T i M a b c)) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v)) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (hM : ∀ (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (k : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Int Int.instLEInt (@abs.{0} Int instLatticeInt Int.instAddGroup (M j k)) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ @ec98438_1632_1_1 (ec98438_1632_1_113 g T (ec98438_1632_1_246 g v T i M a b c)) (ec98438_1632_1_300 g v T i a b) (ec98438_1632_1_253 g T) (@Finset.sum_le_sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid Real.instPreorder (ec98438_1632_1_246 g v T i M a b c) (ec98438_1632_1_262 g v T i a b) (ec98438_1632_1_92 g T) ec98438_1632_1_35 fun (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (x : @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T))) (ec98438_1632_1_92 g T) j) ↦ @ec98438_1632_1_1 (ec98438_1632_1_80 (ec98438_1632_1_124 (ec98438_1632_1_737 g v T i a b j) (ec98438_1632_1_719 g T M c j))) (ec98438_1632_1_739 g v T i a b j (ec98438_1632_1_720 g T M c j)) (ec98438_1632_1_739 g v T i a b j (ec98438_1632_1_728 g v T i)) (@norm_mul_le.{0} Int ec98438_1632_1_51 (ec98438_1632_1_737 g v T i a b j) (ec98438_1632_1_719 g T M c j)) (@mul_le_mul_of_nonneg_left.{0} Real Real.instMul Real.instZero Real.instPreorder (ec98438_1632_1_738 g v T i a b j) (ec98438_1632_1_720 g T M c j) (ec98438_1632_1_728 g v T i) (@IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@Eq.mpr.{0} (ec98438_1632_1_13 (ec98438_1632_1_53 (ec98438_1632_1_740 g T M c j)) (ec98438_1632_1_757 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_757 g v T i)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_13 (ec98438_1632_1_53 (ec98438_1632_1_740 g T M c j)) (ec98438_1632_1_757 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_757 g v T i))) (@ec98438_1632_1_5 (ec98438_1632_1_45 (ec98438_1632_1_740 g T M c j)) (ec98438_1632_1_749 g T M c j) (fun (_a : Real) ↦ ec98438_1632_1_13 _a (ec98438_1632_1_757 g v T i)) (Int.norm_eq_abs (ec98438_1632_1_740 g T M c j)))) (@Eq.mpr.{0} (ec98438_1632_1_758 g T M c j (ec98438_1632_1_757 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_753 g v T i)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_758 g T M c j (ec98438_1632_1_757 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_753 g v T i))) (@ec98438_1632_1_5 (ec98438_1632_1_757 g v T i) (ec98438_1632_1_753 g v T i) (fun (_a : Real) ↦ ec98438_1632_1_758 g T M c j _a) (Real.exp_nat_mul (ec98438_1632_1_58 g v i) (ec98438_1632_1_744 g v T)))) (@Eq.mpr.{0} (ec98438_1632_1_758 g T M c j (ec98438_1632_1_753 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_758 g T M c j (ec98438_1632_1_753 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i))) (@ec98438_1632_1_5 (ec98438_1632_1_62 g v i) (ec98438_1632_1_742 g v i) (fun (_a : Real) ↦ ec98438_1632_1_758 g T M c j (ec98438_1632_1_83 _a (ec98438_1632_1_744 g v T))) (@Real.exp_log (ec98438_1632_1_742 g v i) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@ec98438_1632_1_3 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (ec98438_1632_1_741 g v i)) (@LT.lt.{0} Nat instLTNat ec98438_1632_1_32 (ec98438_1632_1_743 g v i)) (@Nat.cast_pos.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (ec98438_1632_1_743 g v i)) (@Nat.Prime.pos (ec98438_1632_1_743 g v i) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime_prime g v i)))))) (@cast.{0} (ec98438_1632_1_762 g T M c j (ec98438_1632_1_750 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i)) (@Eq.trans.{1} Prop (ec98438_1632_1_762 g T M c j (ec98438_1632_1_750 g v T i)) (ec98438_1632_1_762 g T M c j (ec98438_1632_1_754 g v T i)) (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i)) (@ec98438_1632_1_14 (ec98438_1632_1_750 g v T i) (ec98438_1632_1_754 g v T i) (ec98438_1632_1_762 g T M c j) (@Nat.cast_pow._simp_1.{0} Int Int.instSemiring (ec98438_1632_1_743 g v i) (ec98438_1632_1_744 g v T))) (@Eq.symm.{1} Prop (ec98438_1632_1_758 g T M c j (ec98438_1632_1_748 g v T i)) (ec98438_1632_1_762 g T M c j (ec98438_1632_1_752 g v T i)) (@ec98438_1632_1_763 g v T i M c j (ec98438_1632_1_761 g T M c j (ec98438_1632_1_751 g v T i)) (ec98438_1632_1_762 g T M c j (ec98438_1632_1_752 g v T i)) (@ec98438_1632_1_763 g v T i M c j (ec98438_1632_1_761 g T M c j (ec98438_1632_1_755 g v T i)) (ec98438_1632_1_761 g T M c j (ec98438_1632_1_751 g v T i)) (@congr.{1, 1} Real Prop (ec98438_1632_1_758 g T M c j) (ec98438_1632_1_761 g T M c j) (ec98438_1632_1_748 g v T i) (ec98438_1632_1_755 g v T i) (@congrArg.{1, 1} Real (Real → Prop) (ec98438_1632_1_749 g T M c j) (ec98438_1632_1_760 g T M c j) ec98438_1632_1_13 (@Int.cast_abs._simp_1.{0} Real Real.instRing Real.linearOrder Real.instIsStrictOrderedRing (ec98438_1632_1_740 g T M c j))) (@Nat.cast_pow._simp_1.{0} Real Real.semiring (ec98438_1632_1_743 g v i) (ec98438_1632_1_744 g v T))) (@ec98438_1632_1_5 (ec98438_1632_1_755 g v T i) (ec98438_1632_1_751 g v T i) (ec98438_1632_1_761 g T M c j) (@Eq.trans.{1} Real (ec98438_1632_1_755 g v T i) (@ec98438_1632_1_22 (@ec98438_1632_1_16 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (ec98438_1632_1_741 g v i) (ec98438_1632_1_744 g v T)) (ec98438_1632_1_751 g v T i) (@Nat.cast_pow.{0} Real Real.semiring (ec98438_1632_1_743 g v i) (ec98438_1632_1_744 g v T)) (@Eq.symm.{1} Real (ec98438_1632_1_751 g v T i) (ec98438_1632_1_746 g v T i) (@ec98438_1632_1_745 g v T i (ec98438_1632_1_747 g v T i) (ec98438_1632_1_746 g v T i) (@ec98438_1632_1_745 g v T i (ec98438_1632_1_17 (ec98438_1632_1_756 g v T i)) (ec98438_1632_1_747 g v T i) (@congrArg.{1, 1} Int Real (ec98438_1632_1_752 g v T i) (ec98438_1632_1_756 g v T i) ec98438_1632_1_17 (@Nat.cast_pow.{0} Int Int.instSemiring (ec98438_1632_1_743 g v i) (ec98438_1632_1_744 g v T))) (@Int.cast_pow.{0} Real Real.instRing (ec98438_1632_1_96 g v i) (ec98438_1632_1_744 g v T))) (@congrFun'.{1, 1} Nat Real (ec98438_1632_1_191 g v i) (ec98438_1632_1_143 g v i) (@congrArg.{1, 1} Real (Nat → Real) (ec98438_1632_1_120 g v i) (ec98438_1632_1_89 g v i) ec98438_1632_1_99 (@Int.cast_natCast.{0} Real ec98438_1632_1_15 (ec98438_1632_1_743 g v i))) (ec98438_1632_1_744 g v T))))))) (@Int.cast_le._simp_1.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real (@NonAssocCommRing.toNonAssocRing.{0} Real (@CommRing.toNonAssocCommRing.{0} Real Real.commRing))) Real.partialOrder ec98438_1632_1_35 Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec98438_1632_1_39 (@FloorSemiring.instCharZero.{0} Real ec98438_1632_1_7 Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing))) (ec98438_1632_1_759 g T M c j) (ec98438_1632_1_752 g v T i))))) (hM j c))))) (@norm_nonneg.{0} Int (@SeminormedAddCommGroup.toSeminormedAddGroup.{0} Int ec98438_1632_1_65) (ec98438_1632_1_737 g v T i a b j)))) (ec98438_1632_1_718 g v T hT i hi a b)

theorem ec98438_1632_1_765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v) → ∀ (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int), (∀ (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (k : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Int Int.instLEInt (@abs.{0} Int instLatticeInt Int.instAddGroup (M j k)) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T))) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec98438_1632_1_84 (@ec98438_1632_1_38 g T (@AddCommGroup.toAddCommMonoid.{0} Int (@SeminormedAddCommGroup.toAddCommGroup.{0} Int ec98438_1632_1_65)) (ec98438_1632_1_92 g T) (ec98438_1632_1_128 g v T i M a b c))) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v)) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (hM : ∀ (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (k : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Int Int.instLEInt (@abs.{0} Int instLatticeInt Int.instAddGroup (M j k)) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ @ec98438_1632_1_1 (ec98438_1632_1_84 (@ec98438_1632_1_38 g T (@AddCommGroup.toAddCommMonoid.{0} Int (@SeminormedAddCommGroup.toAddCommGroup.{0} Int ec98438_1632_1_65)) (ec98438_1632_1_92 g T) (ec98438_1632_1_128 g v T i M a b c))) (ec98438_1632_1_113 g T fun (i_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_84 (@ec98438_1632_1_30 (@instHMul.{0} Int Int.instMul) (ec98438_1632_1_61 g v T i a b i_1) (M i_1 c))) (ec98438_1632_1_253 g T) (@norm_sum_le.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Int ec98438_1632_1_65 (ec98438_1632_1_92 g T) (ec98438_1632_1_128 g v T i M a b c)) (ec98438_1632_1_764 g v T hT i hi M hM a b c)

theorem ec98438_1632_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v) → ∀ (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int), (∀ (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (k : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Int Int.instLEInt (@abs.{0} Int instLatticeInt Int.instAddGroup (M j k)) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T))) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), ec98438_1632_1_13 (ec98438_1632_1_285 g v T i M a b c) (ec98438_1632_1_253 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) i (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.star g v)) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (hM : ∀ (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (k : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T), @LE.le.{0} Int Int.instLEInt (@abs.{0} Int instLatticeInt Int.instAddGroup (M j k)) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ @Eq.mpr.{0} (ec98438_1632_1_13 (ec98438_1632_1_285 g v T i M a b c) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_45 (ec98438_1632_1_223 g v T i M a b c)) (ec98438_1632_1_253 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_1632_1_13 (ec98438_1632_1_285 g v T i M a b c) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_45 (ec98438_1632_1_223 g v T i M a b c)) (ec98438_1632_1_253 g T))) (@ec98438_1632_1_14 (ec98438_1632_1_277 g v T i M a b c) (ec98438_1632_1_223 g v T i M a b c) (fun (_a : Int) ↦ ec98438_1632_1_13 (ec98438_1632_1_45 _a) (ec98438_1632_1_253 g T)) (@Matrix.mul_apply.{0, 0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int (ec98438_1632_1_82 g T) Int.instMul Int.instAddCommMonoid (ec98438_1632_1_60 g v T i a) M b c))) (ec98438_1632_1_765 g v T hT i hi M hM a b c)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma mixed_tiny (hT : 0 < T) {i} (hi : i ≠ v.star)
    (M : Matrix (g.Deep T) (g.Col T) ℤ)
    (hM : ∀ j k, |M j k| ≤ (v.prime i : ℤ) ^ v.params.prec T)
    (a : Bool) (b : g.Row T) (c : g.Col T) :
    |((g.full T (v.z i) a * M) b c : ℝ)| ≤ exp (exp (-160 * g.size) * T * g.height) := by
  exact (@Eq.mpr (ec98438_1632_1_13 (ec98438_1632_1_288 g v T i M a b c) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_285 g v T i M a b c) (ec98438_1632_1_253 g T)) (@id (@Eq Prop (ec98438_1632_1_13 (ec98438_1632_1_288 g v T i M a b c) (ec98438_1632_1_253 g T)) (ec98438_1632_1_13 (ec98438_1632_1_285 g v T i M a b c) (ec98438_1632_1_253 g T))) (@ec98438_1632_1_5 (ec98438_1632_1_288 g v T i M a b c) (ec98438_1632_1_285 g v T i M a b c) (fun (_a : Real) ↦ ec98438_1632_1_13 _a (ec98438_1632_1_253 g T)) (@Eq.symm Real (ec98438_1632_1_285 g v T i M a b c) (ec98438_1632_1_288 g v T i M a b c) (Int.norm_eq_abs (ec98438_1632_1_277 g v T i M a b c))))) (ec98438_1632_1_766 g v T hT i hi M hM a b c))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

namespace Setup

variable {P} (C : Setup P)

theorem ec74239_2671_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 342304883847052721912848) ec74239_2671_1_166 (ec74239_2671_1_402 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2671_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2671_1_166 ec74239_2671_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_407 P C ec74239_2671_1_131 (ec74239_2671_1_91 P) (ec74239_2671_1_373 P C) (ec74239_2671_1_493 P C)

theorem ec74239_2671_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_91 P))) (Nat.mul (nat_lit 65536) ec74239_2671_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_418 P C (ec74239_2671_1_91 P) ec74239_2671_1_229 (nat_lit 65536) (ec74239_2671_1_498 P C)

theorem ec74239_2671_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_80 P) ec74239_2671_1_53) ec74239_2671_1_280 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_80 P) ec74239_2671_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_230 ec74239_2671_1_280) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_413 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_80 P) ec74239_2671_1_53) ec74239_2671_1_230 ec74239_2671_1_280 (ec74239_2671_1_500 P C)

theorem ec74239_2671_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 342304883847052721912848) ec74239_2671_1_166 (ec74239_2671_1_402 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2671_1_133 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2671_1_166 ec74239_2671_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_407 P C ec74239_2671_1_124 (ec74239_2671_1_133 P C) (ec74239_2671_1_366 P C) (ec74239_2671_1_506 P C)

theorem ec74239_2671_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (ec74239_2671_1_122 P C) ec74239_2671_1_223 → @Eq.{1} Real (ec74239_2671_1_133 P C) (ec74239_2671_1_122 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_221 ec74239_2671_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_419 P C (ec74239_2671_1_133 P C) (ec74239_2671_1_122 P C) ec74239_2671_1_221 ec74239_2671_1_223 (ec74239_2671_1_509 P C)

theorem ec74239_2671_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 342304883847052721912848) ec74239_2671_1_166 (ec74239_2671_1_402 P C)) (ec74239_2671_1_80 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2671_1_166 ec74239_2671_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_408 P C ec74239_2671_1_121 (ec74239_2671_1_80 P) (ec74239_2671_1_362 P C) (ec74239_2671_1_511 P C)

theorem ec74239_2671_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) ec74239_2671_1_53 ec74239_2671_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_80 P) ec74239_2671_1_53) (Nat.add ec74239_2671_1_220 ec74239_2671_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_409 P C (ec74239_2671_1_80 P) ec74239_2671_1_53 ec74239_2671_1_220 ec74239_2671_1_174 (ec74239_2671_1_517 P C)

theorem ec74239_2671_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 342304883847052721912848) ec74239_2671_1_166 (ec74239_2671_1_402 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2671_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2671_1_166 ec74239_2671_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_407 P C ec74239_2671_1_75 (ec74239_2671_1_99 P) (ec74239_2671_1_298 P C) (ec74239_2671_1_551 P C)

theorem ec74239_2671_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_99 P))) (Nat.mul (nat_lit 65536) ec74239_2671_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_418 P C (ec74239_2671_1_99 P) ec74239_2671_1_202 (nat_lit 65536) (ec74239_2671_1_556 P C)

theorem ec74239_2671_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_84 P) ec74239_2671_1_53) ec74239_2671_1_270 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_84 P) ec74239_2671_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_205 ec74239_2671_1_270) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_413 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_84 P) ec74239_2671_1_53) ec74239_2671_1_205 ec74239_2671_1_270 (ec74239_2671_1_560 P C)

theorem ec74239_2671_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 342304883847052721912848) ec74239_2671_1_166 (ec74239_2671_1_402 P C)) (ec74239_2671_1_84 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2671_1_166 ec74239_2671_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_408 P C ec74239_2671_1_60 (ec74239_2671_1_84 P) ec74239_2671_1_179 (ec74239_2671_1_574 P C)

theorem ec74239_2671_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) ec74239_2671_1_53 ec74239_2671_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_84 P) ec74239_2671_1_53) (Nat.add ec74239_2671_1_190 ec74239_2671_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_409 P C (ec74239_2671_1_84 P) ec74239_2671_1_53 ec74239_2671_1_190 ec74239_2671_1_174 (ec74239_2671_1_582 P C)

@[reducible] noncomputable def ec74239_2838_1_44 :
    Nat :=
  ec74239_2838_1_31 (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_52 :
    Nat :=
  Nat.mul (nat_lit 2) ec74239_2838_1_44

@[reducible] noncomputable def ec74239_2838_1_73 :
    Nat :=
  Nat.add ec74239_2838_1_52 ec74239_2838_1_55

theorem ec74239_2838_1_102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec74239_2838_1_101 P C).2

theorem ec74239_2838_1_105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_2838_1_100 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_2838_1_103 P).1

theorem ec74239_2838_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_122 P C

theorem ec74239_2838_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_102 P C

theorem ec74239_2838_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C

theorem ec74239_2838_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C

theorem ec74239_2838_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_642 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_649 P C) (ec74239_2838_1_642 P C) ((ec74239_2838_1_645 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_104 P) (ec74239_2838_1_105 P)) (ec74239_2838_1_651 P C)) (ec74239_2838_1_657 P C h)

theorem ec74239_2838_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_644 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_2838_1_644 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_2838_1_644 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_2838_1_646 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_121 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_642 P C) (ec74239_2838_1_646 P C) (ec74239_2838_1_658 P C h) (ec74239_2838_1_654 P C)))

theorem ec74239_2838_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_647 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_2838_1_647 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_2838_1_647 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_2838_1_644 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec74239_2838_1_648 P C).1 (ec74239_2838_1_125 P)) (ec74239_2838_1_659 P C h))

theorem ec74239_2838_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_655 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_647 P C) (ec74239_2838_1_655 P C) (ec74239_2838_1_660 P C h) (ec74239_2838_1_650 P C)

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


