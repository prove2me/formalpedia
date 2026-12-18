-- Prove2me | Definitions.hex_af.hex_cf.Def_OAIQ847CP009
-- name    : OAIQ847CP009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:18:34.793473+00:00
-- url     : https://prove2.me/theorems/afcf3fb6-845b-5f1e-8a1a-944421019589
-- title:
--   Definitions bundle OAIQ847CP009 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2229 declarations of OpenAI's Lean: 2229 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1002`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1054`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1070`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11715`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11718`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11724`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11735`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11740`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11743`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11761`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11768`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11774`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1178`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11792`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11802`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11804`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11816`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11842`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11846`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11852`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11869`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11875`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11878`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11880`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11890`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11895`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11904`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11906`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11909`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11916`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11922`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11944`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11966`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11967`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11972`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11975`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11984`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11986`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_12006` and 2189 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean), [`Transcendence_Mobile_Good`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Good.lean), [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP000`, `OAIQ847CP001`, `OAIQ847CP002`, `OAIQ847CP003` and `OAIQ847CP004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP014`, `OAIQ847CP015`, `OAIQ847CP016` and `OAIQ847CP017`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_09.hex_22.Def_OAIQ847CP000
import Definitions.hex_af.hex_47.Def_OAIQ847CP001
import Definitions.hex_96.hex_79.Def_OAIQ847CP002
import Definitions.hex_6a.hex_1d.Def_OAIQ847CP003
import Definitions.hex_91.hex_9c.Def_OAIQ847CP004

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction Filter

@[reducible] noncomputable def ec53842_526_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_183 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_205 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec53842_526_1_64

@[reducible] noncomputable def ec53842_526_1_233 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec53842_526_1_64

@[reducible] noncomputable def ec53842_526_1_271 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec53842_526_1_64

@[reducible] noncomputable def ec53842_526_1_323 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_526_1_174

@[reducible] noncomputable def ec53842_526_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_183

@[reducible] noncomputable def ec53842_526_1_496 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_526_1_335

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

@[reducible] noncomputable def ec53842_526_1_513 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335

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

@[reducible] noncomputable def ec53842_526_1_539 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_335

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

@[reducible] noncomputable def ec53842_526_1_655 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_539

@[reducible] noncomputable def ec53842_526_1_669 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_563

@[reducible] noncomputable def ec53842_526_1_745 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_513

@[reducible] noncomputable def ec53842_526_1_764 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  ec53842_526_1_233 ec53842_526_1_205

@[reducible] noncomputable def ec53842_526_1_767 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_540

@[reducible] noncomputable def ec53842_526_1_780 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520

@[reducible] noncomputable def ec53842_526_1_786 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506

@[reducible] noncomputable def ec53842_526_1_1302 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  ec53842_526_1_764 ec53842_526_1_205

@[reducible] noncomputable def ec53842_526_1_1329 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_342

@[reducible] noncomputable def ec53842_526_1_1513 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 3)

@[reducible] noncomputable def ec53842_526_1_1638 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1644 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1675 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1696 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1731 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1737 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1696

@[reducible] noncomputable def ec53842_526_1_1752 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1762 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1769 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1770 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1774 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1778 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1779 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1786 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1789 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1796 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1804 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1808 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1809 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_526_1_1513 (ec53842_526_1_140 i)

@[reducible] noncomputable def ec53842_526_1_1811 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec53842_526_1_1696

@[reducible] noncomputable def ec53842_526_1_1812 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53842_526_1_1696

@[reducible] noncomputable def ec53842_526_1_1818 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1829 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804

@[reducible] noncomputable def ec53842_526_1_1905 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804

@[reducible] noncomputable def ec53842_526_1_1989 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_1804

@[reducible] noncomputable def ec53842_526_1_2155 :
    Real → Real :=
  ec53842_526_1_473 ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_2272 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_1675

@[reducible] noncomputable def ec53842_526_1_2431 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_496 ec53842_526_1_1812

@[reducible] noncomputable def ec53842_526_1_2433 :
    Real :=
  ec53842_526_1_745 ec53842_526_1_1774

@[reducible] noncomputable def ec53842_526_1_2438 :
    Real :=
  ec53842_526_1_745 ec53842_526_1_1778

@[reducible] noncomputable def ec53842_526_1_2528 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 3)

@[reducible] noncomputable def ec53842_526_1_2545 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 3)

@[reducible] noncomputable def ec53842_526_1_2556 :
    Real :=
  ec53842_526_1_2155 ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_2636 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_526_1_64 :=
  ec53842_526_1_233 ec53842_526_1_1302 ec53842_526_1_1302

@[reducible] noncomputable def ec53842_526_1_2699 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_767 ec53842_526_1_1989

@[reducible] noncomputable def ec53842_526_1_2796 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_526_1_2528 (ec53842_526_1_140 i)

@[reducible] noncomputable def ec53842_526_1_2804 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_526_1_2545 (ec53842_526_1_140 i)

@[reducible] noncomputable def ec53842_526_1_3225 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_2699

@[reducible] noncomputable def ec53842_526_1_3282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_1675 ec53842_526_1_1989

@[reducible] noncomputable def ec53842_526_1_3284 :
    Real :=
  ec53842_526_1_1829 ec53842_526_1_1752

@[reducible] noncomputable def ec53842_526_1_3341 :
    Real :=
  ec53842_526_1_1829 ec53842_526_1_1796

@[reducible] noncomputable def ec53842_526_1_3358 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (nat_lit 3)

@[reducible] noncomputable def ec53842_526_1_3558 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_526_1_3358 (ec53842_526_1_140 i)

@[reducible] noncomputable def ec53842_526_1_3673 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_3282

@[reducible] noncomputable def ec53842_526_1_3857 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3)

@[reducible] noncomputable def ec53842_526_1_4005 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec53842_526_1_3857 (ec53842_526_1_140 i)

@[reducible] noncomputable def ec53842_526_1_6445 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec53842_526_1_6470 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6482 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_2410 s)

@[reducible] noncomputable def ec53842_526_1_6483 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6434 s ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_6491 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_140 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6497 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_2410 s)

@[reducible] noncomputable def ec53842_526_1_6500 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6434 s ec53842_526_1_786

@[reducible] noncomputable def ec53842_526_1_6503 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6510 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)

@[reducible] noncomputable def ec53842_526_1_6522 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6523 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6551 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6554 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)

@[reducible] noncomputable def ec53842_526_1_6567 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6574 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2155 (ec53842_526_1_6480 s)

@[reducible] noncomputable def ec53842_526_1_6577 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6580 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6444 p)

@[reducible] noncomputable def ec53842_526_1_6597 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2155 (ec53842_526_1_6472 s)

@[reducible] noncomputable def ec53842_526_1_6598 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6502 s)

@[reducible] noncomputable def ec53842_526_1_6611 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6453 s)

@[reducible] noncomputable def ec53842_526_1_6627 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6631 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6551 s ec53842_526_1_1804

@[reducible] noncomputable def ec53842_526_1_6633 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6496 s)

@[reducible] noncomputable def ec53842_526_1_6634 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)

@[reducible] noncomputable def ec53842_526_1_6636 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_526_1_6469 s)

@[reducible] noncomputable def ec53842_526_1_6637 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6643 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_526_1_6483 s)

@[reducible] noncomputable def ec53842_526_1_6644 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6647 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)

@[reducible] noncomputable def ec53842_526_1_6649 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_6650 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6502 s)

@[reducible] noncomputable def ec53842_526_1_6657 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53842_526_1_6522 s)

@[reducible] noncomputable def ec53842_526_1_6658 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6659 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)

@[reducible] noncomputable def ec53842_526_1_6662 :
    Nat.Primes → Real → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6580 p)

@[reducible] noncomputable def ec53842_526_1_6663 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6500 s)

@[reducible] noncomputable def ec53842_526_1_6666 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6668 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6537 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6669 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30000) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6670 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6498 s)

@[reducible] noncomputable def ec53842_526_1_6672 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6469 s)

@[reducible] noncomputable def ec53842_526_1_6673 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6674 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6675 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s)

@[reducible] noncomputable def ec53842_526_1_6676 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6677 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6531 s)

@[reducible] noncomputable def ec53842_526_1_6678 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6553 s ec53842_526_1_780

@[reducible] noncomputable def ec53842_526_1_6679 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6680 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6681 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6495 s)

@[reducible] noncomputable def ec53842_526_1_6683 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6473 s)

@[reducible] noncomputable def ec53842_526_1_6686 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6551 s ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6687 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)

@[reducible] noncomputable def ec53842_526_1_6690 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6526 s)

@[reducible] noncomputable def ec53842_526_1_6691 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6694 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6698 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_6700 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6703 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6704 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6536 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6705 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6706 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6707 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6513 s)

@[reducible] noncomputable def ec53842_526_1_6708 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec53842_526_1_6529 s)

@[reducible] noncomputable def ec53842_526_1_6711 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12000) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6712 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6479 s)

@[reducible] noncomputable def ec53842_526_1_6713 :
    Nat.Primes → Real → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6554 p)

@[reducible] noncomputable def ec53842_526_1_6714 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6509 s)

@[reducible] noncomputable def ec53842_526_1_6717 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6537 s)

@[reducible] noncomputable def ec53842_526_1_6718 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6720 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6493 s)

@[reducible] noncomputable def ec53842_526_1_6721 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6576 s ec53842_526_1_780

@[reducible] noncomputable def ec53842_526_1_6722 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6723 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6500 s)

@[reducible] noncomputable def ec53842_526_1_6724 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25000) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6726 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6728 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)

@[reducible] noncomputable def ec53842_526_1_6729 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6730 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6732 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20000) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6734 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6472 s)

@[reducible] noncomputable def ec53842_526_1_6735 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6738 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6739 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6529 s)

@[reducible] noncomputable def ec53842_526_1_6749 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6606 s)

@[reducible] noncomputable def ec53842_526_1_6751 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_6662 p ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6752 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2155 (ec53842_526_1_6638 s)

@[reducible] noncomputable def ec53842_526_1_6753 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)

@[reducible] noncomputable def ec53842_526_1_6754 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6575 s)

@[reducible] noncomputable def ec53842_526_1_6755 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6609 s)

@[reducible] noncomputable def ec53842_526_1_6756 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1829 (ec53842_526_1_6634 s)

@[reducible] noncomputable def ec53842_526_1_6760 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)

@[reducible] noncomputable def ec53842_526_1_6762 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)

@[reducible] noncomputable def ec53842_526_1_6766 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6717 s)

@[reducible] noncomputable def ec53842_526_1_6771 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6739 s)

@[reducible] noncomputable def ec53842_526_1_6772 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6773 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6607 s)

@[reducible] noncomputable def ec53842_526_1_6774 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6577 s) ec53842_526_1_1812

@[reducible] noncomputable def ec53842_526_1_6775 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s)

@[reducible] noncomputable def ec53842_526_1_6779 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)

@[reducible] noncomputable def ec53842_526_1_6780 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6561 s)

@[reducible] noncomputable def ec53842_526_1_6781 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_6713 p ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6784 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6680 s B)

@[reducible] noncomputable def ec53842_526_1_6789 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)

@[reducible] noncomputable def ec53842_526_1_6790 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)

@[reducible] noncomputable def ec53842_526_1_6791 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)

@[reducible] noncomputable def ec53842_526_1_6793 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6679 s)

@[reducible] noncomputable def ec53842_526_1_6794 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6795 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1829 (ec53842_526_1_6687 s)

@[reducible] noncomputable def ec53842_526_1_6796 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6607 s) ec53842_526_1_563

@[reducible] noncomputable def ec53842_526_1_6797 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6580 p)

@[reducible] noncomputable def ec53842_526_1_6798 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2155 (ec53842_526_1_6701 s)

@[reducible] noncomputable def ec53842_526_1_6799 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6554 p) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6803 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6569 b inst)

@[reducible] noncomputable def ec53842_526_1_6806 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6569 b inst)

@[reducible] noncomputable def ec53842_526_1_6812 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_526_1_6678 s)

@[reducible] noncomputable def ec53842_526_1_6814 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)

@[reducible] noncomputable def ec53842_526_1_6815 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6793 s ec53842_526_1_1786

@[reducible] noncomputable def ec53842_526_1_6817 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6647 s)

@[reducible] noncomputable def ec53842_526_1_6819 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6694 s) ec53842_526_1_1796

@[reducible] noncomputable def ec53842_526_1_6820 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6821 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6775 s)

@[reducible] noncomputable def ec53842_526_1_6822 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6632 s)

@[reducible] noncomputable def ec53842_526_1_6826 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6727 s)

@[reducible] noncomputable def ec53842_526_1_6827 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_6828 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6630 s)

@[reducible] noncomputable def ec53842_526_1_6830 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6675 s)

@[reducible] noncomputable def ec53842_526_1_6837 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)

@[reducible] noncomputable def ec53842_526_1_6840 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6510 s) (ec53842_526_1_6445 B)

@[reducible] noncomputable def ec53842_526_1_6848 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6784 s B ec53842_526_1_1770

@[reducible] noncomputable def ec53842_526_1_6849 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_6721 s)

@[reducible] noncomputable def ec53842_526_1_6854 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6672 s) ec53842_526_1_1811

@[reducible] noncomputable def ec53842_526_1_6856 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6647 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6862 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s)

@[reducible] noncomputable def ec53842_526_1_6866 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s)

@[reducible] noncomputable def ec53842_526_1_6868 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)

@[reducible] noncomputable def ec53842_526_1_6870 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6726 s)

@[reducible] noncomputable def ec53842_526_1_6874 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6646 b inst)

@[reducible] noncomputable def ec53842_526_1_6877 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6717 s)

@[reducible] noncomputable def ec53842_526_1_6878 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec53842_526_1_6721 s)

@[reducible] noncomputable def ec53842_526_1_6881 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2048) (ec53842_526_1_6721 s)

@[reducible] noncomputable def ec53842_526_1_6885 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6646 b inst)

@[reducible] noncomputable def ec53842_526_1_6887 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6723 s) ec53842_526_1_1796

@[reducible] noncomputable def ec53842_526_1_6888 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6892 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6679 s)

@[reducible] noncomputable def ec53842_526_1_6894 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4096) (ec53842_526_1_6721 s)

@[reducible] noncomputable def ec53842_526_1_6896 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_6912 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6878 s)

@[reducible] noncomputable def ec53842_526_1_6913 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6888 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6915 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6916 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6747 s)

@[reducible] noncomputable def ec53842_526_1_6917 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6789 s) ec53842_526_1_1796

@[reducible] noncomputable def ec53842_526_1_6918 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6794 s)

@[reducible] noncomputable def ec53842_526_1_6919 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6862 s)

@[reducible] noncomputable def ec53842_526_1_6922 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)

@[reducible] noncomputable def ec53842_526_1_6924 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6927 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6761 s p)

@[reducible] noncomputable def ec53842_526_1_6929 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6783 s)

@[reducible] noncomputable def ec53842_526_1_6930 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)

@[reducible] noncomputable def ec53842_526_1_6931 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6763 s)

@[reducible] noncomputable def ec53842_526_1_6932 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)

@[reducible] noncomputable def ec53842_526_1_6935 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6762 p)

@[reducible] noncomputable def ec53842_526_1_6940 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6888 s ec53842_526_1_540

@[reducible] noncomputable def ec53842_526_1_6943 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6946 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_6949 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec53842_526_1_6794 s)

@[reducible] noncomputable def ec53842_526_1_6952 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6956 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)

@[reducible] noncomputable def ec53842_526_1_6969 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6662 p (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_6970 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6919 s ec53842_526_1_1786

@[reducible] noncomputable def ec53842_526_1_6977 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6919 s ec53842_526_1_1752

@[reducible] noncomputable def ec53842_526_1_6979 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6572 s (ec53842_526_1_6580 p)

@[reducible] noncomputable def ec53842_526_1_6987 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6572 s (ec53842_526_1_6554 p)

@[reducible] noncomputable def ec53842_526_1_6988 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6919 s ec53842_526_1_1789

@[reducible] noncomputable def ec53842_526_1_6991 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6862 s)

@[reducible] noncomputable def ec53842_526_1_6995 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6930 s B)

@[reducible] noncomputable def ec53842_526_1_6998 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6713 p (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_7004 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec53842_526_1_6814 s)

@[reducible] noncomputable def ec53842_526_1_7007 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6890 s B)

@[reducible] noncomputable def ec53842_526_1_7010 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6919 s ec53842_526_1_1769

@[reducible] noncomputable def ec53842_526_1_7011 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6868 s) ec53842_526_1_1778

@[reducible] noncomputable def ec53842_526_1_7018 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6866 s)

@[reducible] noncomputable def ec53842_526_1_7021 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6868 s)

@[reducible] noncomputable def ec53842_526_1_7023 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6952 s)

@[reducible] noncomputable def ec53842_526_1_7024 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6844 s B)

@[reducible] noncomputable def ec53842_526_1_7043 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_7023 s ec53842_526_1_1762

@[reducible] noncomputable def ec53842_526_1_7044 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6760 s) (ec53842_526_1_6445 B)

@[reducible] noncomputable def ec53842_526_1_7050 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6987 s p)

@[reducible] noncomputable def ec53842_526_1_7070 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6779 s) (ec53842_526_1_6445 B)

@[reducible] noncomputable def ec53842_526_1_7080 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)

@[reducible] noncomputable def ec53842_526_1_7084 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6976 s p)

@[reducible] noncomputable def ec53842_526_1_7089 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6572 s (ec53842_526_1_6781 p)

@[reducible] noncomputable def ec53842_526_1_7090 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6981 s b inst)

@[reducible] noncomputable def ec53842_526_1_7091 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7005 s)

@[reducible] noncomputable def ec53842_526_1_7100 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6969 s p)

@[reducible] noncomputable def ec53842_526_1_7103 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6987 s p)

@[reducible] noncomputable def ec53842_526_1_7111 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6979 s p)

@[reducible] noncomputable def ec53842_526_1_7114 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6978 s)

@[reducible] noncomputable def ec53842_526_1_7116 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)

@[reducible] noncomputable def ec53842_526_1_7117 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6572 s (ec53842_526_1_6751 p)

@[reducible] noncomputable def ec53842_526_1_7118 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_526_1_6987 s p)

@[reducible] noncomputable def ec53842_526_1_7124 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6888 s (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_7130 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6998 s p)

@[reducible] noncomputable def ec53842_526_1_7132 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6981 s b inst)

@[reducible] noncomputable def ec53842_526_1_7156 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7053 s b inst)

@[reducible] noncomputable def ec53842_526_1_7165 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7060 s b inst)

@[reducible] noncomputable def ec53842_526_1_7170 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7053 s b inst)

@[reducible] noncomputable def ec53842_526_1_7172 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7055 s b inst)

@[reducible] noncomputable def ec53842_526_1_7188 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7124 s b inst)

@[reducible] noncomputable def ec53842_526_1_7189 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6762 p) (ec53842_526_1_6649 s)

@[reducible] noncomputable def ec53842_526_1_7205 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7103 s p) ec53842_526_1_1778

@[reducible] noncomputable def ec53842_526_1_7206 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7116 s)

@[reducible] noncomputable def ec53842_526_1_7209 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6787 b inst (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_7251 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7159 s b inst)

@[reducible] noncomputable def ec53842_526_1_7266 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7281 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7287 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7200 s B)

@[reducible] noncomputable def ec53842_526_1_7306 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6787 b inst (ec53842_526_1_6913 s)

@[reducible] noncomputable def ec53842_526_1_7341 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7247 s p)

@[reducible] noncomputable def ec53842_526_1_7346 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)

@[reducible] noncomputable def ec53842_526_1_7347 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7247 s p)

@[reducible] noncomputable def ec53842_526_1_7350 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7219 s p)

@[reducible] noncomputable def ec53842_526_1_7352 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7249 s B)

@[reducible] noncomputable def ec53842_526_1_7353 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)

@[reducible] noncomputable def ec53842_526_1_7359 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7266 s p)

@[reducible] noncomputable def ec53842_526_1_7372 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7266 s p)

@[reducible] noncomputable def ec53842_526_1_7385 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6995 s B (ec53842_526_1_6837 s)

@[reducible] noncomputable def ec53842_526_1_7389 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7266 s p) ec53842_526_1_512

@[reducible] noncomputable def ec53842_526_1_7405 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6929 s) (ec53842_526_1_6946 s B)

@[reducible] noncomputable def ec53842_526_1_7430 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6956 s p) (ec53842_526_1_6932 s)

@[reducible] noncomputable def ec53842_526_1_7435 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6932 s) (ec53842_526_1_6922 s p)

@[reducible] noncomputable def ec53842_526_1_7464 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_7372 s p)

@[reducible] noncomputable def ec53842_526_1_7481 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7401 s B)

@[reducible] noncomputable def ec53842_526_1_7493 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_7401 s B)

@[reducible] noncomputable def ec53842_526_1_7507 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6608 s B) (ec53842_526_1_7266 s p)

@[reducible] noncomputable def ec53842_526_1_7510 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7124 s b inst) (ec53842_526_1_6940 s)

@[reducible] noncomputable def ec53842_526_1_7539 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7483 s B)

@[reducible] noncomputable def ec53842_526_1_7542 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7494 s p B)

@[reducible] noncomputable def ec53842_526_1_7591 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7557 s B)

@[reducible] noncomputable def ec53842_526_1_7627 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7589 s p)

@[reducible] noncomputable def ec53842_526_1_7662 :
    Nat → Nat.Primes → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7639 s p b inst)

@[reducible] noncomputable def ec53842_526_1_10054 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6946 s B

@[reducible] noncomputable def ec53842_526_1_10066 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6930 s B

@[reducible] noncomputable def ec53842_526_1_10889 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6680 s B

@[reducible] noncomputable def ec53842_526_1_10890 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6946 s B

@[reducible] noncomputable def ec53842_526_1_10945 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7481 s B

@[reducible] noncomputable def ec53842_526_1_10947 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7287 s B

@[reducible] noncomputable def ec53842_526_1_10953 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6930 s B

@[reducible] noncomputable def ec53842_526_1_11022 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7493 s B

@[reducible] noncomputable def ec53842_526_1_11028 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6930 s B

@[reducible] noncomputable def ec53842_526_1_11038 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7591 s B

@[reducible] noncomputable def ec53842_526_1_11040 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6680 s B

@[reducible] noncomputable def ec53842_526_1_11055 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11028 s B

@[reducible] noncomputable def ec53842_526_1_11071 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11038 s B

@[reducible] noncomputable def ec53842_526_1_11080 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11040 s B

@[reducible] noncomputable def ec53842_526_1_11101 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6806 b inst

@[reducible] noncomputable def ec53842_526_1_11105 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7170 s b inst

@[reducible] noncomputable def ec53842_526_1_11106 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7090 s b inst

@[reducible] noncomputable def ec53842_526_1_11119 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7266 s p

@[reducible] noncomputable def ec53842_526_1_11120 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7103 s p

@[reducible] noncomputable def ec53842_526_1_11121 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6987 s p

@[reducible] noncomputable def ec53842_526_1_11124 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7347 s p

@[reducible] noncomputable def ec53842_526_1_11130 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6922 s p

@[reducible] noncomputable def ec53842_526_1_11140 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7346 s p

@[reducible] noncomputable def ec53842_526_1_11142 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7103 s p

@[reducible] noncomputable def ec53842_526_1_11148 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7347 s p

@[reducible] noncomputable def ec53842_526_1_11161 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7372 s p

@[reducible] noncomputable def ec53842_526_1_11163 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7266 s p

@[reducible] noncomputable def ec53842_526_1_11166 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6987 s p

@[reducible] noncomputable def ec53842_526_1_11170 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6922 s p

@[reducible] noncomputable def ec53842_526_1_11177 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7350 s p

@[reducible] noncomputable def ec53842_526_1_11181 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7281 s p

@[reducible] noncomputable def ec53842_526_1_11186 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7341 s p

@[reducible] noncomputable def ec53842_526_1_11191 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6946 s B

@[reducible] noncomputable def ec53842_526_1_11193 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7044 s B

@[reducible] noncomputable def ec53842_526_1_11202 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6706 b inst

@[reducible] noncomputable def ec53842_526_1_11206 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7209 s b inst

@[reducible] noncomputable def ec53842_526_1_11208 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7165 s b inst

@[reducible] noncomputable def ec53842_526_1_11218 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7188 s b inst

@[reducible] noncomputable def ec53842_526_1_11219 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7124 s b inst

@[reducible] noncomputable def ec53842_526_1_11237 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7266 s p

@[reducible] noncomputable def ec53842_526_1_11239 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7103 s p

@[reducible] noncomputable def ec53842_526_1_11240 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6987 s p

@[reducible] noncomputable def ec53842_526_1_11255 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7007 s B

@[reducible] noncomputable def ec53842_526_1_11258 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7352 s B

@[reducible] noncomputable def ec53842_526_1_11269 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7103 s p

@[reducible] noncomputable def ec53842_526_1_11271 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6956 s p

@[reducible] noncomputable def ec53842_526_1_11272 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6946 s B

@[reducible] noncomputable def ec53842_526_1_11273 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7346 s p

@[reducible] noncomputable def ec53842_526_1_11274 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7266 s p

@[reducible] noncomputable def ec53842_526_1_11276 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6987 s p

@[reducible] noncomputable def ec53842_526_1_11278 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7024 s B

@[reducible] noncomputable def ec53842_526_1_11323 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7266 s p

@[reducible] noncomputable def ec53842_526_1_11324 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7103 s p

@[reducible] noncomputable def ec53842_526_1_11325 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6644 s B

@[reducible] noncomputable def ec53842_526_1_11326 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6946 s B

@[reducible] noncomputable def ec53842_526_1_11352 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_7542 s p B

@[reducible] noncomputable def ec53842_526_1_11359 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_11323 s p

@[reducible] noncomputable def ec53842_526_1_11360 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_11324 s p

@[reducible] noncomputable def ec53842_526_1_11361 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11326 s B

@[reducible] noncomputable def ec53842_526_1_11372 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11352 s p B

@[reducible] noncomputable def ec53842_526_1_11402 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7103 s p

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

@[reducible] noncomputable def ec53842_1252_1_349 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec53842_1252_1_278

@[reducible] noncomputable def ec53842_1252_1_402 :
    Nat → Real :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_430 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec53842_1252_1_278 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec53842_1252_1_278

@[reducible] noncomputable def ec53842_1252_1_490 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_541 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec53842_1252_1_278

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

@[reducible] noncomputable def ec53842_1252_1_1308 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  ec53842_1252_1_541 ec53842_1252_1_349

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

@[reducible] noncomputable def ec53842_1252_1_2204 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  ec53842_1252_1_1308 ec53842_1252_1_349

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

@[reducible] noncomputable def ec53842_1252_1_4230 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  ec53842_1252_1_541 ec53842_1252_1_2204 ec53842_1252_1_2204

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

@[reducible] noncomputable def ec53842_1252_1_7072 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  ec53842_1252_1_541 ec53842_1252_1_4230 ec53842_1252_1_4230

@[reducible] noncomputable def ec53842_1252_1_7149 :
    (ι : Type) → Fintype ι → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6987 ι ec_h0 c) (nat_lit 3)

@[reducible] noncomputable def ec53842_1252_1_7439 :
    (ι : Type) → Fintype ι → Nat → Nat → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c i : Nat) ↦ ec53842_1252_1_7149 ι ec_h0 c (ec53842_1252_1_239 i)

@[reducible] noncomputable def ec53842_1252_1_9456 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec53842_1252_1_278 :=
  ec53842_1252_1_541 ec53842_1252_1_7072 ec53842_1252_1_7072

@[reducible] noncomputable def ec53842_1252_1_11715 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_872 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11718 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11724 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 s)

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

@[reducible] noncomputable def ec53842_1252_1_11802 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_11804 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_6987 ι ec_h0 c

@[reducible] noncomputable def ec53842_1252_1_11816 :
    Nat → Real :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_239 k)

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

@[reducible] noncomputable def ec53842_1252_1_19754 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec53842_1252_1_19811 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19828 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19832 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19734 s B) ec53842_1252_1_965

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

@[reducible] noncomputable def ec53842_1252_1_19900 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19787 s B)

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
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Scales
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

@[reducible] noncomputable def ec99905_771_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_771_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17177120410173440))

@[reducible] noncomputable def ec99905_771_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892))

@[reducible] noncomputable def ec99905_771_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec99905_771_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740))

@[reducible] noncomputable def ec99905_771_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596))

@[reducible] noncomputable def ec99905_771_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_1511_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_16

@[reducible] noncomputable def ec99905_1511_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1511_1_15

@[reducible] noncomputable def ec99905_1511_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680))

@[reducible] noncomputable def ec99905_1511_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_1511_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_1511_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_1511_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_1511_1_36))))

@[reducible] noncomputable def ec99905_1511_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123

@[reducible] noncomputable def ec99905_1511_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1511_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116

@[reducible] noncomputable def ec99905_1511_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

@[reducible] noncomputable def ec99905_1511_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223

@[reducible] noncomputable def ec99905_1801_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_3

@[reducible] noncomputable def ec99905_1801_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1801_1_11

@[reducible] noncomputable def ec99905_1801_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_12

@[reducible] noncomputable def ec99905_1801_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_1801_1_0

@[reducible] noncomputable def ec99905_1801_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_16

@[reducible] noncomputable def ec99905_1801_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_1801_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_1801_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_1801_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_1801_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512))

@[reducible] noncomputable def ec99905_1801_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200))

@[reducible] noncomputable def ec99905_1801_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_1801_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_122

@[reducible] noncomputable def ec99905_1801_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64

@[reducible] noncomputable def ec99905_1801_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_1801_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67

@[reducible] noncomputable def ec99905_1801_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75

@[reducible] noncomputable def ec99905_1801_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1801_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65

@[reducible] noncomputable def ec99905_1801_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

@[reducible] noncomputable def ec99905_1801_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

@[reducible] noncomputable def ec99905_1801_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144

@[reducible] noncomputable def ec99905_1801_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166

@[reducible] noncomputable def ec99905_1801_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212

@[reducible] noncomputable def ec99905_2041_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_24

@[reducible] noncomputable def ec99905_2041_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_32

@[reducible] noncomputable def ec99905_2041_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_30

@[reducible] noncomputable def ec99905_2041_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_16

@[reducible] noncomputable def ec99905_2041_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_39

@[reducible] noncomputable def ec99905_2041_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2041_1_38

@[reducible] noncomputable def ec99905_2041_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_33

@[reducible] noncomputable def ec99905_2041_1_102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_112 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_74

@[reducible] noncomputable def ec99905_2041_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_56

@[reducible] noncomputable def ec99905_2041_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_51

@[reducible] noncomputable def ec99905_2041_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106

@[reducible] noncomputable def ec99905_2041_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124

@[reducible] noncomputable def ec99905_2041_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130

@[reducible] noncomputable def ec99905_2041_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_117

@[reducible] noncomputable def ec99905_2041_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_2041_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec99905_2041_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec99905_2041_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99905_2041_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684))

@[reducible] noncomputable def ec99905_2041_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088))

@[reducible] noncomputable def ec99905_2041_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088))

@[reducible] noncomputable def ec99905_2041_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188))

@[reducible] noncomputable def ec99905_2041_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188))

@[reducible] noncomputable def ec99905_2041_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_2041_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700))

@[reducible] noncomputable def ec99905_2041_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160))

@[reducible] noncomputable def ec99905_2041_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160))

@[reducible] noncomputable def ec99905_2041_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600))

@[reducible] noncomputable def ec99905_2041_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188))

@[reducible] noncomputable def ec99905_2041_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508))

@[reducible] noncomputable def ec99905_2041_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_2041_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432))

@[reducible] noncomputable def ec99905_2041_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_2041_1_25 ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2041_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876))

@[reducible] noncomputable def ec99905_2041_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_2041_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280))

@[reducible] noncomputable def ec99905_2041_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096))

@[reducible] noncomputable def ec99905_2041_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340

@[reducible] noncomputable def ec99905_2041_1_530 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_2041_1_77 (@Nat.instNeZeroSucc ec99905_2041_1_49))))

@[reducible] noncomputable def ec99905_2041_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330

@[reducible] noncomputable def ec99905_2041_1_558 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320

@[reducible] noncomputable def ec99905_2041_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  ec99905_2041_1_57 ec99905_2041_1_152 ec99905_2041_1_321

@[reducible] noncomputable def ec99905_2041_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284

@[reducible] noncomputable def ec99905_2041_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513

@[reducible] noncomputable def ec99905_2041_1_703 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2041_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271

@[reducible] noncomputable def ec99905_2041_1_704 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306

@[reducible] noncomputable def ec99905_2041_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281

@[reducible] noncomputable def ec99905_2041_1_720 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286

@[reducible] noncomputable def ec99905_2041_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625

@[reducible] noncomputable def ec99905_2041_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

@[reducible] noncomputable def ec99905_2041_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720

@[reducible] noncomputable def ec99905_2041_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707

@[reducible] noncomputable def ec99905_2041_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555

@[reducible] noncomputable def ec99905_2041_1_836 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

@[reducible] noncomputable def ec99905_2041_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

@[reducible] noncomputable def ec99905_2041_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

@[reducible] noncomputable def ec99905_2545_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_2545_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2639_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec99905_2639_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_36 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_2639_1_10

@[reducible] noncomputable def ec99905_2639_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2639_1_23

@[reducible] noncomputable def ec99905_2639_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_0

@[reducible] noncomputable def ec99905_2639_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34

@[reducible] noncomputable def ec99905_2639_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65

@[reducible] noncomputable def ec99905_2639_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335286009876))

@[reducible] noncomputable def ec99905_2639_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_2639_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 787218472))

@[reducible] noncomputable def ec99905_2639_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371327016))

@[reducible] noncomputable def ec99905_2639_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_2639_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1425961000))

@[reducible] noncomputable def ec99905_2639_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12120))

@[reducible] noncomputable def ec99905_2639_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_2639_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99905_2639_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727656))

@[reducible] noncomputable def ec99905_2639_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727636))

@[reducible] noncomputable def ec99905_2639_1_238 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_2639_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_21 ec99905_2639_1_28 ec99905_2639_1_172

@[reducible] noncomputable def ec99905_2639_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  ec99905_2639_1_36 ec99905_2639_1_28 ec99905_2639_1_179

@[reducible] noncomputable def ec99905_2639_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  ec99905_2639_1_36 ec99905_2639_1_24 ec99905_2639_1_179

@[reducible] noncomputable def ec99905_2639_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170

@[reducible] noncomputable def ec99905_2639_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  ec99905_2639_1_76 ec99905_2639_1_24 ec99905_2639_1_241

@[reducible] noncomputable def ec99905_2639_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_2639_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_2639_1_10 ec99905_2639_1_232 ec99905_2639_1_178

@[reducible] noncomputable def ec99905_2639_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2639_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_2639_1_23 ec99905_2639_1_252 ec99905_2639_1_166

@[reducible] noncomputable def ec99905_2639_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_2639_1_117 ec99905_2639_1_314

@[reducible] noncomputable def ec99905_2639_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327

@[reducible] noncomputable def ec99905_2639_1_363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335

@[reducible] noncomputable def ec99905_2639_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  ec99905_2639_1_76 ec99905_2639_1_252 ec99905_2639_1_244

@[reducible] noncomputable def ec99905_2639_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245

@[reducible] noncomputable def ec99905_2639_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_2639_1_117 ec99905_2639_1_378

@[reducible] noncomputable def ec99905_3645_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_1

@[reducible] noncomputable def ec99905_3645_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_3645_1_22

@[reducible] noncomputable def ec99905_3645_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_31

@[reducible] noncomputable def ec99905_3645_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_84 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88

@[reducible] noncomputable def ec99905_3645_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80

@[reducible] noncomputable def ec99905_3645_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_73

@[reducible] noncomputable def ec99905_3645_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71

@[reducible] noncomputable def ec99905_3645_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_3645_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec99905_3645_1_15 ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_3645_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548))

@[reducible] noncomputable def ec99905_3645_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428))

@[reducible] noncomputable def ec99905_3645_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640))

@[reducible] noncomputable def ec99905_3645_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980))

@[reducible] noncomputable def ec99905_3645_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984))

@[reducible] noncomputable def ec99905_3645_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600))

@[reducible] noncomputable def ec99905_3645_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504))

@[reducible] noncomputable def ec99905_3645_1_270 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_3645_1_30)))

@[reducible] noncomputable def ec99905_3645_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_274

@[reducible] noncomputable def ec99905_3645_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192

@[reducible] noncomputable def ec99905_3645_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_3645_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175

@[reducible] noncomputable def ec99905_3645_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206

@[reducible] noncomputable def ec99905_3645_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

@[reducible] noncomputable def ec99905_3645_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326

@[reducible] noncomputable def ec99905_3645_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496

@[reducible] noncomputable def ec99905_3645_1_610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

@[reducible] noncomputable def ec99905_5177_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_5177_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_17

@[reducible] noncomputable def ec99905_5177_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_18

@[reducible] noncomputable def ec99905_5177_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5177_1_16

@[reducible] noncomputable def ec99905_5177_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_28

@[reducible] noncomputable def ec99905_5177_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_5177_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671332696153762269323583680))

@[reducible] noncomputable def ec99905_5177_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_5177_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_5177_1_166 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_5177_1_32)))

@[reducible] noncomputable def ec99905_5177_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_166

@[reducible] noncomputable def ec99905_5177_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) (nat_lit 1) ec99905_5177_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20540676))

@[reducible] noncomputable def ec99905_5177_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5177_1_18 ec99905_5177_1_73 ec99905_5177_1_114

@[reducible] noncomputable def ec99905_5177_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_17 ec99905_5177_1_45 ec99905_5177_1_205

@[reducible] noncomputable def ec99905_5177_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5177_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_5177_1_16 ec99905_5177_1_182 ec99905_5177_1_106

@[reducible] noncomputable def ec99905_5177_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319

@[reducible] noncomputable def ec99905_5177_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_28 ec99905_5177_1_73 ec99905_5177_1_304

@[reducible] noncomputable def ec99905_5177_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5177_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5177_1_33 ec99905_5177_1_182 ec99905_5177_1_209

@[reducible] noncomputable def ec99905_5177_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) ec99905_5177_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) ec99905_5177_1_58 ec99905_5177_1_182 ec99905_5177_1_379

@[reducible] noncomputable def ec99905_5981_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_5981_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5981_1_4

@[reducible] noncomputable def ec99905_5981_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_5981_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_5981_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651836))

@[reducible] noncomputable def ec99905_5981_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_5981_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_5981_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_5981_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_5981_1_9 ec99905_5981_1_35 ec99905_5981_1_58

@[reducible] noncomputable def ec99905_5981_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_5981_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_5981_1_4 ec99905_5981_1_108 ec99905_5981_1_67

@[reducible] noncomputable def ec99905_5981_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164

@[reducible] noncomputable def ec99905_6225_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_21

@[reducible] noncomputable def ec99905_6225_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec99905_6225_1_4

@[reducible] noncomputable def ec99905_6225_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_6225_1_7

@[reducible] noncomputable def ec99905_6225_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_6225_1_20

@[reducible] noncomputable def ec99905_6225_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) ec99905_6225_1_14

@[reducible] noncomputable def ec99905_6225_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_6225_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032563224238113956823040))

@[reducible] noncomputable def ec99905_6225_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468))

@[reducible] noncomputable def ec99905_6225_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_6225_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec99905_6225_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_6225_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48356958923821895866628415680))

@[reducible] noncomputable def ec99905_6225_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_6225_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_6225_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_6225_1_21 ec99905_6225_1_76 ec99905_6225_1_133

@[reducible] noncomputable def ec99905_6225_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) (nat_lit 1) ec99905_6225_1_203 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2644))

@[reducible] noncomputable def ec99905_6225_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_6225_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_6225_1_7 ec99905_6225_1_192 ec99905_6225_1_129

@[reducible] noncomputable def ec99905_6225_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) ec99905_6225_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) ec99905_6225_1_14 ec99905_6225_1_26 ec99905_6225_1_246

@[reducible] noncomputable def ec99905_6225_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec99905_6225_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec99905_6225_1_4 ec99905_6225_1_203 ec99905_6225_1_132

@[reducible] noncomputable def ec99905_6225_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_6225_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_6225_1_20 ec99905_6225_1_203 ec99905_6225_1_139

@[reducible] noncomputable def ec99905_6225_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298

@[reducible] noncomputable def ec99905_6225_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301

@[reducible] noncomputable def ec99905_6225_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310

@[reducible] noncomputable def ec99905_6225_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309

@[reducible] noncomputable def ec99905_6225_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_6225_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_6225_1_28 ec99905_6225_1_203 ec99905_6225_1_230

@[reducible] noncomputable def ec99905_7019_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_7019_1_4

@[reducible] noncomputable def ec99905_7019_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_11

@[reducible] noncomputable def ec99905_7019_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835680921004699472739696640))

@[reducible] noncomputable def ec99905_7019_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_7019_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_7019_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_7019_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_7019_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78

@[reducible] noncomputable def ec99905_7019_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_7019_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77

@[reducible] noncomputable def ec99905_7019_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

@[reducible] noncomputable def ec99905_7019_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec99905_8209_1_27

@[reducible] noncomputable def ec99905_8209_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_17

@[reducible] noncomputable def ec99905_8209_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27

@[reducible] noncomputable def ec99905_8209_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8209_1_45

@[reducible] noncomputable def ec99905_8209_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_8209_1_10

@[reducible] noncomputable def ec99905_8209_1_80 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec99905_8209_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69

@[reducible] noncomputable def ec99905_8209_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_138 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140

@[reducible] noncomputable def ec99905_8209_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96469004))

@[reducible] noncomputable def ec99905_8209_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 485000))

@[reducible] noncomputable def ec99905_8209_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_8209_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_8209_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52690948))

@[reducible] noncomputable def ec99905_8209_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_8209_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033398698040))

@[reducible] noncomputable def ec99905_8209_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec99905_8209_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec99905_8209_1_3 ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_8209_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322187665416))

@[reducible] noncomputable def ec99905_8209_1_282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_8209_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_8209_1_38 ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec99905_8209_1_37 ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec99905_8209_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 598000))

@[reducible] noncomputable def ec99905_8209_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322192121860))

@[reducible] noncomputable def ec99905_8209_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23611832414348226074400))

@[reducible] noncomputable def ec99905_8209_1_411 :
    Real :=
  @ec99905_8209_1_2 (@ec99905_8209_1_51 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_8209_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282

@[reducible] noncomputable def ec99905_8209_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_8209_1_27) :=
  ec99905_8209_1_57 ec99905_8209_1_145 ec99905_8209_1_269

@[reducible] noncomputable def ec99905_8209_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  ec99905_8209_1_64 ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_8209_1_114 ec99905_8209_1_530

@[reducible] noncomputable def ec99905_8209_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280

@[reducible] noncomputable def ec99905_8209_1_659 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_8209_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_8209_1_10 ec99905_8209_1_424 ec99905_8209_1_262

@[reducible] noncomputable def ec99905_8209_1_662 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_8209_1_22) :=
  ec99905_8209_1_531 ec99905_8209_1_288

@[reducible] noncomputable def ec99905_8209_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8209_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250

@[reducible] noncomputable def ec99905_8209_1_706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659

@[reducible] noncomputable def ec99905_8209_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_8209_1_122 ec99905_8209_1_662

@[reducible] noncomputable def ec99905_8209_1_722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

@[reducible] noncomputable def ec99905_8209_1_801 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) (nat_lit 1)

@[reducible] noncomputable def ec99905_8566_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_4

@[reducible] noncomputable def ec99905_8566_1_23 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) (nat_lit 1) ec99905_8566_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216008753276))

@[reducible] noncomputable def ec99905_8566_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8566_1_35

@[reducible] noncomputable def ec99905_8566_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23

@[reducible] noncomputable def ec99905_8566_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73

@[reducible] noncomputable def ec99905_8828_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_28

@[reducible] noncomputable def ec99905_8828_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8828_1_27

@[reducible] noncomputable def ec99905_8828_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_20

@[reducible] noncomputable def ec99905_8828_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_8828_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348858913607680))

@[reducible] noncomputable def ec99905_8828_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_8828_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_8828_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123914093895680))

@[reducible] noncomputable def ec99905_8828_1_216 :
    Real :=
  @ec99905_8828_1_2 (@ec99905_8828_1_36 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_8828_1_59)))

@[reducible] noncomputable def ec99905_8828_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147

@[reducible] noncomputable def ec99905_8828_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156

@[reducible] noncomputable def ec99905_8828_1_238 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_216

@[reducible] noncomputable def ec99905_8828_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155

@[reducible] noncomputable def ec99905_8828_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230

@[reducible] noncomputable def ec99905_8828_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_8828_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138

@[reducible] noncomputable def ec99905_8828_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

@[reducible] noncomputable def ec99905_8828_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270

@[reducible] noncomputable def ec99905_9030_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_7

@[reducible] noncomputable def ec99905_9030_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_15

@[reducible] noncomputable def ec99905_9030_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_27

@[reducible] noncomputable def ec99905_9030_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) (nat_lit 1) ec99905_9030_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5529824084718000))

@[reducible] noncomputable def ec99905_9030_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39

@[reducible] noncomputable def ec99905_9030_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_9030_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9030_1_52

@[reducible] noncomputable def ec99905_9030_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54

@[reducible] noncomputable def ec99905_9030_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102

@[reducible] noncomputable def ec99905_9030_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142

@[reducible] noncomputable def ec99905_9176_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_19

@[reducible] noncomputable def ec99905_9176_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9176_1_17

@[reducible] noncomputable def ec99905_9176_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123911387463680))

@[reducible] noncomputable def ec99905_9176_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136117284872))

@[reducible] noncomputable def ec99905_9176_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_9176_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617104))

@[reducible] noncomputable def ec99905_9176_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136121741316))

@[reducible] noncomputable def ec99905_9176_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_9176_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617100))

@[reducible] noncomputable def ec99905_9176_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_9176_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_9176_1_49 (@Nat.instNeZeroSucc ec99905_9176_1_40))))

@[reducible] noncomputable def ec99905_9176_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_9176_1_19 ec99905_9176_1_82 ec99905_9176_1_139

@[reducible] noncomputable def ec99905_9176_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9176_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_9176_1_17 ec99905_9176_1_224 ec99905_9176_1_151

@[reducible] noncomputable def ec99905_9176_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301

@[reducible] noncomputable def ec99905_9176_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_9176_1_31 ec99905_9176_1_224 ec99905_9176_1_240

@[reducible] noncomputable def ec99905_9416_1_0 :
    Real → Real :=
  fun (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a

@[reducible] noncomputable def ec99905_9416_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19

@[reducible] noncomputable def ec99905_9416_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9416_1_25

@[reducible] noncomputable def ec99905_9416_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_15

@[reducible] noncomputable def ec99905_9416_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_9416_1_10

@[reducible] noncomputable def ec99905_9416_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_9416_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_9416_1_19

@[reducible] noncomputable def ec99905_9416_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec99905_9416_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec99905_9416_1_14

@[reducible] noncomputable def ec99905_9416_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14

@[reducible] noncomputable def ec99905_9416_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_9416_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_9416_1_37

@[reducible] noncomputable def ec99905_9416_1_86 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec99905_9416_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec99905_9416_1_53

@[reducible] noncomputable def ec99905_9416_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_53

@[reducible] noncomputable def ec99905_9416_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec99905_9416_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec99905_9416_1_88

@[reducible] noncomputable def ec99905_9416_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81476) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81476))

@[reducible] noncomputable def ec99905_9416_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec99905_9416_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_9416_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1066760))

@[reducible] noncomputable def ec99905_9416_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_9416_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec99905_9416_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_9416_1_229 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19) :=
  fun (a : Real) ↦ ec99905_9416_1_47 a ec99905_9416_1_174

@[reducible] noncomputable def ec99905_9416_1_237 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec99905_9416_1_14) :=
  fun (a : Real) ↦ ec99905_9416_1_51 (ec99905_9416_1_0 a) ec99905_9416_1_155

@[reducible] noncomputable def ec99905_9416_1_245 :
    Real :=
  @ec99905_9416_1_2 (@ec99905_9416_1_31 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_9416_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_245

@[reducible] noncomputable def ec99905_9416_1_294 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a : Real) ↦ ec99905_9416_1_78 (ec99905_9416_1_229 a)

@[reducible] noncomputable def ec99905_9416_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) ec99905_9416_1_15 ec99905_9416_1_94 ec99905_9416_1_169

@[reducible] noncomputable def ec99905_9416_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_9416_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_9416_1_10 ec99905_9416_1_249 ec99905_9416_1_168

@[reducible] noncomputable def ec99905_9416_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_9416_1_19) :=
  ec99905_9416_1_47 ec99905_9416_1_245 ec99905_9416_1_174

@[reducible] noncomputable def ec99905_9416_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_9416_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_9416_1_25 ec99905_9416_1_262 ec99905_9416_1_171

@[reducible] noncomputable def ec99905_9416_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_9416_1_46 ec99905_9416_1_414

@[reducible] noncomputable def ec99905_9416_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_9416_1_78 ec99905_9416_1_418

@[reducible] noncomputable def ec99905_9416_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_9416_1_40 ec99905_9416_1_426

@[reducible] noncomputable def ec99905_9416_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1066760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1066760) ec99905_9416_1_41 ec99905_9416_1_262 ec99905_9416_1_295

@[reducible] noncomputable def ec99905_9724_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) (nat_lit 1) ec99905_9724_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6912280094753200))

@[reducible] noncomputable def ec99905_9818_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) (nat_lit 1)

@[reducible] noncomputable def ec99905_9818_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_3

@[reducible] noncomputable def ec99905_9818_1_22 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500))

@[reducible] noncomputable def ec99905_9818_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9818_1_33

@[reducible] noncomputable def ec99905_9818_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22

@[reducible] noncomputable def ec99905_9818_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_50 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10398_1_19

@[reducible] noncomputable def ec99905_10398_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10398_1_36

@[reducible] noncomputable def ec99905_10398_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19

@[reducible] noncomputable def ec99905_10398_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_8

@[reducible] noncomputable def ec99905_10398_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9

@[reducible] noncomputable def ec99905_10398_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec99905_10398_1_9

@[reducible] noncomputable def ec99905_10398_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10398_1_39

@[reducible] noncomputable def ec99905_10398_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec99905_10398_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10398_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_10398_1_2

@[reducible] noncomputable def ec99905_10398_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69

@[reducible] noncomputable def ec99905_10398_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63

@[reducible] noncomputable def ec99905_10398_1_127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10398_1_63

@[reducible] noncomputable def ec99905_10398_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109

@[reducible] noncomputable def ec99905_10398_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400020))

@[reducible] noncomputable def ec99905_10398_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_10398_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_10398_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92))

@[reducible] noncomputable def ec99905_10398_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec99905_10398_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_10398_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264670000))

@[reducible] noncomputable def ec99905_10398_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec99905_10398_1_16 ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_10398_1_264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6549405704))

@[reducible] noncomputable def ec99905_10398_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657392904297472))

@[reducible] noncomputable def ec99905_10398_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec99905_10398_1_20 ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec99905_10398_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80012))

@[reducible] noncomputable def ec99905_10398_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10398_1_37 ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259498800))

@[reducible] noncomputable def ec99905_10398_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804))

@[reducible] noncomputable def ec99905_10398_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553862148))

@[reducible] noncomputable def ec99905_10398_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640))

@[reducible] noncomputable def ec99905_10398_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_10398_1_71))))

@[reducible] noncomputable def ec99905_10398_1_465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8241876))

@[reducible] noncomputable def ec99905_10398_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293

@[reducible] noncomputable def ec99905_10398_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10398_1_19) :=
  ec99905_10398_1_50 ec99905_10398_1_172 ec99905_10398_1_278

@[reducible] noncomputable def ec99905_10398_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) ec99905_10398_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264

@[reducible] noncomputable def ec99905_10398_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10398_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248

@[reducible] noncomputable def ec99905_10398_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10398_1_37 ec99905_10398_1_396 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10398_1_474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201476))

@[reducible] noncomputable def ec99905_10398_1_575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

@[reducible] noncomputable def ec99905_10398_1_616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec99905_10398_1_9) :=
  ec99905_10398_1_70 ec99905_10398_1_396 ec99905_10398_1_266

@[reducible] noncomputable def ec99905_10398_1_618 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) ec99905_10398_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) ec99905_10398_1_26 ec99905_10398_1_86 ec99905_10398_1_465

@[reducible] noncomputable def ec99905_10398_1_626 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) ec99905_10398_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) ec99905_10398_1_42 ec99905_10398_1_86 ec99905_10398_1_474

@[reducible] noncomputable def ec99905_10398_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) ec99905_10398_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262

@[reducible] noncomputable def ec99905_10398_1_638 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) ec99905_10398_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286

@[reducible] noncomputable def ec99905_10398_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10398_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245

@[reducible] noncomputable def ec99905_10398_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_10398_1_95 ec99905_10398_1_616

@[reducible] noncomputable def ec99905_10398_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

@[reducible] noncomputable def ec99905_10398_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) ec99905_10398_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467

@[reducible] noncomputable def ec99905_10578_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10578_1_6

@[reducible] noncomputable def ec99905_10578_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_11

@[reducible] noncomputable def ec99905_10578_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10578_1_16

@[reducible] noncomputable def ec99905_10578_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13

@[reducible] noncomputable def ec99905_10578_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10578_1_13

@[reducible] noncomputable def ec99905_10578_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_40

@[reducible] noncomputable def ec99905_10578_1_65 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_10578_1_40

@[reducible] noncomputable def ec99905_10578_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59

@[reducible] noncomputable def ec99905_10578_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_10578_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_10578_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec99905_10578_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181337028267787005633177600))

@[reducible] noncomputable def ec99905_10578_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10578_1_9 ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10578_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_10578_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec99905_10578_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_10578_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_10578_1_9 ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_10578_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_10578_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_10578_1_34))))

@[reducible] noncomputable def ec99905_10578_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec99905_10578_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec99905_10578_1_6 ec99905_10578_1_50 ec99905_10578_1_154

@[reducible] noncomputable def ec99905_10578_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_10578_1_11 ec99905_10578_1_82 ec99905_10578_1_124

@[reducible] noncomputable def ec99905_10578_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_10578_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_10578_1_1 ec99905_10578_1_50 ec99905_10578_1_169

@[reducible] noncomputable def ec99905_10578_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_10578_1_13) :=
  ec99905_10578_1_43 ec99905_10578_1_71 ec99905_10578_1_142

@[reducible] noncomputable def ec99905_10578_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231

@[reducible] noncomputable def ec99905_10578_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_10578_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_10578_1_16 ec99905_10578_1_207 ec99905_10578_1_144

@[reducible] noncomputable def ec99905_10578_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) ec99905_10578_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) ec99905_10578_1_0 ec99905_10578_1_207 ec99905_10578_1_139

@[reducible] noncomputable def ec99905_10578_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284

@[reducible] noncomputable def ec99905_10578_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_10578_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_10578_1_32 ec99905_10578_1_207 ec99905_10578_1_232

@[reducible] noncomputable def ec99905_11045_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) ec99905_11045_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Good
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Demo

@[reducible] noncomputable def ec12990_1245_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) (nat_lit 1)

@[reducible] noncomputable def ec12990_1245_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_3

@[reducible] noncomputable def ec12990_1245_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_11

@[reducible] noncomputable def ec12990_1245_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1245_1_14

@[reducible] noncomputable def ec12990_1245_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_15

@[reducible] noncomputable def ec12990_1245_1_24 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) (nat_lit 1) ec12990_1245_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 243009847428))

@[reducible] noncomputable def ec12990_1245_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_22

@[reducible] noncomputable def ec12990_1245_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_25

@[reducible] noncomputable def ec12990_1245_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_27

@[reducible] noncomputable def ec12990_1245_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_28

@[reducible] noncomputable def ec12990_1245_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_30

@[reducible] noncomputable def ec12990_1245_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_31

@[reducible] noncomputable def ec12990_1245_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1245_1_34

@[reducible] noncomputable def ec12990_1245_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_35

@[reducible] noncomputable def ec12990_1245_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_37

@[reducible] noncomputable def ec12990_1245_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_44

@[reducible] noncomputable def ec12990_1245_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1245_1_47

@[reducible] noncomputable def ec12990_1245_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47

@[reducible] noncomputable def ec12990_1245_1_51 :
    Nat :=
  ec12990_1245_1_50 (nat_lit 1)

@[reducible] noncomputable def ec12990_1245_1_52 :
    Nat :=
  ec12990_1245_1_49 (nat_lit 1)

@[reducible] noncomputable def ec12990_1245_1_53 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_3

@[reducible] noncomputable def ec12990_1245_1_54 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_3

@[reducible] noncomputable def ec12990_1245_1_55 :
    Nat :=
  Nat.mul (nat_lit 100) ec12990_1245_1_52

@[reducible] noncomputable def ec12990_1245_1_56 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec12990_1245_1_51

@[reducible] noncomputable def ec12990_1245_1_57 :
    Nat :=
  Nat.add (nat_lit 0) ec12990_1245_1_51

@[reducible] noncomputable def ec12990_1245_1_58 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_11

@[reducible] noncomputable def ec12990_1245_1_60 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_11

@[reducible] noncomputable def ec12990_1245_1_61 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58972962815)) ec12990_1245_1_57

@[reducible] noncomputable def ec12990_1245_1_62 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_15

@[reducible] noncomputable def ec12990_1245_1_64 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_15

@[reducible] noncomputable def ec12990_1245_1_65 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_22

@[reducible] noncomputable def ec12990_1245_1_66 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_22

@[reducible] noncomputable def ec12990_1245_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24

@[reducible] noncomputable def ec12990_1245_1_68 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_25

@[reducible] noncomputable def ec12990_1245_1_69 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_25

@[reducible] noncomputable def ec12990_1245_1_70 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_27

@[reducible] noncomputable def ec12990_1245_1_71 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_27

@[reducible] noncomputable def ec12990_1245_1_72 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_28

@[reducible] noncomputable def ec12990_1245_1_73 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_28

@[reducible] noncomputable def ec12990_1245_1_75 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_30

@[reducible] noncomputable def ec12990_1245_1_76 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_30

@[reducible] noncomputable def ec12990_1245_1_77 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_31

@[reducible] noncomputable def ec12990_1245_1_78 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_31

@[reducible] noncomputable def ec12990_1245_1_79 :
    Nat :=
  Nat.mul (nat_lit 65536) ec12990_1245_1_76

@[reducible] noncomputable def ec12990_1245_1_81 :
    Nat :=
  Nat.mul (nat_lit 1000) ec12990_1245_1_77

@[reducible] noncomputable def ec12990_1245_1_83 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_35

@[reducible] noncomputable def ec12990_1245_1_84 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_35

@[reducible] noncomputable def ec12990_1245_1_86 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_37

@[reducible] noncomputable def ec12990_1245_1_87 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_37

@[reducible] noncomputable def ec12990_1245_1_88 :
    Nat :=
  ec12990_1245_1_50 ec12990_1245_1_44

@[reducible] noncomputable def ec12990_1245_1_89 :
    Nat :=
  ec12990_1245_1_49 ec12990_1245_1_44

@[reducible] noncomputable def ec12990_1245_1_90 :
    Nat :=
  Nat.mul (nat_lit 10) ec12990_1245_1_89

@[reducible] noncomputable def ec12990_1245_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) ec12990_1245_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67

@[reducible] noncomputable def ec12990_1245_1_93 :
    Nat :=
  Nat.add ec12990_1245_1_55 ec12990_1245_1_58

@[reducible] noncomputable def ec12990_1245_1_94 :
    Nat :=
  Nat.add ec12990_1245_1_60 ec12990_1245_1_54

@[reducible] noncomputable def ec12990_1245_1_95 :
    Nat :=
  ec12990_1245_1_0 ec12990_1245_1_93

@[reducible] noncomputable def ec12990_1245_1_96 :
    Nat :=
  ec12990_1245_1_0 ec12990_1245_1_94

@[reducible] noncomputable def ec12990_1245_1_97 :
    Nat :=
  Nat.add ec12990_1245_1_65 ec12990_1245_1_56

@[reducible] noncomputable def ec12990_1245_1_98 :
    Nat :=
  Nat.add ec12990_1245_1_66 ec12990_1245_1_64

@[reducible] noncomputable def ec12990_1245_1_99 :
    Nat :=
  ec12990_1245_1_2 ec12990_1245_1_98

@[reducible] noncomputable def ec12990_1245_1_100 :
    Nat :=
  Nat.add ec12990_1245_1_53 ec12990_1245_1_78

@[reducible] noncomputable def ec12990_1245_1_101 :
    Nat :=
  ec12990_1245_1_0 ec12990_1245_1_100

@[reducible] noncomputable def ec12990_1245_1_102 :
    Nat :=
  Nat.add ec12990_1245_1_70 ec12990_1245_1_72

@[reducible] noncomputable def ec12990_1245_1_103 :
    Nat :=
  Nat.add ec12990_1245_1_62 ec12990_1245_1_88

@[reducible] noncomputable def ec12990_1245_1_104 :
    Nat :=
  Nat.add ec12990_1245_1_68 ec12990_1245_1_87

@[reducible] noncomputable def ec12990_1245_1_105 :
    Nat :=
  ec12990_1245_1_2 ec12990_1245_1_103

@[reducible] noncomputable def ec12990_1245_1_106 :
    Nat :=
  Nat.add ec12990_1245_1_81 ec12990_1245_1_75

@[reducible] noncomputable def ec12990_1245_1_107 :
    Nat :=
  Nat.add ec12990_1245_1_88 ec12990_1245_1_73

@[reducible] noncomputable def ec12990_1245_1_108 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 589823)) ec12990_1245_1_106

@[reducible] noncomputable def ec12990_1245_1_110 :
    Nat :=
  Nat.add ec12990_1245_1_83 ec12990_1245_1_86

@[reducible] noncomputable def ec12990_1245_1_111 :
    Nat :=
  Nat.add ec12990_1245_1_61 ec12990_1245_1_96

@[reducible] noncomputable def ec12990_1245_1_112 :
    Nat :=
  Nat.add ec12990_1245_1_90 ec12990_1245_1_84

@[reducible] noncomputable def ec12990_1245_1_113 :
    Nat :=
  Nat.add ec12990_1245_1_79 ec12990_1245_1_97

@[reducible] noncomputable def ec12990_1245_1_114 :
    Nat :=
  ec12990_1245_1_2 ec12990_1245_1_113

@[reducible] noncomputable def ec12990_1245_1_116 :
    Nat :=
  Nat.add ec12990_1245_1_102 ec12990_1245_1_69

@[reducible] noncomputable def ec12990_1245_1_118 :
    Nat :=
  Nat.add ec12990_1245_1_110 ec12990_1245_1_71

@[reducible] noncomputable def ec12990_1245_1_119 :
    Nat :=
  Nat.add ec12990_1245_1_95 ec12990_1245_1_108

@[reducible] noncomputable def ec12990_1245_1_120 :
    Nat :=
  Nat.add ec12990_1245_1_112 ec12990_1245_1_101

@[reducible] noncomputable def ec12990_1245_1_121 :
    Nat :=
  Nat.add ec12990_1245_1_104 ec12990_1245_1_111

@[reducible] noncomputable def ec12990_1245_1_123 :
    Nat :=
  Nat.add ec12990_1245_1_105 ec12990_1245_1_114

@[reducible] noncomputable def ec12990_1245_1_125 :
    Nat :=
  Nat.add ec12990_1245_1_99 ec12990_1245_1_119

@[reducible] noncomputable def ec12990_1245_1_127 :
    Nat :=
  Nat.add ec12990_1245_1_118 ec12990_1245_1_116

@[reducible] noncomputable def ec12990_1245_1_129 :
    Nat :=
  Nat.add ec12990_1245_1_107 ec12990_1245_1_120

@[reducible] noncomputable def ec12990_1245_1_134 :
    Nat :=
  Nat.add ec12990_1245_1_121 ec12990_1245_1_125

@[reducible] noncomputable def ec12990_1245_1_136 :
    Nat :=
  Nat.add ec12990_1245_1_123 ec12990_1245_1_127

@[reducible] noncomputable def ec12990_1245_1_149 :
    Nat :=
  Nat.add ec12990_1245_1_129 ec12990_1245_1_136

@[reducible] noncomputable def ec12990_1337_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec12990_1337_1_3

@[reducible] noncomputable def ec12990_1337_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_7

@[reducible] noncomputable def ec12990_1337_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1337_1_13

@[reducible] noncomputable def ec12990_1337_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_23

@[reducible] noncomputable def ec12990_1337_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_23

@[reducible] noncomputable def ec12990_1337_1_33 :
    Nat :=
  ec12990_1337_1_31 (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_25

@[reducible] noncomputable def ec12990_1337_1_38 :
    Nat :=
  ec12990_1337_1_29 (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_40 :
    Real :=
  ec12990_1337_1_1 ec12990_1337_1_19

@[reducible] noncomputable def ec12990_1337_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1337_1_32

@[reducible] noncomputable def ec12990_1337_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1337_1_32

@[reducible] noncomputable def ec12990_1337_1_45 :
    Real :=
  ec12990_1337_1_1 ec12990_1337_1_26

@[reducible] noncomputable def ec12990_1337_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_36

@[reducible] noncomputable def ec12990_1337_1_49 :
    Nat :=
  ec12990_1337_1_31 ec12990_1337_1_3

@[reducible] noncomputable def ec12990_1337_1_50 :
    Nat :=
  Nat.mul (nat_lit 200) ec12990_1337_1_38

@[reducible] noncomputable def ec12990_1337_1_51 :
    Nat :=
  Nat.add (nat_lit 0) ec12990_1337_1_33

@[reducible] noncomputable def ec12990_1337_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_47

@[reducible] noncomputable def ec12990_1337_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) (nat_lit 1) ec12990_1337_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2764912037716400))

@[reducible] noncomputable def ec12990_1337_1_56 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec12990_1337_1_51

@[reducible] noncomputable def ec12990_1337_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_53

@[reducible] noncomputable def ec12990_1337_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_59

@[reducible] noncomputable def ec12990_1337_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_60

@[reducible] noncomputable def ec12990_1337_1_66 :
    Nat :=
  Nat.add ec12990_1337_1_50 ec12990_1337_1_49

@[reducible] noncomputable def ec12990_1337_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_1337_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_64

@[reducible] noncomputable def ec12990_1337_1_71 :
    Real :=
  Real.exp ec12990_1337_1_67

@[reducible] noncomputable def ec12990_1337_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_68

@[reducible] noncomputable def ec12990_1337_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec12990_1337_1_26))))

@[reducible] noncomputable def ec12990_1337_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1337_1_71

@[reducible] noncomputable def ec12990_1337_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_72

@[reducible] noncomputable def ec12990_1337_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54

@[reducible] noncomputable def ec12990_1337_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_78

@[reducible] noncomputable def ec12990_1337_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_87

@[reducible] noncomputable def ec12990_1337_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_91

@[reducible] noncomputable def ec12990_1337_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_93

@[reducible] noncomputable def ec12990_1337_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_97

@[reducible] noncomputable def ec12990_1337_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_101

@[reducible] noncomputable def ec12990_1337_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_104

@[reducible] noncomputable def ec12990_1337_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_107

@[reducible] noncomputable def ec12990_1337_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_109

@[reducible] noncomputable def ec12990_1337_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_110

@[reducible] noncomputable def ec12990_1337_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_112

@[reducible] noncomputable def ec12990_1337_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_115

@[reducible] noncomputable def ec12990_1337_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117

@[reducible] noncomputable def ec12990_1337_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117

@[reducible] noncomputable def ec12990_1337_1_124 :
    Nat :=
  ec12990_1337_1_122 (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_125 :
    Nat :=
  ec12990_1337_1_119 (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_126 :
    Nat :=
  Nat.mul (nat_lit 70) ec12990_1337_1_125

@[reducible] noncomputable def ec12990_1337_1_127 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_7

@[reducible] noncomputable def ec12990_1337_1_128 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec12990_1337_1_125

@[reducible] noncomputable def ec12990_1337_1_129 :
    Nat :=
  Nat.add (nat_lit 0) ec12990_1337_1_125

@[reducible] noncomputable def ec12990_1337_1_130 :
    Nat :=
  Nat.mul (nat_lit 100) ec12990_1337_1_124

@[reducible] noncomputable def ec12990_1337_1_131 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_7

@[reducible] noncomputable def ec12990_1337_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) ec12990_1337_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81

@[reducible] noncomputable def ec12990_1337_1_133 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_25

@[reducible] noncomputable def ec12990_1337_1_134 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_25

@[reducible] noncomputable def ec12990_1337_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec12990_1337_1_131

@[reducible] noncomputable def ec12990_1337_1_136 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 670981264469069)) ec12990_1337_1_129

@[reducible] noncomputable def ec12990_1337_1_137 :
    Nat :=
  Nat.mul (nat_lit 100) ec12990_1337_1_133

@[reducible] noncomputable def ec12990_1337_1_138 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_36

@[reducible] noncomputable def ec12990_1337_1_139 :
    Nat :=
  Nat.mul (nat_lit 595) ec12990_1337_1_134

@[reducible] noncomputable def ec12990_1337_1_140 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_36

@[reducible] noncomputable def ec12990_1337_1_141 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_135

@[reducible] noncomputable def ec12990_1337_1_142 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_47

@[reducible] noncomputable def ec12990_1337_1_143 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_47

@[reducible] noncomputable def ec12990_1337_1_144 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_53

@[reducible] noncomputable def ec12990_1337_1_145 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_53

@[reducible] noncomputable def ec12990_1337_1_147 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_59

@[reducible] noncomputable def ec12990_1337_1_148 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_59

@[reducible] noncomputable def ec12990_1337_1_149 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_60

@[reducible] noncomputable def ec12990_1337_1_150 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_60

@[reducible] noncomputable def ec12990_1337_1_151 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_64

@[reducible] noncomputable def ec12990_1337_1_152 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_64

@[reducible] noncomputable def ec12990_1337_1_153 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_68

@[reducible] noncomputable def ec12990_1337_1_154 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_68

@[reducible] noncomputable def ec12990_1337_1_156 :
    Nat :=
  Nat.mul (nat_lit 3) ec12990_1337_1_154

@[reducible] noncomputable def ec12990_1337_1_157 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_72

@[reducible] noncomputable def ec12990_1337_1_158 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_72

@[reducible] noncomputable def ec12990_1337_1_159 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_78

@[reducible] noncomputable def ec12990_1337_1_160 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_78

@[reducible] noncomputable def ec12990_1337_1_161 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_87

@[reducible] noncomputable def ec12990_1337_1_162 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_87

@[reducible] noncomputable def ec12990_1337_1_163 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_91

@[reducible] noncomputable def ec12990_1337_1_164 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_91

@[reducible] noncomputable def ec12990_1337_1_165 :
    Nat :=
  Nat.mul (nat_lit 2) ec12990_1337_1_163

@[reducible] noncomputable def ec12990_1337_1_166 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_93

@[reducible] noncomputable def ec12990_1337_1_167 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_93

@[reducible] noncomputable def ec12990_1337_1_168 :
    Nat :=
  Nat.mul (nat_lit 256) ec12990_1337_1_164

@[reducible] noncomputable def ec12990_1337_1_169 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_97

@[reducible] noncomputable def ec12990_1337_1_170 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_97

@[reducible] noncomputable def ec12990_1337_1_171 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_101

@[reducible] noncomputable def ec12990_1337_1_172 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_101

@[reducible] noncomputable def ec12990_1337_1_173 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_104

@[reducible] noncomputable def ec12990_1337_1_174 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_104

@[reducible] noncomputable def ec12990_1337_1_175 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_107

@[reducible] noncomputable def ec12990_1337_1_176 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_107

@[reducible] noncomputable def ec12990_1337_1_177 :
    Nat → Nat :=
  Nat.add ec12990_1337_1_175

@[reducible] noncomputable def ec12990_1337_1_178 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_109

@[reducible] noncomputable def ec12990_1337_1_179 :
    Nat :=
  Nat.mul (nat_lit 10) ec12990_1337_1_176

@[reducible] noncomputable def ec12990_1337_1_180 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_109

@[reducible] noncomputable def ec12990_1337_1_181 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_110

@[reducible] noncomputable def ec12990_1337_1_182 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_110

@[reducible] noncomputable def ec12990_1337_1_183 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_112

@[reducible] noncomputable def ec12990_1337_1_184 :
    Nat :=
  Nat.mul (nat_lit 65536) ec12990_1337_1_181

@[reducible] noncomputable def ec12990_1337_1_185 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_112

@[reducible] noncomputable def ec12990_1337_1_186 :
    Nat :=
  Nat.mul (nat_lit 1000) ec12990_1337_1_183

@[reducible] noncomputable def ec12990_1337_1_187 :
    Nat :=
  ec12990_1337_1_119 ec12990_1337_1_115

@[reducible] noncomputable def ec12990_1337_1_188 :
    Nat :=
  ec12990_1337_1_122 ec12990_1337_1_115

@[reducible] noncomputable def ec12990_1337_1_190 :
    Nat :=
  Nat.add ec12990_1337_1_137 ec12990_1337_1_126

@[reducible] noncomputable def ec12990_1337_1_191 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 978)) ec12990_1337_1_190

@[reducible] noncomputable def ec12990_1337_1_192 :
    Nat :=
  Nat.add ec12990_1337_1_136 ec12990_1337_1_141

@[reducible] noncomputable def ec12990_1337_1_193 :
    Nat :=
  Nat.add ec12990_1337_1_130 ec12990_1337_1_152

@[reducible] noncomputable def ec12990_1337_1_194 :
    Nat :=
  ec12990_1337_1_4 ec12990_1337_1_193

@[reducible] noncomputable def ec12990_1337_1_195 :
    Nat :=
  Nat.add ec12990_1337_1_153 ec12990_1337_1_134

@[reducible] noncomputable def ec12990_1337_1_197 :
    Nat :=
  Nat.add ec12990_1337_1_144 ec12990_1337_1_149

@[reducible] noncomputable def ec12990_1337_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec12990_1337_1_195

@[reducible] noncomputable def ec12990_1337_1_199 :
    Nat :=
  Nat.add ec12990_1337_1_162 ec12990_1337_1_128

@[reducible] noncomputable def ec12990_1337_1_200 :
    Nat :=
  Nat.add ec12990_1337_1_151 ec12990_1337_1_148

@[reducible] noncomputable def ec12990_1337_1_201 :
    Nat :=
  ec12990_1337_1_4 ec12990_1337_1_200

@[reducible] noncomputable def ec12990_1337_1_202 :
    Nat :=
  Nat.add ec12990_1337_1_127 ec12990_1337_1_172

@[reducible] noncomputable def ec12990_1337_1_203 :
    Nat :=
  Nat.add ec12990_1337_1_168 ec12990_1337_1_139

@[reducible] noncomputable def ec12990_1337_1_206 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec12990_1337_1_203

@[reducible] noncomputable def ec12990_1337_1_207 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_202

@[reducible] noncomputable def ec12990_1337_1_208 :
    Nat :=
  Nat.add ec12990_1337_1_156 ec12990_1337_1_159

@[reducible] noncomputable def ec12990_1337_1_209 :
    Nat :=
  ec12990_1337_1_177 ec12990_1337_1_142

@[reducible] noncomputable def ec12990_1337_1_210 :
    Nat :=
  Nat.add ec12990_1337_1_161 ec12990_1337_1_157

@[reducible] noncomputable def ec12990_1337_1_211 :
    Nat :=
  ec12990_1337_1_2 ec12990_1337_1_210

@[reducible] noncomputable def ec12990_1337_1_212 :
    Nat :=
  Nat.add ec12990_1337_1_188 ec12990_1337_1_138

@[reducible] noncomputable def ec12990_1337_1_213 :
    Nat :=
  Nat.add ec12990_1337_1_160 ec12990_1337_1_165

@[reducible] noncomputable def ec12990_1337_1_214 :
    Nat :=
  Nat.add ec12990_1337_1_145 ec12990_1337_1_185

@[reducible] noncomputable def ec12990_1337_1_215 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_212

@[reducible] noncomputable def ec12990_1337_1_216 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_213

@[reducible] noncomputable def ec12990_1337_1_217 :
    Nat :=
  Nat.add ec12990_1337_1_147 ec12990_1337_1_185

@[reducible] noncomputable def ec12990_1337_1_218 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_214

@[reducible] noncomputable def ec12990_1337_1_219 :
    Nat :=
  Nat.add ec12990_1337_1_158 ec12990_1337_1_175

@[reducible] noncomputable def ec12990_1337_1_220 :
    Nat :=
  ec12990_1337_1_4 ec12990_1337_1_217

@[reducible] noncomputable def ec12990_1337_1_221 :
    Nat :=
  ec12990_1337_1_2 ec12990_1337_1_219

@[reducible] noncomputable def ec12990_1337_1_223 :
    Nat :=
  Nat.add ec12990_1337_1_166 ec12990_1337_1_174

@[reducible] noncomputable def ec12990_1337_1_224 :
    Nat :=
  Nat.add ec12990_1337_1_170 ec12990_1337_1_171

@[reducible] noncomputable def ec12990_1337_1_225 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_223

@[reducible] noncomputable def ec12990_1337_1_226 :
    Nat :=
  Nat.add ec12990_1337_1_179 ec12990_1337_1_169

@[reducible] noncomputable def ec12990_1337_1_227 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_226

@[reducible] noncomputable def ec12990_1337_1_228 :
    Nat :=
  ec12990_1337_1_177 ec12990_1337_1_180

@[reducible] noncomputable def ec12990_1337_1_229 :
    Nat :=
  Nat.add ec12990_1337_1_178 ec12990_1337_1_187

@[reducible] noncomputable def ec12990_1337_1_230 :
    Nat :=
  Nat.add ec12990_1337_1_143 ec12990_1337_1_197

@[reducible] noncomputable def ec12990_1337_1_231 :
    Nat :=
  Nat.add ec12990_1337_1_186 ec12990_1337_1_182

@[reducible] noncomputable def ec12990_1337_1_232 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_229

@[reducible] noncomputable def ec12990_1337_1_233 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_230

@[reducible] noncomputable def ec12990_1337_1_234 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6710886399)) ec12990_1337_1_231

@[reducible] noncomputable def ec12990_1337_1_236 :
    Nat :=
  Nat.add ec12990_1337_1_140 ec12990_1337_1_209

@[reducible] noncomputable def ec12990_1337_1_237 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_236

@[reducible] noncomputable def ec12990_1337_1_238 :
    Nat :=
  Nat.add ec12990_1337_1_150 ec12990_1337_1_208

@[reducible] noncomputable def ec12990_1337_1_239 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_238

@[reducible] noncomputable def ec12990_1337_1_241 :
    Nat :=
  Nat.add ec12990_1337_1_184 ec12990_1337_1_199

@[reducible] noncomputable def ec12990_1337_1_242 :
    Nat :=
  ec12990_1337_1_2 ec12990_1337_1_241

@[reducible] noncomputable def ec12990_1337_1_243 :
    Nat :=
  Nat.add ec12990_1337_1_224 ec12990_1337_1_167

@[reducible] noncomputable def ec12990_1337_1_244 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_243

@[reducible] noncomputable def ec12990_1337_1_246 :
    Nat :=
  Nat.add ec12990_1337_1_173 ec12990_1337_1_228

@[reducible] noncomputable def ec12990_1337_1_247 :
    Nat :=
  ec12990_1337_1_5 ec12990_1337_1_246

@[reducible] noncomputable def ec12990_1337_1_248 :
    Nat :=
  Nat.add ec12990_1337_1_218 ec12990_1337_1_192

@[reducible] noncomputable def ec12990_1337_1_249 :
    Nat :=
  Nat.add ec12990_1337_1_201 ec12990_1337_1_211

@[reducible] noncomputable def ec12990_1337_1_251 :
    Nat :=
  Nat.add ec12990_1337_1_216 ec12990_1337_1_206

@[reducible] noncomputable def ec12990_1337_1_252 :
    Nat :=
  Nat.add ec12990_1337_1_221 ec12990_1337_1_207

@[reducible] noncomputable def ec12990_1337_1_255 :
    Nat :=
  Nat.add ec12990_1337_1_234 ec12990_1337_1_227

@[reducible] noncomputable def ec12990_1337_1_256 :
    Nat :=
  Nat.add ec12990_1337_1_215 ec12990_1337_1_239

@[reducible] noncomputable def ec12990_1337_1_257 :
    Nat :=
  Nat.add ec12990_1337_1_237 ec12990_1337_1_233

@[reducible] noncomputable def ec12990_1337_1_258 :
    Nat :=
  Nat.add ec12990_1337_1_191 ec12990_1337_1_249

@[reducible] noncomputable def ec12990_1337_1_260 :
    Nat :=
  Nat.add ec12990_1337_1_198 ec12990_1337_1_251

@[reducible] noncomputable def ec12990_1337_1_261 :
    Nat :=
  Nat.add ec12990_1337_1_247 ec12990_1337_1_225

@[reducible] noncomputable def ec12990_1337_1_263 :
    Nat :=
  Nat.add ec12990_1337_1_220 ec12990_1337_1_252

@[reducible] noncomputable def ec12990_1337_1_264 :
    Nat :=
  Nat.add ec12990_1337_1_194 ec12990_1337_1_255

@[reducible] noncomputable def ec12990_1337_1_266 :
    Nat :=
  Nat.add ec12990_1337_1_232 ec12990_1337_1_256

@[reducible] noncomputable def ec12990_1337_1_269 :
    Nat :=
  Nat.add ec12990_1337_1_242 ec12990_1337_1_257

@[reducible] noncomputable def ec12990_1337_1_270 :
    Nat :=
  Nat.add ec12990_1337_1_248 ec12990_1337_1_258

@[reducible] noncomputable def ec12990_1337_1_271 :
    Nat :=
  Nat.add ec12990_1337_1_244 ec12990_1337_1_261

@[reducible] noncomputable def ec12990_1337_1_275 :
    Nat :=
  Nat.add ec12990_1337_1_260 ec12990_1337_1_263

@[reducible] noncomputable def ec12990_1337_1_279 :
    Nat :=
  Nat.add ec12990_1337_1_264 ec12990_1337_1_266

@[reducible] noncomputable def ec12990_1337_1_297 :
    Nat :=
  Nat.add ec12990_1337_1_269 ec12990_1337_1_271

@[reducible] noncomputable def ec12990_1337_1_298 :
    Nat :=
  Nat.add ec12990_1337_1_270 ec12990_1337_1_279

@[reducible] noncomputable def ec12990_1337_1_299 :
    Nat :=
  Nat.add ec12990_1337_1_275 ec12990_1337_1_297

@[reducible] noncomputable def ec12990_1786_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_27 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_3

@[reducible] noncomputable def ec12990_1786_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_24

@[reducible] noncomputable def ec12990_1786_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13

@[reducible] noncomputable def ec12990_1786_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec12990_1786_1_13

@[reducible] noncomputable def ec12990_1786_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_11

@[reducible] noncomputable def ec12990_1786_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_4

@[reducible] noncomputable def ec12990_1786_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_62

@[reducible] noncomputable def ec12990_1786_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_46

@[reducible] noncomputable def ec12990_1786_1_83 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec12990_1786_1_53

@[reducible] noncomputable def ec12990_1786_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec12990_1786_1_53

@[reducible] noncomputable def ec12990_1786_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_44

@[reducible] noncomputable def ec12990_1786_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_61

@[reducible] noncomputable def ec12990_1786_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89

@[reducible] noncomputable def ec12990_1786_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_79

@[reducible] noncomputable def ec12990_1786_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89

@[reducible] noncomputable def ec12990_1786_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_82

@[reducible] noncomputable def ec12990_1786_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_93

@[reducible] noncomputable def ec12990_1786_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_98

@[reducible] noncomputable def ec12990_1786_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_148

@[reducible] noncomputable def ec12990_1786_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_138

@[reducible] noncomputable def ec12990_1786_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348856993627680))

@[reducible] noncomputable def ec12990_1786_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec12990_1786_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec12990_1786_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_132

@[reducible] noncomputable def ec12990_1786_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec12990_1786_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec12990_1786_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_142

@[reducible] noncomputable def ec12990_1786_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348857124679680))

@[reducible] noncomputable def ec12990_1786_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec12990_1786_1_181 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894855680))

@[reducible] noncomputable def ec12990_1786_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894930080))

@[reducible] noncomputable def ec12990_1786_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec12990_1786_1_27 ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec12990_1786_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_178

@[reducible] noncomputable def ec12990_1786_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_165

@[reducible] noncomputable def ec12990_1786_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_163

@[reducible] noncomputable def ec12990_1786_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_174

@[reducible] noncomputable def ec12990_1786_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_197

@[reducible] noncomputable def ec12990_1786_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_195

@[reducible] noncomputable def ec12990_1786_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_201

@[reducible] noncomputable def ec12990_1786_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_199

@[reducible] noncomputable def ec12990_1786_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_217

@[reducible] noncomputable def ec12990_1786_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_222

@[reducible] noncomputable def ec12990_1786_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_212

@[reducible] noncomputable def ec12990_1786_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_224

@[reducible] noncomputable def ec12990_1786_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_232

@[reducible] noncomputable def ec12990_1786_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_236

@[reducible] noncomputable def ec12990_1786_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_233

@[reducible] noncomputable def ec12990_1786_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_234

@[reducible] noncomputable def ec12990_1786_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_248

@[reducible] noncomputable def ec12990_1786_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_245

@[reducible] noncomputable def ec12990_1786_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_253

@[reducible] noncomputable def ec12990_1786_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_246

@[reducible] noncomputable def ec12990_1786_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_256

@[reducible] noncomputable def ec12990_1786_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_271

@[reducible] noncomputable def ec12990_1786_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_272

@[reducible] noncomputable def ec12990_1786_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_266

@[reducible] noncomputable def ec12990_1786_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_268

@[reducible] noncomputable def ec12990_1786_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_11 ec12990_1786_1_113 ec12990_1786_1_167

@[reducible] noncomputable def ec12990_1786_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_285

@[reducible] noncomputable def ec12990_1786_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_290

@[reducible] noncomputable def ec12990_1786_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_282

@[reducible] noncomputable def ec12990_1786_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_284

@[reducible] noncomputable def ec12990_1786_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_302

@[reducible] noncomputable def ec12990_1786_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_301

@[reducible] noncomputable def ec12990_1786_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) ec12990_1786_1_299

@[reducible] noncomputable def ec12990_1786_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_298

@[reducible] noncomputable def ec12990_1786_1_317 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314

@[reducible] noncomputable def ec12990_1786_1_318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314

@[reducible] noncomputable def ec12990_1786_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_310

@[reducible] noncomputable def ec12990_1786_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_316

@[reducible] noncomputable def ec12990_1786_1_322 :
    Nat :=
  ec12990_1786_1_318 (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_309

@[reducible] noncomputable def ec12990_1786_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_321

@[reducible] noncomputable def ec12990_1786_1_335 :
    Nat :=
  Nat.mul (nat_lit 70) ec12990_1786_1_322

@[reducible] noncomputable def ec12990_1786_1_337 :
    Nat :=
  Nat.add (nat_lit 0) ec12990_1786_1_322

@[reducible] noncomputable def ec12990_1786_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_327

@[reducible] noncomputable def ec12990_1786_1_339 :
    Nat :=
  ec12990_1786_1_318 ec12990_1786_1_3

@[reducible] noncomputable def ec12990_1786_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_320

@[reducible] noncomputable def ec12990_1786_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_345

@[reducible] noncomputable def ec12990_1786_1_353 :
    Nat :=
  ec12990_1786_1_317 ec12990_1786_1_44

@[reducible] noncomputable def ec12990_1786_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_334

@[reducible] noncomputable def ec12990_1786_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_338

@[reducible] noncomputable def ec12990_1786_1_361 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12089258177699547673213534207)) ec12990_1786_1_337

@[reducible] noncomputable def ec12990_1786_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_355

@[reducible] noncomputable def ec12990_1786_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_351

@[reducible] noncomputable def ec12990_1786_1_367 :
    Nat :=
  Nat.mul (nat_lit 1000) ec12990_1786_1_353

@[reducible] noncomputable def ec12990_1786_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec12990_1786_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177

@[reducible] noncomputable def ec12990_1786_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_358

@[reducible] noncomputable def ec12990_1786_1_373 :
    Nat :=
  ec12990_1786_1_317 ec12990_1786_1_93

@[reducible] noncomputable def ec12990_1786_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_365

@[reducible] noncomputable def ec12990_1786_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec12990_1786_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176

@[reducible] noncomputable def ec12990_1786_1_378 :
    Nat :=
  ec12990_1786_1_317 ec12990_1786_1_142

@[reducible] noncomputable def ec12990_1786_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_366

@[reducible] noncomputable def ec12990_1786_1_380 :
    Nat :=
  Nat.mul (nat_lit 100) ec12990_1786_1_373

@[reducible] noncomputable def ec12990_1786_1_381 :
    Nat :=
  ec12990_1786_1_318 ec12990_1786_1_142

@[reducible] noncomputable def ec12990_1786_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_371

@[reducible] noncomputable def ec12990_1786_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_376

@[reducible] noncomputable def ec12990_1786_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_379

@[reducible] noncomputable def ec12990_1786_1_388 :
    Nat :=
  ec12990_1786_1_317 ec12990_1786_1_178

@[reducible] noncomputable def ec12990_1786_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_383

@[reducible] noncomputable def ec12990_1786_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_386

@[reducible] noncomputable def ec12990_1786_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_385

@[reducible] noncomputable def ec12990_1786_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_389

@[reducible] noncomputable def ec12990_1786_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_396

@[reducible] noncomputable def ec12990_1786_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_398

@[reducible] noncomputable def ec12990_1786_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_400

@[reducible] noncomputable def ec12990_1786_1_409 :
    Nat :=
  ec12990_1786_1_318 ec12990_1786_1_217

@[reducible] noncomputable def ec12990_1786_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_406

@[reducible] noncomputable def ec12990_1786_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_407

@[reducible] noncomputable def ec12990_1786_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) ec12990_1786_1_408

@[reducible] noncomputable def ec12990_1786_1_423 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419

@[reducible] noncomputable def ec12990_1786_1_424 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419

@[reducible] noncomputable def ec12990_1786_1_425 :
    Nat :=
  ec12990_1786_1_424 (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_415

@[reducible] noncomputable def ec12990_1786_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) ec12990_1786_1_418

@[reducible] noncomputable def ec12990_1786_1_432 :
    Nat :=
  ec12990_1786_1_423 (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_433 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430

@[reducible] noncomputable def ec12990_1786_1_434 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430

@[reducible] noncomputable def ec12990_1786_1_440 :
    Nat :=
  ec12990_1786_1_433 (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_441 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_425

@[reducible] noncomputable def ec12990_1786_1_444 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec12990_1786_1_432

@[reducible] noncomputable def ec12990_1786_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_429

@[reducible] noncomputable def ec12990_1786_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_448

@[reducible] noncomputable def ec12990_1786_1_458 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_4

@[reducible] noncomputable def ec12990_1786_1_460 :
    Nat :=
  Nat.mul (nat_lit 70) ec12990_1786_1_440

@[reducible] noncomputable def ec12990_1786_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) ec12990_1786_1_61 ec12990_1786_1_270 ec12990_1786_1_291

@[reducible] noncomputable def ec12990_1786_1_468 :
    Nat :=
  ec12990_1786_1_318 ec12990_1786_1_299

@[reducible] noncomputable def ec12990_1786_1_469 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_62

@[reducible] noncomputable def ec12990_1786_1_470 :
    Nat :=
  ec12990_1786_1_317 ec12990_1786_1_299

@[reducible] noncomputable def ec12990_1786_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_457

@[reducible] noncomputable def ec12990_1786_1_479 :
    Nat :=
  Nat.mul (nat_lit 1000) ec12990_1786_1_469

@[reducible] noncomputable def ec12990_1786_1_482 :
    Nat :=
  ec12990_1786_1_424 ec12990_1786_1_138

@[reducible] noncomputable def ec12990_1786_1_483 :
    Nat :=
  Nat.mul (nat_lit 10) ec12990_1786_1_470

@[reducible] noncomputable def ec12990_1786_1_485 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_79

@[reducible] noncomputable def ec12990_1786_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_475

@[reducible] noncomputable def ec12990_1786_1_502 :
    Nat :=
  Nat.mul (nat_lit 100) ec12990_1786_1_485

@[reducible] noncomputable def ec12990_1786_1_506 :
    Nat :=
  Nat.mul (nat_lit 5) ec12990_1786_1_482

@[reducible] noncomputable def ec12990_1786_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) ec12990_1786_1_487

@[reducible] noncomputable def ec12990_1786_1_511 :
    Nat :=
  ec12990_1786_1_423 ec12990_1786_1_165

@[reducible] noncomputable def ec12990_1786_1_512 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507

@[reducible] noncomputable def ec12990_1786_1_513 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507

@[reducible] noncomputable def ec12990_1786_1_517 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_174

@[reducible] noncomputable def ec12990_1786_1_522 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_174

@[reducible] noncomputable def ec12990_1786_1_524 :
    Nat :=
  ec12990_1786_1_512 (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_532 :
    Nat :=
  ec12990_1786_1_424 ec12990_1786_1_212

@[reducible] noncomputable def ec12990_1786_1_538 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_524

@[reducible] noncomputable def ec12990_1786_1_547 :
    Nat :=
  Nat.mul (nat_lit 65536) ec12990_1786_1_532

@[reducible] noncomputable def ec12990_1786_1_559 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_233

@[reducible] noncomputable def ec12990_1786_1_576 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_248

@[reducible] noncomputable def ec12990_1786_1_581 :
    Nat :=
  Nat.add ec12990_1786_1_367 ec12990_1786_1_339

@[reducible] noncomputable def ec12990_1786_1_586 :
    Nat :=
  ec12990_1786_1_424 ec12990_1786_1_284

@[reducible] noncomputable def ec12990_1786_1_587 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_266

@[reducible] noncomputable def ec12990_1786_1_589 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_163

@[reducible] noncomputable def ec12990_1786_1_590 :
    Nat :=
  Nat.add ec12990_1786_1_380 ec12990_1786_1_335

@[reducible] noncomputable def ec12990_1786_1_594 :
    Nat :=
  ec12990_1786_1_1 ec12990_1786_1_581

@[reducible] noncomputable def ec12990_1786_1_595 :
    Nat :=
  ec12990_1786_1_512 ec12990_1786_1_199

@[reducible] noncomputable def ec12990_1786_1_599 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_285

@[reducible] noncomputable def ec12990_1786_1_603 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_285

@[reducible] noncomputable def ec12990_1786_1_605 :
    Nat :=
  Nat.mul (nat_lit 8) ec12990_1786_1_586

@[reducible] noncomputable def ec12990_1786_1_607 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1966079)) ec12990_1786_1_590

@[reducible] noncomputable def ec12990_1786_1_608 :
    Nat :=
  ec12990_1786_1_423 ec12990_1786_1_309

@[reducible] noncomputable def ec12990_1786_1_613 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_298

@[reducible] noncomputable def ec12990_1786_1_616 :
    Nat :=
  ec12990_1786_1_423 ec12990_1786_1_327

@[reducible] noncomputable def ec12990_1786_1_618 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_316

@[reducible] noncomputable def ec12990_1786_1_623 :
    Nat :=
  ec12990_1786_1_512 ec12990_1786_1_246

@[reducible] noncomputable def ec12990_1786_1_624 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_246

@[reducible] noncomputable def ec12990_1786_1_626 :
    Nat :=
  Nat.add ec12990_1786_1_388 ec12990_1786_1_381

@[reducible] noncomputable def ec12990_1786_1_630 :
    Nat :=
  ec12990_1786_1_424 ec12990_1786_1_338

@[reducible] noncomputable def ec12990_1786_1_639 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_271

@[reducible] noncomputable def ec12990_1786_1_640 :
    Nat :=
  ec12990_1786_1_512 ec12990_1786_1_271

@[reducible] noncomputable def ec12990_1786_1_642 :
    Nat :=
  ec12990_1786_1_424 ec12990_1786_1_358

@[reducible] noncomputable def ec12990_1786_1_643 :
    Nat → Nat :=
  Nat.add ec12990_1786_1_639

@[reducible] noncomputable def ec12990_1786_1_644 :
    Nat :=
  ec12990_1786_1_22 ec12990_1786_1_626

@[reducible] noncomputable def ec12990_1786_1_650 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_282

@[reducible] noncomputable def ec12990_1786_1_651 :
    Nat :=
  ec12990_1786_1_423 ec12990_1786_1_371

@[reducible] noncomputable def ec12990_1786_1_655 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_365

@[reducible] noncomputable def ec12990_1786_1_657 :
    Nat :=
  ec12990_1786_1_512 ec12990_1786_1_301

@[reducible] noncomputable def ec12990_1786_1_661 :
    Nat → Nat :=
  Nat.add ec12990_1786_1_655

@[reducible] noncomputable def ec12990_1786_1_662 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_376

@[reducible] noncomputable def ec12990_1786_1_666 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_310

@[reducible] noncomputable def ec12990_1786_1_673 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_320

@[reducible] noncomputable def ec12990_1786_1_683 :
    Nat :=
  ec12990_1786_1_433 ec12990_1786_1_398

@[reducible] noncomputable def ec12990_1786_1_688 :
    Nat :=
  Nat.add ec12990_1786_1_378 ec12990_1786_1_468

@[reducible] noncomputable def ec12990_1786_1_692 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_351

@[reducible] noncomputable def ec12990_1786_1_694 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_407

@[reducible] noncomputable def ec12990_1786_1_700 :
    Nat :=
  ec12990_1786_1_434 ec12990_1786_1_418

@[reducible] noncomputable def ec12990_1786_1_703 :
    Nat :=
  ec12990_1786_1_22 ec12990_1786_1_688

@[reducible] noncomputable def ec12990_1786_1_706 :
    Nat :=
  Nat.mul (nat_lit 10) ec12990_1786_1_700

@[reducible] noncomputable def ec12990_1786_1_708 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_379

@[reducible] noncomputable def ec12990_1786_1_727 :
    Nat :=
  Nat.add ec12990_1786_1_483 ec12990_1786_1_409

@[reducible] noncomputable def ec12990_1786_1_733 :
    Nat :=
  ec12990_1786_1_15 ec12990_1786_1_727

@[reducible] noncomputable def ec12990_1786_1_734 :
    Nat :=
  ec12990_1786_1_512 ec12990_1786_1_415

@[reducible] noncomputable def ec12990_1786_1_741 :
    Nat :=
  ec12990_1786_1_513 ec12990_1786_1_429

@[reducible] noncomputable def ec12990_1786_1_745 :
    Nat :=
  Nat.add ec12990_1786_1_479 ec12990_1786_1_458

@[reducible] noncomputable def ec12990_1786_1_746 :
    Nat :=
  Nat.add ec12990_1786_1_511 ec12990_1786_1_444

@[reducible] noncomputable def ec12990_1786_1_748 :
    Nat :=
  Nat.add ec12990_1786_1_502 ec12990_1786_1_460

@[reducible] noncomputable def ec12990_1786_1_751 :
    Nat :=
  ec12990_1786_1_1 ec12990_1786_1_745

@[reducible] noncomputable def ec12990_1786_1_755 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2399999)) ec12990_1786_1_748

@[reducible] noncomputable def ec12990_1786_1_760 :
    Nat :=
  Nat.add ec12990_1786_1_361 ec12990_1786_1_644

@[reducible] noncomputable def ec12990_1786_1_774 :
    Nat :=
  Nat.add ec12990_1786_1_441 ec12990_1786_1_608

@[reducible] noncomputable def ec12990_1786_1_777 :
    Nat :=
  ec12990_1786_1_23 ec12990_1786_1_774

@[reducible] noncomputable def ec12990_1786_1_789 :
    Nat :=
  Nat.add ec12990_1786_1_538 ec12990_1786_1_589

@[reducible] noncomputable def ec12990_1786_1_795 :
    Nat :=
  Nat.add ec12990_1786_1_576 ec12990_1786_1_559

@[reducible] noncomputable def ec12990_1786_1_797 :
    Nat :=
  ec12990_1786_1_16 ec12990_1786_1_789

@[reducible] noncomputable def ec12990_1786_1_800 :
    Nat :=
  ec12990_1786_1_8 ec12990_1786_1_795

@[reducible] noncomputable def ec12990_1786_1_810 :
    Nat :=
  Nat.add ec12990_1786_1_506 ec12990_1786_1_651

@[reducible] noncomputable def ec12990_1786_1_816 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec12990_1786_1_810

@[reducible] noncomputable def ec12990_1786_1_824 :
    Nat :=
  Nat.add ec12990_1786_1_603 ec12990_1786_1_618

@[reducible] noncomputable def ec12990_1786_1_829 :
    Nat :=
  Nat.add ec12990_1786_1_595 ec12990_1786_1_624

@[reducible] noncomputable def ec12990_1786_1_833 :
    Nat :=
  Nat.add ec12990_1786_1_694 ec12990_1786_1_517

@[reducible] noncomputable def ec12990_1786_1_835 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_829

@[reducible] noncomputable def ec12990_1786_1_838 :
    Nat :=
  Nat.add ec12990_1786_1_605 ec12990_1786_1_651

@[reducible] noncomputable def ec12990_1786_1_840 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_833

@[reducible] noncomputable def ec12990_1786_1_843 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 699)) ec12990_1786_1_838

@[reducible] noncomputable def ec12990_1786_1_845 :
    Nat :=
  ec12990_1786_1_661 ec12990_1786_1_613

@[reducible] noncomputable def ec12990_1786_1_846 :
    Nat :=
  Nat.add ec12990_1786_1_630 ec12990_1786_1_642

@[reducible] noncomputable def ec12990_1786_1_853 :
    Nat :=
  ec12990_1786_1_643 ec12990_1786_1_650

@[reducible] noncomputable def ec12990_1786_1_866 :
    Nat :=
  Nat.add ec12990_1786_1_706 ec12990_1786_1_599

@[reducible] noncomputable def ec12990_1786_1_871 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_866

@[reducible] noncomputable def ec12990_1786_1_873 :
    Nat :=
  Nat.add ec12990_1786_1_547 ec12990_1786_1_746

@[reducible] noncomputable def ec12990_1786_1_875 :
    Nat :=
  Nat.add ec12990_1786_1_640 ec12990_1786_1_692

@[reducible] noncomputable def ec12990_1786_1_878 :
    Nat :=
  Nat.add ec12990_1786_1_666 ec12990_1786_1_673

@[reducible] noncomputable def ec12990_1786_1_881 :
    Nat :=
  ec12990_1786_1_15 ec12990_1786_1_875

@[reducible] noncomputable def ec12990_1786_1_882 :
    Nat :=
  ec12990_1786_1_19 ec12990_1786_1_873

@[reducible] noncomputable def ec12990_1786_1_884 :
    Nat :=
  Nat.add ec12990_1786_1_662 ec12990_1786_1_683

@[reducible] noncomputable def ec12990_1786_1_886 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_884

@[reducible] noncomputable def ec12990_1786_1_900 :
    Nat :=
  Nat.add ec12990_1786_1_607 ec12990_1786_1_760

@[reducible] noncomputable def ec12990_1786_1_908 :
    Nat :=
  Nat.add ec12990_1786_1_733 ec12990_1786_1_703

@[reducible] noncomputable def ec12990_1786_1_912 :
    Nat :=
  Nat.add ec12990_1786_1_708 ec12990_1786_1_741

@[reducible] noncomputable def ec12990_1786_1_921 :
    Nat :=
  Nat.add ec12990_1786_1_824 ec12990_1786_1_587

@[reducible] noncomputable def ec12990_1786_1_922 :
    Nat :=
  Nat.add ec12990_1786_1_522 ec12990_1786_1_845

@[reducible] noncomputable def ec12990_1786_1_924 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_922

@[reducible] noncomputable def ec12990_1786_1_925 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_921

@[reducible] noncomputable def ec12990_1786_1_934 :
    Nat :=
  Nat.add ec12990_1786_1_846 ec12990_1786_1_616

@[reducible] noncomputable def ec12990_1786_1_936 :
    Nat :=
  ec12990_1786_1_15 ec12990_1786_1_934

@[reducible] noncomputable def ec12990_1786_1_938 :
    Nat :=
  Nat.add ec12990_1786_1_623 ec12990_1786_1_853

@[reducible] noncomputable def ec12990_1786_1_939 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_938

@[reducible] noncomputable def ec12990_1786_1_951 :
    Nat :=
  Nat.add ec12990_1786_1_657 ec12990_1786_1_878

@[reducible] noncomputable def ec12990_1786_1_954 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_951

@[reducible] noncomputable def ec12990_1786_1_972 :
    Nat :=
  Nat.add ec12990_1786_1_843 ec12990_1786_1_816

@[reducible] noncomputable def ec12990_1786_1_974 :
    Nat :=
  Nat.add ec12990_1786_1_734 ec12990_1786_1_912

@[reducible] noncomputable def ec12990_1786_1_975 :
    Nat :=
  ec12990_1786_1_2 ec12990_1786_1_974

@[reducible] noncomputable def ec12990_1786_1_981 :
    Nat :=
  Nat.add ec12990_1786_1_886 ec12990_1786_1_800

@[reducible] noncomputable def ec12990_1786_1_983 :
    Nat :=
  Nat.add ec12990_1786_1_871 ec12990_1786_1_840

@[reducible] noncomputable def ec12990_1786_1_1002 :
    Nat :=
  Nat.add ec12990_1786_1_939 ec12990_1786_1_835

@[reducible] noncomputable def ec12990_1786_1_1004 :
    Nat :=
  Nat.add ec12990_1786_1_882 ec12990_1786_1_936

@[reducible] noncomputable def ec12990_1786_1_1006 :
    Nat :=
  Nat.add ec12990_1786_1_777 ec12990_1786_1_972

@[reducible] noncomputable def ec12990_1786_1_1008 :
    Nat :=
  Nat.add ec12990_1786_1_755 ec12990_1786_1_981

@[reducible] noncomputable def ec12990_1786_1_1010 :
    Nat :=
  Nat.add ec12990_1786_1_881 ec12990_1786_1_954

@[reducible] noncomputable def ec12990_1786_1_1011 :
    Nat :=
  Nat.add ec12990_1786_1_751 ec12990_1786_1_983

@[reducible] noncomputable def ec12990_1786_1_1012 :
    Nat :=
  Nat.add ec12990_1786_1_924 ec12990_1786_1_925

@[reducible] noncomputable def ec12990_1786_1_1013 :
    Nat :=
  Nat.add ec12990_1786_1_797 ec12990_1786_1_975

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end


