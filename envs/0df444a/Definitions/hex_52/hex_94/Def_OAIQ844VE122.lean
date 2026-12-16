-- Prove2me | Definitions.hex_52.hex_94.Def_OAIQ844VE122
-- name    : OAIQ844VE122
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:31:22.478371+00:00
-- url     : https://prove2.me/theorems/5294163c-afd8-5f3d-90be-38b2b11f61cf
-- title:
--   Definitions bundle OAIQ844VE122 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 439 declarations of OpenAI's Lean: 54 definitions and 385 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue.errorStack`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.coeff`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.layout`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.referencePrice`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_250`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_303`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_308`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_404`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_415`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_419`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_425`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_439`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_451`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_473`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_509`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_512`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_522`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_556` and 14 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_AsymptoticEstimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/AsymptoticEstimates.lean), [`EffectiveVojta_Obstruction_DecoderTest`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/DecoderTest.lean), [`EffectiveVojta_Obstruction_HelperAndTargetStacks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HelperAndTargetStacks.lean), [`EffectiveVojta_Obstruction_StackBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/StackBounds.lean), [`EffectiveVojta_Obstruction_StackRemainderBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/StackRemainderBound.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE086` and `OAIQ844VE098` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE139`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Order.WithTop
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_d7.hex_7c.Def_OAIQ844VE098

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HelperAndTargetStacks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The helper and target stacks

Same layout as in the earlier many-target obstruction. We use:
* `U`, containing the difference at each helper (target block zero);
* `B`, with just the target difference;
* `C`, with just the target first probe.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

/-- Input masks at A, transport columns at L, output masks and probe rows at T. -/
def layout : Layout Plane d.Index :=
  StackBound.layout P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T ..

/-- Reference price. -/
def referencePrice : ℝ :=
  StackBound.benchmark P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T
    d.MinusN d.DN d.PlusN d.Row

lemma layout_supp : d.layout.supp ⊆ P.σ.scene.sites := by
  unfold layout StackBound.layout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

/-- Product of transport coefficients. -/
def coeff (i : Fin P.σ.N) (y x : d.DN) : ℤ :=
  ∏ j, d.R i j (y j) (x j)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

variable (P : ProbeParameters)

theorem ec4604_2031_1_13 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec4604_2031_1_24 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec4604_2031_1_3 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_3 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_3 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec4604_2031_1_3 P))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_3 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec4604_2031_1_3 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_3 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec4604_2031_1_3 P))) (@LE.le.{0} Real Real.instLE (ec4604_2031_1_3 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec4604_2031_1_3 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec4604_2031_1_3 P)

theorem ec4604_2031_1_58 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec4604_2031_1_48 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4604_2031_1_48 P)

theorem ec4604_2031_1_92 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec4604_2031_1_29) (@Nat.cast.{0} Real Real.instNatCast (ec4604_2031_1_8 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec4604_2031_1_29 (ec4604_2031_1_8 P) (OAI.NumberTheory.ABC.Scale.hn (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

theorem ec4604_2031_1_96 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_3 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec4604_2031_1_3 P) ec4604_2031_1_33)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec4604_2031_1_3 P) ec4604_2031_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4604_2031_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_3 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_3 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_3 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec4604_2031_1_3 P) ec4604_2031_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec4604_2031_1_3 P) ec4604_2031_1_33 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec4604_2031_1_122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec4604_2031_1_119 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4604_2031_1_119 P)

theorem ec4604_2031_1_124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y a b c : Real), @Eq.{1} Real (ec4604_2031_1_119 P) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_119 P) y) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4604_2031_1_119 P)

theorem ec4604_2031_1_138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_119 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_119 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)

theorem ec4604_2031_1_141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_48 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_48 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_119 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_119 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_48 P) (ec4604_2031_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_119 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2031_1_138 P).2.2.2.2

theorem ec4604_2031_1_146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec4604_2031_1_145 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_145 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4604_2031_1_145 P)

theorem ec4604_2031_1_151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec4604_2031_1_149 P)) (ec4604_2031_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec4604_2031_1_149 P)

theorem ec4604_2031_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_149 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec4604_2031_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec4604_2031_1_149 P)

theorem ec4604_2031_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec4604_2031_1_107 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec4604_2031_1_46 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2031_1_107 P) (ec4604_2031_1_46 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2031_1_42 (ec4604_2031_1_46 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

theorem ec4604_2031_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2031_1_185 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2031_1_185 P))) (ec4604_2031_1_185 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec4604_2031_1_185 P)

theorem ec4604_2031_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2031_1_189 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2031_1_189 P))) (ec4604_2031_1_189 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec4604_2031_1_189 P)

theorem ec4604_2031_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)).2.2.2.2

theorem ec4604_2031_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (ec4604_2031_1_227 P T).2

theorem ec4604_2031_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_159 P T) ec4604_2031_1_127) (ec4604_2031_1_159 P T) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec4604_2031_1_159 P T) ec4604_2031_1_127 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec4604_2031_1_115 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

theorem ec4604_2031_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec4604_2031_1_113 (ec4604_2031_1_232 P T)) (ec4604_2031_1_232 P T) Bool.false (nat_lit 3) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2031_1_113 (ec4604_2031_1_232 P T) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))

theorem ec4604_2031_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_26 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)

theorem ec4604_2031_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_26 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)

theorem ec4604_2031_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T) ec4604_2031_1_26 (ec4604_2031_1_280 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)

theorem ec4604_2031_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_301 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2031_1_301 P T)

theorem ec4604_2031_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_301 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2031_1_301 P T)

theorem ec4604_2031_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) ec4604_2031_1_82 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) ec4604_2031_1_116 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) (Nat.add ec4604_2031_1_82 ec4604_2031_1_116) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2031_1_301 P T) ec4604_2031_1_82 ec4604_2031_1_116

theorem ec4604_2031_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T) ec4604_2031_1_1 (ec4604_2031_1_212 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T) ec4604_2031_1_1 (ec4604_2031_1_159 P T) (ec4604_2031_1_212 P T) (ec4604_2031_1_302 P T)

theorem ec4604_2031_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)) (ec4604_2031_1_159 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_26 ec4604_2031_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_299 P T ec4604_2031_1_1 (ec4604_2031_1_159 P T) (ec4604_2031_1_212 P T) (ec4604_2031_1_302 P T)

theorem ec4604_2031_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_200 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_26 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_300 P T (nat_lit 1) (ec4604_2031_1_200 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec4604_2031_1_402 P T)

theorem ec4604_2031_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) (Nat.add ec4604_2031_1_76 ec4604_2031_1_75) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2031_1_301 P T) (ec4604_2031_1_159 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec4604_2031_1_200 P T)) ec4604_2031_1_76 ec4604_2031_1_75 (ec4604_2031_1_300 P T ec4604_2031_1_1 (ec4604_2031_1_159 P T) (ec4604_2031_1_212 P T) (ec4604_2031_1_302 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2031_1_301 P T) (ec4604_2031_1_200 P T) ec4604_2031_1_55 (nat_lit 4) (ec4604_2031_1_299 P T (nat_lit 1) (ec4604_2031_1_200 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec4604_2031_1_402 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2031_1_200 P T) (ec4604_2031_1_159 P T) Bool.false (nat_lit 1) (nat_lit 3) (ec4604_2031_1_245 P T))

theorem ec4604_2031_1_448 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175 (Nat.add ec4604_2031_1_90 ec4604_2031_1_105) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_157 (nat_lit 0) (ec4604_2031_1_43 ec4604_2031_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4604_2031_1_184) (ec4604_2031_1_180 ec4604_2031_1_5 ec4604_2031_1_157 ec4604_2031_1_86 ec4604_2031_1_181) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4604_2031_1_184 ec4604_2031_1_90 ec4604_2031_1_105 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4604_2031_1_184 ec4604_2031_1_73 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4604_2031_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_42 (nat_lit 0) ec4604_2031_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4604_2031_1_184) (ec4604_2031_1_183 (nat_lit 1) ec4604_2031_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4604_2031_1_322) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4604_2031_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec4604_2031_1_42) ec4604_2031_1_157 ec4604_2031_1_69 ec4604_2031_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4604_2031_1_184 ec4604_2031_1_42 ec4604_2031_1_62 (nat_lit 10000000000) (ec4604_2031_1_180 (nat_lit 1) ec4604_2031_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4604_2031_1_322)) (ec4604_2031_1_183 ec4604_2031_1_5 ec4604_2031_1_157 ec4604_2031_1_86 ec4604_2031_1_181) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4604_2031_1_157 ec4604_2031_1_42 Bool.false (nat_lit 10000000000) (nat_lit 0) ec4604_2031_1_140)))

theorem ec4604_2031_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_3 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_157 (ec4604_2031_1_3 P) ec4604_2031_1_448 (ec4604_2031_1_13 P)

theorem ec4604_2031_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)

theorem ec4604_2031_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)

theorem ec4604_2031_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)

theorem ec4604_2031_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)

theorem ec4604_2031_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4604_2031_1_462 P T m)

theorem ec4604_2031_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_125 ec4604_2031_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_2031_1_125) (Nat.mul n ec4604_2031_1_216) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_468 P T m ec4604_2031_1_125 ec4604_2031_1_216

theorem ec4604_2031_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_192 (ec4604_2031_1_457 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_192 (ec4604_2031_1_205 P T) (ec4604_2031_1_457 P T m) (ec4604_2031_1_463 P T m)

theorem ec4604_2031_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_188 ec4604_2031_1_160 (ec4604_2031_1_455 P T m) (ec4604_2031_1_480 P T m)

theorem ec4604_2031_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_188 ec4604_2031_1_160 (ec4604_2031_1_455 P T m) (ec4604_2031_1_480 P T m)

theorem ec4604_2031_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_188 (ec4604_2031_1_455 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_188 ec4604_2031_1_160 (ec4604_2031_1_455 P T m) (ec4604_2031_1_480 P T m)

theorem ec4604_2031_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_30 P) ec4604_2031_1_268 → @LE.le.{0} Real Real.instLE ec4604_2031_1_160 (ec4604_2031_1_30 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_310 ec4604_2031_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_467 P T m ec4604_2031_1_160 (ec4604_2031_1_30 P) ec4604_2031_1_310 ec4604_2031_1_268 (ec4604_2031_1_481 P T m)

theorem ec4604_2031_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_182 ec4604_2031_1_81 (ec4604_2031_1_454 P T m) (ec4604_2031_1_483 P T m)

theorem ec4604_2031_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_182 ec4604_2031_1_81 (ec4604_2031_1_454 P T m) (ec4604_2031_1_483 P T m)

theorem ec4604_2031_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_182 (ec4604_2031_1_454 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_182 ec4604_2031_1_81 (ec4604_2031_1_454 P T m) (ec4604_2031_1_483 P T m)

theorem ec4604_2031_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_68 P) ec4604_2031_1_272 → @LE.le.{0} Real Real.instLE ec4604_2031_1_81 (ec4604_2031_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_309 ec4604_2031_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_467 P T m ec4604_2031_1_81 (ec4604_2031_1_68 P) ec4604_2031_1_309 ec4604_2031_1_272 (ec4604_2031_1_485 P T m)

theorem ec4604_2031_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_179 (ec4604_2031_1_242 P) (ec4604_2031_1_452 P T m) (ec4604_2031_1_487 P T m)

theorem ec4604_2031_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_242 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_179 (ec4604_2031_1_242 P) (ec4604_2031_1_452 P T m) (ec4604_2031_1_487 P T m)

theorem ec4604_2031_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_179 (ec4604_2031_1_452 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_179 (ec4604_2031_1_242 P) (ec4604_2031_1_452 P T m) (ec4604_2031_1_487 P T m)

theorem ec4604_2031_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_190 P) ec4604_2031_1_19) ec4604_2031_1_345 → @Eq.{1} Real (ec4604_2031_1_242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_190 P) ec4604_2031_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_304 ec4604_2031_1_345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_190 P) ec4604_2031_1_19) ec4604_2031_1_304 ec4604_2031_1_345 (ec4604_2031_1_490 P T m)

theorem ec4604_2031_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_65 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_177 (ec4604_2031_1_65 P) (ec4604_2031_1_449 P T m) (ec4604_2031_1_491 P T m)

theorem ec4604_2031_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_65 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_177 (ec4604_2031_1_65 P) (ec4604_2031_1_449 P T m) (ec4604_2031_1_491 P T m)

theorem ec4604_2031_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_177 (ec4604_2031_1_449 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_177 (ec4604_2031_1_65 P) (ec4604_2031_1_449 P T m) (ec4604_2031_1_491 P T m)

theorem ec4604_2031_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_242 P) ec4604_2031_1_305 → @LE.le.{0} Real Real.instLE (ec4604_2031_1_65 P) (ec4604_2031_1_242 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_298 ec4604_2031_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_467 P T m (ec4604_2031_1_65 P) (ec4604_2031_1_242 P) ec4604_2031_1_298 ec4604_2031_1_305 (ec4604_2031_1_493 P T m)

theorem ec4604_2031_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_176) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_176 (ec4604_2031_1_153 P) (ec4604_2031_1_446 P T m) (ec4604_2031_1_495 P T m)

theorem ec4604_2031_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_176 (ec4604_2031_1_446 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_176 (ec4604_2031_1_153 P) (ec4604_2031_1_446 P T m) (ec4604_2031_1_495 P T m)

theorem ec4604_2031_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_176) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_176 (ec4604_2031_1_153 P) (ec4604_2031_1_446 P T m) (ec4604_2031_1_495 P T m)

theorem ec4604_2031_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2031_1_153 P))) (Nat.mul (nat_lit 65536) ec4604_2031_1_294) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m (ec4604_2031_1_153 P) ec4604_2031_1_294 (nat_lit 65536) (ec4604_2031_1_497 P T m)

theorem ec4604_2031_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_173 ec4604_2031_1_22 (ec4604_2031_1_445 P T m) (ec4604_2031_1_498 P T m)

theorem ec4604_2031_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_173 (ec4604_2031_1_445 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_173 ec4604_2031_1_22 (ec4604_2031_1_445 P T m) (ec4604_2031_1_498 P T m)

theorem ec4604_2031_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_173 ec4604_2031_1_22 (ec4604_2031_1_445 P T m) (ec4604_2031_1_498 P T m)

theorem ec4604_2031_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_147 P) ec4604_2031_1_63) ec4604_2031_1_328 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2031_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_147 P) ec4604_2031_1_63) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_297 ec4604_2031_1_328) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_469 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2031_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_147 P) ec4604_2031_1_63) ec4604_2031_1_297 ec4604_2031_1_328 (ec4604_2031_1_500 P T m)

theorem ec4604_2031_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2031_1_22)) (Nat.mul (nat_lit 10) ec4604_2031_1_287) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m ec4604_2031_1_22 ec4604_2031_1_287 (nat_lit 10) (ec4604_2031_1_503 P T m)

theorem ec4604_2031_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_22) (Nat.mul (nat_lit 256) ec4604_2031_1_288) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_468 P T m ec4604_2031_1_22 ec4604_2031_1_288 (nat_lit 256) (ec4604_2031_1_501 P T m)

theorem ec4604_2031_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_147 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_172 (ec4604_2031_1_147 P) (ec4604_2031_1_444 P T m) (ec4604_2031_1_502 P T m)

theorem ec4604_2031_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_147 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_172 (ec4604_2031_1_147 P) (ec4604_2031_1_444 P T m) (ec4604_2031_1_502 P T m)

theorem ec4604_2031_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_172 (ec4604_2031_1_444 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_172 (ec4604_2031_1_147 P) (ec4604_2031_1_444 P T m) (ec4604_2031_1_502 P T m)

theorem ec4604_2031_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_17 ec4604_2031_1_224 → @Eq.{1} Real ec4604_2031_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2031_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_291 ec4604_2031_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2031_1_22) ec4604_2031_1_17 ec4604_2031_1_291 ec4604_2031_1_224 (ec4604_2031_1_505 P T m)

theorem ec4604_2031_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4604_2031_1_147 P)) (Nat.mul (nat_lit 100) ec4604_2031_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_468 P T m (ec4604_2031_1_147 P) ec4604_2031_1_284 (nat_lit 100) (ec4604_2031_1_508 P T m)

theorem ec4604_2031_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec4604_2031_1_147 P))) (Nat.mul (nat_lit 160) ec4604_2031_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m (ec4604_2031_1_147 P) ec4604_2031_1_283 (nat_lit 160) (ec4604_2031_1_507 P T m)

theorem ec4604_2031_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_63 ec4604_2031_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_147 P) ec4604_2031_1_63) (Nat.add ec4604_2031_1_284 ec4604_2031_1_208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_475 P T m (ec4604_2031_1_147 P) ec4604_2031_1_63 ec4604_2031_1_284 ec4604_2031_1_208 (ec4604_2031_1_508 P T m)

theorem ec4604_2031_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_171 (ec4604_2031_1_443 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_171 ec4604_2031_1_19 (ec4604_2031_1_443 P T m) (ec4604_2031_1_509 P T m)

theorem ec4604_2031_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_171 ec4604_2031_1_19 (ec4604_2031_1_443 P T m) (ec4604_2031_1_509 P T m)

theorem ec4604_2031_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_171 ec4604_2031_1_19 (ec4604_2031_1_443 P T m) (ec4604_2031_1_509 P T m)

theorem ec4604_2031_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2031_1_19)) (Nat.mul (nat_lit 10) ec4604_2031_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m ec4604_2031_1_19 ec4604_2031_1_277 (nat_lit 10) (ec4604_2031_1_516 P T m)

theorem ec4604_2031_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4604_2031_1_19) (Nat.mul (nat_lit 2) ec4604_2031_1_278) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_468 P T m ec4604_2031_1_19 ec4604_2031_1_278 (nat_lit 2) (ec4604_2031_1_515 P T m)

theorem ec4604_2031_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_189 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_168 (ec4604_2031_1_189 P) (ec4604_2031_1_441 P T m) (ec4604_2031_1_514 P T m)

theorem ec4604_2031_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_168 (ec4604_2031_1_189 P) (ec4604_2031_1_441 P T m) (ec4604_2031_1_514 P T m)

theorem ec4604_2031_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_168 (ec4604_2031_1_441 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_168 (ec4604_2031_1_189 P) (ec4604_2031_1_441 P T m) (ec4604_2031_1_514 P T m)

theorem ec4604_2031_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_17) ec4604_2031_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_2031_1_44 ec4604_2031_1_17)) (Nat.add ec4604_2031_1_281 ec4604_2031_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_470 P T m ec4604_2031_1_44 ec4604_2031_1_17 ec4604_2031_1_281 ec4604_2031_1_223 (ec4604_2031_1_517 P T m)

theorem ec4604_2031_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec4604_2031_1_147 P))) ec4604_2031_1_286 → @Eq.{1} Real (ec4604_2031_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec4604_2031_1_147 P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_275 ec4604_2031_1_286) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec4604_2031_1_147 P))) ec4604_2031_1_275 ec4604_2031_1_286 (ec4604_2031_1_519 P T m)

theorem ec4604_2031_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Real Real.instLE (ec4604_2031_1_65 P) (ec4604_2031_1_242 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_298 ec4604_2031_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_496 P T m (ec4604_2031_1_489 P T m)

theorem ec4604_2031_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_68 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_166 (ec4604_2031_1_68 P) (ec4604_2031_1_440 P T m) (ec4604_2031_1_521 P T m)

theorem ec4604_2031_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_166 (ec4604_2031_1_440 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_166 (ec4604_2031_1_68 P) (ec4604_2031_1_440 P T m) (ec4604_2031_1_521 P T m)

theorem ec4604_2031_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_68 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_166 (ec4604_2031_1_68 P) (ec4604_2031_1_440 P T m) (ec4604_2031_1_521 P T m)

theorem ec4604_2031_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_126 P)) ec4604_2031_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_68 P) (ec4604_2031_1_126 P))) (Nat.add ec4604_2031_1_270 ec4604_2031_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_470 P T m (ec4604_2031_1_68 P) (ec4604_2031_1_126 P) ec4604_2031_1_270 ec4604_2031_1_262 (ec4604_2031_1_527 P T m)

theorem ec4604_2031_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_30 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_164 (ec4604_2031_1_30 P) (ec4604_2031_1_438 P T m) (ec4604_2031_1_526 P T m)

theorem ec4604_2031_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_30 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_164 (ec4604_2031_1_30 P) (ec4604_2031_1_438 P T m) (ec4604_2031_1_526 P T m)

theorem ec4604_2031_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_164 (ec4604_2031_1_438 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_164 (ec4604_2031_1_30 P) (ec4604_2031_1_438 P T m) (ec4604_2031_1_526 P T m)

theorem ec4604_2031_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_30 P))) ec4604_2031_1_268 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_473 P T m (ec4604_2031_1_30 P) ec4604_2031_1_268 (ec4604_2031_1_530 P T m)

theorem ec4604_2031_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec4604_2031_1_30 P))) (Nat.mul (nat_lit 200) ec4604_2031_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m (ec4604_2031_1_30 P) ec4604_2031_1_267 (nat_lit 200) (ec4604_2031_1_529 P T m)

theorem ec4604_2031_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_162 (ec4604_2031_1_435 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_162 (ec4604_2031_1_196 P) (ec4604_2031_1_435 P T m) (ec4604_2031_1_531 P T m)

theorem ec4604_2031_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_196 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_162 (ec4604_2031_1_196 P) (ec4604_2031_1_435 P T m) (ec4604_2031_1_531 P T m)

theorem ec4604_2031_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_196 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_162 (ec4604_2031_1_196 P) (ec4604_2031_1_435 P T m) (ec4604_2031_1_531 P T m)

theorem ec4604_2031_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_67 P) ec4604_2031_1_263 → @Eq.{1} Real (ec4604_2031_1_67 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_30 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_268 ec4604_2031_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_30 P)) (ec4604_2031_1_67 P) ec4604_2031_1_268 ec4604_2031_1_263 (ec4604_2031_1_532 P T m)

theorem ec4604_2031_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_126 P) ec4604_2031_1_260 → @Eq.{1} Real (ec4604_2031_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec4604_2031_1_30 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_273 ec4604_2031_1_260) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec4604_2031_1_30 P)) (ec4604_2031_1_126 P) ec4604_2031_1_273 ec4604_2031_1_260 (ec4604_2031_1_533 P T m)

theorem ec4604_2031_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_98 P T) ec4604_2031_1_251 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T)) (Nat.add ec4604_2031_1_265 ec4604_2031_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_475 P T m (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T) ec4604_2031_1_265 ec4604_2031_1_251 (ec4604_2031_1_536 P T m)

theorem ec4604_2031_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_189 P) ec4604_2031_1_274 → @Eq.{1} Real (ec4604_2031_1_196 P) (ec4604_2031_1_189 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_266 ec4604_2031_1_274) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_196 P) (ec4604_2031_1_189 P) ec4604_2031_1_266 ec4604_2031_1_274 (ec4604_2031_1_535 P T m)

theorem ec4604_2031_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_67 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_158 (ec4604_2031_1_67 P) (ec4604_2031_1_434 P T m) (ec4604_2031_1_534 P T m)

theorem ec4604_2031_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_158 (ec4604_2031_1_434 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_158 (ec4604_2031_1_67 P) (ec4604_2031_1_434 P T m) (ec4604_2031_1_534 P T m)

theorem ec4604_2031_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_67 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_158 (ec4604_2031_1_67 P) (ec4604_2031_1_434 P T m) (ec4604_2031_1_534 P T m)

theorem ec4604_2031_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_123 P) ec4604_2031_1_248 → @Eq.{1} Real (ec4604_2031_1_123 P) (ec4604_2031_1_67 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_264 ec4604_2031_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (ec4604_2031_1_67 P) (ec4604_2031_1_123 P) ec4604_2031_1_264 ec4604_2031_1_248 (ec4604_2031_1_543 P T m)

theorem ec4604_2031_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_156 (ec4604_2031_1_126 P) (ec4604_2031_1_433 P T m) (ec4604_2031_1_542 P T m)

theorem ec4604_2031_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_156 (ec4604_2031_1_433 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_156 (ec4604_2031_1_126 P) (ec4604_2031_1_433 P T m) (ec4604_2031_1_542 P T m)

theorem ec4604_2031_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_156 (ec4604_2031_1_126 P) (ec4604_2031_1_433 P T m) (ec4604_2031_1_542 P T m)

theorem ec4604_2031_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_150 (ec4604_2031_1_431 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_150 ec4604_2031_1_16 (ec4604_2031_1_431 P T m) (ec4604_2031_1_546 P T m)

theorem ec4604_2031_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_150 ec4604_2031_1_16 (ec4604_2031_1_431 P T m) (ec4604_2031_1_546 P T m)

theorem ec4604_2031_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_150 ec4604_2031_1_16 (ec4604_2031_1_431 P T m) (ec4604_2031_1_546 P T m)

theorem ec4604_2031_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Real Real.instLE ec4604_2031_1_160 (ec4604_2031_1_30 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_310 ec4604_2031_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_484 P T m (ec4604_2031_1_530 P T m)

theorem ec4604_2031_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Real Real.instLE ec4604_2031_1_81 (ec4604_2031_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_309 ec4604_2031_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_488 P T m (ec4604_2031_1_525 P T m)

theorem ec4604_2031_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_309 ec4604_2031_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_552 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec4604_2031_1_64 (ec4604_2031_1_48 P) (ec4604_2031_1_92 P) ec4604_2031_1_178)

theorem ec4604_2031_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_310 ec4604_2031_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_551 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec4604_2031_1_157 (ec4604_2031_1_3 P) (ec4604_2031_1_13 P) ec4604_2031_1_448)

theorem ec4604_2031_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_16)) (Nat.mul (nat_lit 256) ec4604_2031_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m ec4604_2031_1_16 ec4604_2031_1_259 (nat_lit 256) (ec4604_2031_1_549 P T m)

theorem ec4604_2031_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_142 (ec4604_2031_1_427 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_142 (ec4604_2031_1_236 P T) (ec4604_2031_1_427 P T m) (ec4604_2031_1_548 P T m)

theorem ec4604_2031_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_236 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_142 (ec4604_2031_1_236 P T) (ec4604_2031_1_427 P T m) (ec4604_2031_1_548 P T m)

theorem ec4604_2031_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_236 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_142 (ec4604_2031_1_236 P T) (ec4604_2031_1_427 P T m) (ec4604_2031_1_548 P T m)

theorem ec4604_2031_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec4604_2031_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_374 Bool.false (nat_lit 50331647999) (ec4604_2031_1_553 P T m)

theorem ec4604_2031_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 10066329587199)) ec4604_2031_1_375) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_375 Bool.false (nat_lit 10066329587199) (ec4604_2031_1_554 P T m)

theorem ec4604_2031_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec4604_2031_1_125) ec4604_2031_1_222 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec4604_2031_1_125) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_261 ec4604_2031_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_467 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec4604_2031_1_125) ec4604_2031_1_261 ec4604_2031_1_222 (ec4604_2031_1_555 P T m)

theorem ec4604_2031_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_16 ec4604_2031_1_257 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_236 P T) ec4604_2031_1_16) (Nat.add ec4604_2031_1_256 ec4604_2031_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_475 P T m (ec4604_2031_1_236 P T) ec4604_2031_1_16 ec4604_2031_1_256 ec4604_2031_1_257 (ec4604_2031_1_557 P T m)

theorem ec4604_2031_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T)) ec4604_2031_1_346 → @Eq.{1} Real (ec4604_2031_1_236 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_254 ec4604_2031_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_236 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T)) ec4604_2031_1_254 ec4604_2031_1_346 (ec4604_2031_1_558 P T m)

theorem ec4604_2031_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_139 (ec4604_2031_1_426 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_139 (ec4604_2031_1_98 P T) (ec4604_2031_1_426 P T m) (ec4604_2031_1_556 P T m)

theorem ec4604_2031_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_98 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_139 (ec4604_2031_1_98 P T) (ec4604_2031_1_426 P T m) (ec4604_2031_1_556 P T m)

theorem ec4604_2031_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_98 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_139 (ec4604_2031_1_98 P T) (ec4604_2031_1_426 P T m) (ec4604_2031_1_556 P T m)

theorem ec4604_2031_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_376 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_377 ec4604_2031_1_376) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_377 ec4604_2031_1_376 Bool.false Bool.false (ec4604_2031_1_559 P T m)

theorem ec4604_2031_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_123 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_136 (ec4604_2031_1_123 P) (ec4604_2031_1_423 P T m) (ec4604_2031_1_564 P T m)

theorem ec4604_2031_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_136 (ec4604_2031_1_423 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_136 (ec4604_2031_1_123 P) (ec4604_2031_1_423 P T m) (ec4604_2031_1_564 P T m)

theorem ec4604_2031_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_123 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_136 (ec4604_2031_1_123 P) (ec4604_2031_1_423 P T m) (ec4604_2031_1_564 P T m)

theorem ec4604_2031_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_98 P T)) ec4604_2031_1_252 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_123 P) (ec4604_2031_1_98 P T))) (Nat.add ec4604_2031_1_249 ec4604_2031_1_252) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_470 P T m (ec4604_2031_1_123 P) (ec4604_2031_1_98 P T) ec4604_2031_1_249 ec4604_2031_1_252 (ec4604_2031_1_570 P T m)

theorem ec4604_2031_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_132 (ec4604_2031_1_420 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_132 (ec4604_2031_1_163 P T) (ec4604_2031_1_420 P T m) (ec4604_2031_1_569 P T m)

theorem ec4604_2031_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_163 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_132 (ec4604_2031_1_163 P T) (ec4604_2031_1_420 P T m) (ec4604_2031_1_569 P T m)

theorem ec4604_2031_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_163 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_132 (ec4604_2031_1_163 P T) (ec4604_2031_1_420 P T m) (ec4604_2031_1_569 P T m)

theorem ec4604_2031_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_20) ec4604_2031_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_163 P T) ec4604_2031_1_20)) (Nat.add ec4604_2031_1_246 ec4604_2031_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_470 P T m (ec4604_2031_1_163 P T) ec4604_2031_1_20 ec4604_2031_1_246 ec4604_2031_1_221 (ec4604_2031_1_574 P T m)

theorem ec4604_2031_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_185 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_129 (ec4604_2031_1_185 P) (ec4604_2031_1_415 P T m) (ec4604_2031_1_572 P T m)

theorem ec4604_2031_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_185 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_129 (ec4604_2031_1_185 P) (ec4604_2031_1_415 P T m) (ec4604_2031_1_572 P T m)

theorem ec4604_2031_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_129 (ec4604_2031_1_415 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_129 (ec4604_2031_1_185 P) (ec4604_2031_1_415 P T m) (ec4604_2031_1_572 P T m)

theorem ec4604_2031_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_155 P) ec4604_2031_1_289 → @Eq.{1} Real (ec4604_2031_1_185 P) (ec4604_2031_1_155 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_243 ec4604_2031_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_185 P) (ec4604_2031_1_155 P) ec4604_2031_1_243 ec4604_2031_1_289 (ec4604_2031_1_576 P T m)

theorem ec4604_2031_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_190 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_121 (ec4604_2031_1_190 P) (ec4604_2031_1_408 P T m) (ec4604_2031_1_578 P T m)

theorem ec4604_2031_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_190 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_121 (ec4604_2031_1_190 P) (ec4604_2031_1_408 P T m) (ec4604_2031_1_578 P T m)

theorem ec4604_2031_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_121 (ec4604_2031_1_408 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_121 (ec4604_2031_1_190 P) (ec4604_2031_1_408 P T m) (ec4604_2031_1_578 P T m)

theorem ec4604_2031_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec4604_2031_1_147 P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_275 ec4604_2031_1_286) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_523 P T m (ec4604_2031_1_512 P T m)

theorem ec4604_2031_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_275 ec4604_2031_1_286) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_583 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2031_1_189 P) (ec4604_2031_1_147 P) Bool.true (nat_lit 160) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2031_1_128 (ec4604_2031_1_147 P) Bool.true (nat_lit 160) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec4604_2031_1_109 Bool.false (nat_lit 160) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 160)))))

theorem ec4604_2031_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_19 ec4604_2031_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_190 P) ec4604_2031_1_19) (Nat.add ec4604_2031_1_240 ec4604_2031_1_278) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_475 P T m (ec4604_2031_1_190 P) ec4604_2031_1_19 ec4604_2031_1_240 ec4604_2031_1_278 (ec4604_2031_1_580 P T m)

theorem ec4604_2031_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_185 P) ec4604_2031_1_244 → @Eq.{1} Real (ec4604_2031_1_190 P) (ec4604_2031_1_185 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_241 ec4604_2031_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_190 P) (ec4604_2031_1_185 P) ec4604_2031_1_241 ec4604_2031_1_244 (ec4604_2031_1_581 P T m)

theorem ec4604_2031_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_106 (ec4604_2031_1_385 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_106 (ec4604_2031_1_276 P T) (ec4604_2031_1_385 P T m) (ec4604_2031_1_582 P T m)

theorem ec4604_2031_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_276 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_106 (ec4604_2031_1_276 P T) (ec4604_2031_1_385 P T m) (ec4604_2031_1_582 P T m)

theorem ec4604_2031_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_276 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_106 (ec4604_2031_1_276 P T) (ec4604_2031_1_385 P T m) (ec4604_2031_1_582 P T m)

theorem ec4604_2031_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_368) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_368 Bool.false (nat_lit 12799) (ec4604_2031_1_584 P T m)

theorem ec4604_2031_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_100 (ec4604_2031_1_382 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_100 (ec4604_2031_1_39 m) (ec4604_2031_1_382 P T m) (ec4604_2031_1_587 P T m)

theorem ec4604_2031_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_39 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_100 (ec4604_2031_1_39 m) (ec4604_2031_1_382 P T m) (ec4604_2031_1_587 P T m)

theorem ec4604_2031_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_39 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_100 (ec4604_2031_1_39 m) (ec4604_2031_1_382 P T m) (ec4604_2031_1_587 P T m)

theorem ec4604_2031_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_236 P T) ec4604_2031_1_16) ec4604_2031_1_338 → @Eq.{1} Real (ec4604_2031_1_276 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_236 P T) ec4604_2031_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_238 ec4604_2031_1_338) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_276 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_236 P T) ec4604_2031_1_16) ec4604_2031_1_238 ec4604_2031_1_338 (ec4604_2031_1_589 P T m)

theorem ec4604_2031_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_65 P) ec4604_2031_1_296 → @LE.le.{0} Real Real.instLE (ec4604_2031_1_39 m) (ec4604_2031_1_65 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_234 ec4604_2031_1_296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_467 P T m (ec4604_2031_1_39 m) (ec4604_2031_1_65 P) ec4604_2031_1_234 ec4604_2031_1_296 (ec4604_2031_1_592 P T m)

theorem ec4604_2031_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_99 ec4604_2031_1_285 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_99 (ec4604_2031_1_303 P T m) ec4604_2031_1_285 (ec4604_2031_1_591 P T m)

theorem ec4604_2031_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_303 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_99 (ec4604_2031_1_303 P T m) ec4604_2031_1_285 (ec4604_2031_1_591 P T m)

theorem ec4604_2031_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (ec4604_2031_1_303 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_99 (ec4604_2031_1_303 P T m) ec4604_2031_1_285 (ec4604_2031_1_591 P T m)

theorem ec4604_2031_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_276 P T) ec4604_2031_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T)) (Nat.add ec4604_2031_1_233 ec4604_2031_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_475 P T m (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T) ec4604_2031_1_233 ec4604_2031_1_235 (ec4604_2031_1_593 P T m)

theorem ec4604_2031_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_93 ec4604_2031_1_18 ec4604_2031_1_255 (ec4604_2031_1_596 P T m)

theorem ec4604_2031_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_93 ec4604_2031_1_255 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_93 ec4604_2031_1_18 ec4604_2031_1_255 (ec4604_2031_1_596 P T m)

theorem ec4604_2031_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_93 ec4604_2031_1_18 ec4604_2031_1_255 (ec4604_2031_1_596 P T m)

theorem ec4604_2031_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T)) ec4604_2031_1_323 → @Eq.{1} Real (ec4604_2031_1_303 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_230 ec4604_2031_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m (ec4604_2031_1_303 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T)) ec4604_2031_1_230 ec4604_2031_1_323 (ec4604_2031_1_597 P T m)

theorem ec4604_2031_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_18)) ec4604_2031_1_226 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_473 P T m ec4604_2031_1_18 ec4604_2031_1_226 (ec4604_2031_1_600 P T m)

theorem ec4604_2031_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_88 ec4604_2031_1_17 ec4604_2031_1_228 (ec4604_2031_1_601 P T m)

theorem ec4604_2031_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_88 ec4604_2031_1_17 ec4604_2031_1_228 (ec4604_2031_1_601 P T m)

theorem ec4604_2031_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_88 ec4604_2031_1_228 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_88 ec4604_2031_1_17 ec4604_2031_1_228 (ec4604_2031_1_601 P T m)

theorem ec4604_2031_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4604_2031_1_19) ec4604_2031_1_282 → @Eq.{1} Real ec4604_2031_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4604_2031_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_225 ec4604_2031_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_476 P T m ec4604_2031_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4604_2031_1_19) ec4604_2031_1_225 ec4604_2031_1_282 (ec4604_2031_1_602 P T m)

theorem ec4604_2031_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_70 ec4604_2031_1_194 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_70 ec4604_2031_1_20 ec4604_2031_1_194 (ec4604_2031_1_607 P T m)

theorem ec4604_2031_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_70 ec4604_2031_1_20 ec4604_2031_1_194 (ec4604_2031_1_607 P T m)

theorem ec4604_2031_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_70 ec4604_2031_1_20 ec4604_2031_1_194 (ec4604_2031_1_607 P T m)

theorem ec4604_2031_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_20 ec4604_2031_1_218 → @Eq.{1} Real ec4604_2031_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_226 ec4604_2031_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_18) ec4604_2031_1_20 ec4604_2031_1_226 ec4604_2031_1_218 (ec4604_2031_1_604 P T m)

theorem ec4604_2031_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LT.lt.{0} Real Real.instLT (ec4604_2031_1_205 P T) (ec4604_2031_1_303 P T m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_314 ec4604_2031_1_231) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_469 P T m (ec4604_2031_1_205 P T) (ec4604_2031_1_303 P T m) ec4604_2031_1_314 ec4604_2031_1_231 (ec4604_2031_1_460 P T m ec4604_2031_1_192 (ec4604_2031_1_205 P T) (ec4604_2031_1_457 P T m) (ec4604_2031_1_463 P T m)) (ec4604_2031_1_598 P T m)

theorem ec4604_2031_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_59 ec4604_2031_1_154 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_59 ec4604_2031_1_125 ec4604_2031_1_154 (ec4604_2031_1_609 P T m)

theorem ec4604_2031_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_59 ec4604_2031_1_125 ec4604_2031_1_154 (ec4604_2031_1_609 P T m)

theorem ec4604_2031_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_59 ec4604_2031_1_125 ec4604_2031_1_154 (ec4604_2031_1_609 P T m)

theorem ec4604_2031_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_196 P) (ec4604_2031_1_189 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_266 ec4604_2031_1_274) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_540 P T m (ec4604_2031_1_520 P T m)

theorem ec4604_2031_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_266 ec4604_2031_1_274) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_617 P T m (ec4604_2031_1_191 P).2

theorem ec4604_2031_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_25 ec4604_2031_1_130 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_25 ec4604_2031_1_15 ec4604_2031_1_130 (ec4604_2031_1_614 P T m)

theorem ec4604_2031_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_25 ec4604_2031_1_15 ec4604_2031_1_130 (ec4604_2031_1_614 P T m)

theorem ec4604_2031_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_25 ec4604_2031_1_15 ec4604_2031_1_130 (ec4604_2031_1_614 P T m)

theorem ec4604_2031_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_2031_1_125) (Nat.mul (nat_lit 100) ec4604_2031_1_216) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_477 P T m (nat_lit 100) (ec4604_2031_1_615 P T m)

theorem ec4604_2031_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec4604_2031_1_125) (Nat.mul (nat_lit 406) ec4604_2031_1_216) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_477 P T m (nat_lit 406) (ec4604_2031_1_615 P T m)

theorem ec4604_2031_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4604_2031_1_125)) (Nat.mul (nat_lit 594) ec4604_2031_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m ec4604_2031_1_125 ec4604_2031_1_215 (nat_lit 594) (ec4604_2031_1_616 P T m)

theorem ec4604_2031_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_19 ec4604_2031_1_278 → @Eq.{1} Real ec4604_2031_1_19 ec4604_2031_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_215 ec4604_2031_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m ec4604_2031_1_125 ec4604_2031_1_19 ec4604_2031_1_215 ec4604_2031_1_278 (ec4604_2031_1_616 P T m)

theorem ec4604_2031_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_364) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_364 Bool.false (nat_lit 12799) (ec4604_2031_1_618 P T m)

theorem ec4604_2031_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 ec4604_2031_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m ec4604_2031_1_11 ec4604_2031_1_66 ec4604_2031_1_84 (ec4604_2031_1_619 P T m)

theorem ec4604_2031_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 ec4604_2031_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m ec4604_2031_1_11 ec4604_2031_1_66 ec4604_2031_1_84 (ec4604_2031_1_619 P T m)

theorem ec4604_2031_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) ec4604_2031_1_11 ec4604_2031_1_84 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_461 P T m ec4604_2031_1_11 ec4604_2031_1_66 ec4604_2031_1_84 (ec4604_2031_1_619 P T m)

theorem ec4604_2031_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_160 ec4604_2031_1_311 → @Eq.{1} Real ec4604_2031_1_160 ec4604_2031_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_209 ec4604_2031_1_311) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m ec4604_2031_1_15 ec4604_2031_1_160 ec4604_2031_1_209 ec4604_2031_1_311 (ec4604_2031_1_621 P T m)

theorem ec4604_2031_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_22) ec4604_2031_1_293 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4604_2031_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_220 ec4604_2031_1_293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_467 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4604_2031_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_22) ec4604_2031_1_220 ec4604_2031_1_293 (ec4604_2031_1_624 P T m)

theorem ec4604_2031_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_373 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_365 ec4604_2031_1_373) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_365 ec4604_2031_1_373 Bool.false Bool.false (ec4604_2031_1_626 P T m)

theorem ec4604_2031_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) ec4604_2031_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_464 P T m (nat_lit 1) ec4604_2031_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3226793415307388)) (ec4604_2031_1_629 P T m)

theorem ec4604_2031_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_460 P T m (nat_lit 1) ec4604_2031_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3226793415307388)) (ec4604_2031_1_629 P T m)

theorem ec4604_2031_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_81 ec4604_2031_1_308 → @Eq.{1} Real ec4604_2031_1_81 ec4604_2031_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_207 ec4604_2031_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m ec4604_2031_1_66 ec4604_2031_1_81 ec4604_2031_1_207 ec4604_2031_1_308 (ec4604_2031_1_628 P T m)

theorem ec4604_2031_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add (nat_lit 0) ec4604_2031_1_206) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_66 (nat_lit 0) ec4604_2031_1_206 (ec4604_2031_1_465 P T m) (ec4604_2031_1_627 P T m)

theorem ec4604_2031_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add (nat_lit 0) ec4604_2031_1_206) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_636 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec4604_2031_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_2031_1_42) (Nat.mul (nat_lit 1048576) ec4604_2031_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_468 P T m ec4604_2031_1_42 ec4604_2031_1_202 (nat_lit 1048576) (ec4604_2031_1_633 P T m)

theorem ec4604_2031_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4604_2031_1_42)) (Nat.mul (nat_lit 69) ec4604_2031_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_471 P T m ec4604_2031_1_42 ec4604_2031_1_201 (nat_lit 69) (ec4604_2031_1_634 P T m)

theorem ec4604_2031_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_68 P) (ec4604_2031_1_126 P))) (Nat.add ec4604_2031_1_270 ec4604_2031_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_528 P T m (ec4604_2031_1_547 P T m)

theorem ec4604_2031_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add (nat_lit 0) ec4604_2031_1_202) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_469 P T m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_42 (nat_lit 0) ec4604_2031_1_202 (ec4604_2031_1_465 P T m) (ec4604_2031_1_633 P T m)

theorem ec4604_2031_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add (nat_lit 0) ec4604_2031_1_202) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_641 P T m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec4604_2031_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec4604_2031_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_211 Bool.false (nat_lit 50331647999) (ec4604_2031_1_637 P T m)

theorem ec4604_2031_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_2031_1_125) ec4604_2031_1_219 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4604_2031_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_2031_1_125) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_204 ec4604_2031_1_219) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_469 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4604_2031_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_2031_1_125) ec4604_2031_1_204 ec4604_2031_1_219 (ec4604_2031_1_639 P T m)

theorem ec4604_2031_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_67 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_30 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_268 ec4604_2031_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_537 P T m (ec4604_2031_1_541 P T m)

theorem ec4604_2031_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_268 ec4604_2031_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_645 P T m (ec4604_2031_1_24 P).1

theorem ec4604_2031_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_153 P) ec4604_2031_1_292 → @Eq.{1} Real (ec4604_2031_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_68 P) (ec4604_2031_1_126 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_359 ec4604_2031_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_68 P) (ec4604_2031_1_126 P)) (ec4604_2031_1_153 P) ec4604_2031_1_359 ec4604_2031_1_292 (ec4604_2031_1_640 P T m)

theorem ec4604_2031_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 229815877298246)) ec4604_2031_1_203) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_203 Bool.true (nat_lit 229815877298246) (ec4604_2031_1_642 P T m)

theorem ec4604_2031_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Real Real.instLE (ec4604_2031_1_39 m) (ec4604_2031_1_65 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_234 ec4604_2031_1_296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_595 P T m (ec4604_2031_1_494 P T m)

theorem ec4604_2031_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_317 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_217 ec4604_2031_1_317) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_217 ec4604_2031_1_317 Bool.false Bool.true (ec4604_2031_1_643 P T m)

theorem ec4604_2031_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_360) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_360 Bool.false (nat_lit 12799) (ec4604_2031_1_646 P T m)

theorem ec4604_2031_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_160 ec4604_2031_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_209 ec4604_2031_1_311) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_630 P T m (ec4604_2031_1_482 P T m)

theorem ec4604_2031_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_209 ec4604_2031_1_311) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_652 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec4604_2031_1_157 Bool.false (nat_lit 10000000000) (nat_lit 1) ec4604_2031_1_140)

theorem ec4604_2031_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec4604_2031_1_30 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_273 ec4604_2031_1_260) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_538 P T m (ec4604_2031_1_545 P T m)

theorem ec4604_2031_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_273 ec4604_2031_1_260) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_654 P T m (ec4604_2031_1_96 P).2.1

theorem ec4604_2031_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 10066329587199)) ec4604_2031_1_342) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_342 Bool.false (nat_lit 10066329587199) (ec4604_2031_1_653 P T m)

theorem ec4604_2031_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec4604_2031_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_358 Bool.false (nat_lit 50331647999) (ec4604_2031_1_655 P T m)

theorem ec4604_2031_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_185 P) (ec4604_2031_1_155 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_243 ec4604_2031_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_579 P T m (ec4604_2031_1_511 P T m)

theorem ec4604_2031_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_361 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_362 ec4604_2031_1_361) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_362 ec4604_2031_1_361 Bool.false Bool.false (ec4604_2031_1_657 P T m)

theorem ec4604_2031_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_243 ec4604_2031_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_658 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec4604_2031_1_119 P) (ec4604_2031_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4604_2031_1_48 P)) (ec4604_2031_1_185 P) (ec4604_2031_1_155 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec4604_2031_1_137 P (ec4604_2031_1_145 P)) (ec4604_2031_1_185 P) (ec4604_2031_1_214 P) (ec4604_2031_1_124 P (ec4604_2031_1_145 P) (ec4604_2031_1_149 P) (ec4604_2031_1_167 P) (ec4604_2031_1_214 P) (ec4604_2031_1_122 P) (ec4604_2031_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec4604_2031_1_145 P) (ec4604_2031_1_149 P) ec4604_2031_1_42 (ec4604_2031_1_149 P) (ec4604_2031_1_152 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4604_2031_1_145 P) (ec4604_2031_1_119 P) (ec4604_2031_1_167 P) (ec4604_2031_1_149 P) (ec4604_2031_1_214 P) (ec4604_2031_1_146 P) (ec4604_2031_1_122 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec4604_2031_1_145 P) ec4604_2031_1_42 (ec4604_2031_1_149 P) (ec4604_2031_1_149 P) (ec4604_2031_1_151 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec4604_2031_1_119 P) (nat_lit 100) (ec4604_2031_1_48 P) (ec4604_2031_1_147 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec4604_2031_1_137 P (ec4604_2031_1_48 P)) (ec4604_2031_1_147 P) (ec4604_2031_1_170 P) (ec4604_2031_1_124 P (ec4604_2031_1_48 P) (ec4604_2031_1_149 P) (ec4604_2031_1_108 P) (ec4604_2031_1_170 P) (ec4604_2031_1_122 P) (ec4604_2031_1_58 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec4604_2031_1_48 P) (ec4604_2031_1_149 P) ec4604_2031_1_42 (ec4604_2031_1_149 P) (ec4604_2031_1_152 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4604_2031_1_48 P) (ec4604_2031_1_119 P) (ec4604_2031_1_108 P) (ec4604_2031_1_149 P) (ec4604_2031_1_170 P) (ec4604_2031_1_58 P) (ec4604_2031_1_122 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec4604_2031_1_48 P) ec4604_2031_1_42 (ec4604_2031_1_149 P) (ec4604_2031_1_149 P) (ec4604_2031_1_151 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2031_1_145 P) (ec4604_2031_1_48 P) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2031_1_111 (ec4604_2031_1_48 P) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))

theorem ec4604_2031_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_81 ec4604_2031_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_207 ec4604_2031_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_635 P T m (ec4604_2031_1_486 P T m)

theorem ec4604_2031_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_207 ec4604_2031_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_661 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false ec4604_2031_1_64 ec4604_2031_1_42 ec4604_2031_1_131)

theorem ec4604_2031_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_190 P) ec4604_2031_1_19) (Nat.add ec4604_2031_1_240 ec4604_2031_1_278) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_585 P T m (ec4604_2031_1_515 P T m)

theorem ec4604_2031_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_350) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_350 Bool.false (nat_lit 12799) (ec4604_2031_1_660 P T m)

theorem ec4604_2031_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec4604_2031_1_333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_333 Bool.false (nat_lit 50331647999) (ec4604_2031_1_662 P T m)

theorem ec4604_2031_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T)) (Nat.add ec4604_2031_1_265 ec4604_2031_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_539 P T m (ec4604_2031_1_565 P T m)

theorem ec4604_2031_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_356 ec4604_2031_1_347) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_356 ec4604_2031_1_347 Bool.false Bool.false (ec4604_2031_1_664 P T m)

theorem ec4604_2031_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_339 ec4604_2031_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_339 ec4604_2031_1_327 Bool.false Bool.false (ec4604_2031_1_665 P T m)

theorem ec4604_2031_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2031_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_291 ec4604_2031_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_510 P T m (ec4604_2031_1_605 P T m)

theorem ec4604_2031_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_291 ec4604_2031_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_669 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec4604_2031_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_123 P) (ec4604_2031_1_67 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_264 ec4604_2031_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_544 P T m (ec4604_2031_1_568 P T m)

theorem ec4604_2031_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_264 ec4604_2031_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_671 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec4604_2031_1_107 P) (ec4604_2031_1_46 P) (ec4604_2031_1_169 P))

theorem ec4604_2031_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_236 P T) ec4604_2031_1_16) (Nat.add ec4604_2031_1_256 ec4604_2031_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_562 P T m (ec4604_2031_1_550 P T m)

theorem ec4604_2031_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 10066329587199)) ec4604_2031_1_337) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_337 Bool.false (nat_lit 10066329587199) (ec4604_2031_1_670 P T m)

theorem ec4604_2031_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_336 Bool.false (nat_lit 12799) (ec4604_2031_1_672 P T m)

theorem ec4604_2031_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4604_2031_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_225 ec4604_2031_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_608 P T m (ec4604_2031_1_518 P T m)

theorem ec4604_2031_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_225 ec4604_2031_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_676 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec4604_2031_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_343 ec4604_2031_1_340) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_343 ec4604_2031_1_340 Bool.false Bool.false (ec4604_2031_1_674 P T m)

theorem ec4604_2031_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_344 ec4604_2031_1_326) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_344 ec4604_2031_1_326 Bool.false Bool.false (ec4604_2031_1_675 P T m)

theorem ec4604_2031_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4604_2031_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_220 ec4604_2031_1_293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_631 P T m (ec4604_2031_1_506 P T m)

theorem ec4604_2031_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_220 ec4604_2031_1_293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_680 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec4604_2031_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_377 ec4604_2031_1_376) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_567 P T m (ec4604_2031_1_560 P T m)

theorem ec4604_2031_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_2031_1_44 ec4604_2031_1_17)) (Nat.add ec4604_2031_1_281 ec4604_2031_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_522 P T m (ec4604_2031_1_606 P T m)

theorem ec4604_2031_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_334) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_334 Bool.false (nat_lit 12799) (ec4604_2031_1_677 P T m)

theorem ec4604_2031_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_68 P) (ec4604_2031_1_126 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_359 ec4604_2031_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_647 P T m (ec4604_2031_1_499 P T m)

theorem ec4604_2031_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 393215999499)) ec4604_2031_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_335 Bool.false (nat_lit 393215999499) (ec4604_2031_1_681 P T m)

theorem ec4604_2031_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_19 ec4604_2031_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_215 ec4604_2031_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_625 P T m (ec4604_2031_1_515 P T m)

theorem ec4604_2031_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_215 ec4604_2031_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_687 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec4604_2031_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) ec4604_2031_1_15 ec4604_2031_1_210 → @Eq.{1} Real ec4604_2031_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_2031_1_44 ec4604_2031_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_332 ec4604_2031_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_2031_1_44 ec4604_2031_1_17) ec4604_2031_1_15 ec4604_2031_1_332 ec4604_2031_1_210 (ec4604_2031_1_683 P T m)

theorem ec4604_2031_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_359 ec4604_2031_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_685 P T m ((ec4604_2031_1_141 P).2.2.2.2.2.2.1 ((ec4604_2031_1_138 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_64 (ec4604_2031_1_48 P) ec4604_2031_1_178 (ec4604_2031_1_92 P)) ((ec4604_2031_1_96 P).1 (ec4604_2031_1_450 P))))

theorem ec4604_2031_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_413 ec4604_2031_1_424) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_413 ec4604_2031_1_424 Bool.false Bool.false (ec4604_2031_1_682 P T m)

theorem ec4604_2031_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 100663295833599)) ec4604_2031_1_329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_329 Bool.false (nat_lit 100663295833599) (ec4604_2031_1_688 P T m)

theorem ec4604_2031_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec4604_2031_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_400 Bool.false (nat_lit 50331647999) (ec4604_2031_1_690 P T m)

theorem ec4604_2031_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_123 P) (ec4604_2031_1_98 P T))) (Nat.add ec4604_2031_1_249 ec4604_2031_1_252) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_571 P T m (ec4604_2031_1_566 P T m)

theorem ec4604_2031_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_190 P) ec4604_2031_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_304 ec4604_2031_1_345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_492 P T m (ec4604_2031_1_663 P T m)

theorem ec4604_2031_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_331 ec4604_2031_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_331 ec4604_2031_1_341 Bool.false Bool.false (ec4604_2031_1_692 P T m)

theorem ec4604_2031_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_304 ec4604_2031_1_345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_695 P T m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec4604_2031_1_239 P) (ec4604_2031_1_186 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2031_1_114 (ec4604_2031_1_186 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec4604_2031_1_187 P).1)

theorem ec4604_2031_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_147 P) ec4604_2031_1_63) (Nat.add ec4604_2031_1_284 ec4604_2031_1_208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_513 P T m (ec4604_2031_1_638 P T m)

theorem ec4604_2031_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_163 P T) ec4604_2031_1_247 → @Eq.{1} Real (ec4604_2031_1_163 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_123 P) (ec4604_2031_1_98 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_330 ec4604_2031_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_123 P) (ec4604_2031_1_98 P T)) (ec4604_2031_1_163 P T) ec4604_2031_1_330 ec4604_2031_1_247 (ec4604_2031_1_694 P T m)

theorem ec4604_2031_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_398) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_398 Bool.false (nat_lit 12799) (ec4604_2031_1_697 P T m)

theorem ec4604_2031_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_399 ec4604_2031_1_401) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_399 ec4604_2031_1_401 Bool.false Bool.false (ec4604_2031_1_700 P T m)

theorem ec4604_2031_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_190 P) (ec4604_2031_1_185 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_241 ec4604_2031_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_586 P T m (ec4604_2031_1_577 P T m)

theorem ec4604_2031_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_241 ec4604_2031_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_702 P T m (ec4604_2031_1_187 P).2

theorem ec4604_2031_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_325) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_325 Bool.false (nat_lit 12799) (ec4604_2031_1_703 P T m)

theorem ec4604_2031_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2031_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec4604_2031_1_125) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_261 ec4604_2031_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_561 P T m (ec4604_2031_1_623 P T m)

theorem ec4604_2031_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_261 ec4604_2031_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_705 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2

theorem ec4604_2031_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 49)) ec4604_2031_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_324 Bool.false (nat_lit 49) (ec4604_2031_1_706 P T m)

theorem ec4604_2031_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T)) (Nat.add ec4604_2031_1_233 ec4604_2031_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_599 P T m (ec4604_2031_1_588 P T m)

theorem ec4604_2031_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_163 P T) ec4604_2031_1_20)) (Nat.add ec4604_2031_1_246 ec4604_2031_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_575 P T m (ec4604_2031_1_611 P T m)

theorem ec4604_2031_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_462 P T m) (ec4604_2031_1_205 P T) ec4604_2031_1_313 → @Eq.{1} Real (ec4604_2031_1_205 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_163 P T) ec4604_2031_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_321 ec4604_2031_1_313) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_472 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_163 P T) ec4604_2031_1_20) (ec4604_2031_1_205 P T) ec4604_2031_1_321 ec4604_2031_1_313 (ec4604_2031_1_709 P T m)

theorem ec4604_2031_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2031_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_147 P) ec4604_2031_1_63) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_297 ec4604_2031_1_328) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_504 P T m (ec4604_2031_1_698 P T m)

theorem ec4604_2031_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_297 ec4604_2031_1_328) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_711 P T m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_2031_1_147 P)).2.1 ((ec4604_2031_1_141 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4604_2031_1_8 P)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec4604_2031_1_3 P) ec4604_2031_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1))

theorem ec4604_2031_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 767999)) ec4604_2031_1_395) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_395 Bool.true (nat_lit 767999) (ec4604_2031_1_712 P T m)

theorem ec4604_2031_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_205 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_163 P T) ec4604_2031_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_321 ec4604_2031_1_313) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_710 P T m (ec4604_2031_1_464 P T m ec4604_2031_1_192 (ec4604_2031_1_205 P T) (ec4604_2031_1_457 P T m) (ec4604_2031_1_463 P T m))

theorem ec4604_2031_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_381 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_396 ec4604_2031_1_381) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_396 ec4604_2031_1_381 Bool.true Bool.false (ec4604_2031_1_713 P T m)

theorem ec4604_2031_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_365 ec4604_2031_1_373) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_632 P T m (ec4604_2031_1_590 P T m)

theorem ec4604_2031_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2031_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_226 ec4604_2031_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_612 P T m (ec4604_2031_1_610 P T m)

theorem ec4604_2031_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_226 ec4604_2031_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_717 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

theorem ec4604_2031_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_236 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_196 P) (ec4604_2031_1_98 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_254 ec4604_2031_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_563 P T m (ec4604_2031_1_666 P T m)

theorem ec4604_2031_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 12799)) ec4604_2031_1_319) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_319 Bool.false (nat_lit 12799) (ec4604_2031_1_718 P T m)

theorem ec4604_2031_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4604_2031_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_2031_1_125) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_204 ec4604_2031_1_219) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_644 P T m (ec4604_2031_1_622 P T m)

theorem ec4604_2031_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_204 ec4604_2031_1_219) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_721 P T m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec4604_2031_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 3342335995162)) ec4604_2031_1_316) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_316 Bool.true (nat_lit 3342335995162) (ec4604_2031_1_722 P T m)

theorem ec4604_2031_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_276 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_236 P T) ec4604_2031_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_238 ec4604_2031_1_338) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_594 P T m (ec4604_2031_1_673 P T m)

theorem ec4604_2031_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_163 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_123 P) (ec4604_2031_1_98 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_330 ec4604_2031_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_699 P T m (ec4604_2031_1_573 P T m)

theorem ec4604_2031_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_362 ec4604_2031_1_361) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_659 P T m (ec4604_2031_1_651 P T m)

theorem ec4604_2031_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_411 ec4604_2031_1_412) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_411 ec4604_2031_1_412 Bool.false Bool.false (ec4604_2031_1_726 P T m)

theorem ec4604_2031_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real ec4604_2031_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_2031_1_44 ec4604_2031_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_332 ec4604_2031_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_689 P T m (ec4604_2031_1_620 P T m)

theorem ec4604_2031_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_332 ec4604_2031_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_728 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec4604_2031_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_356 ec4604_2031_1_347) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_667 P T m (ec4604_2031_1_656 P T m)

theorem ec4604_2031_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ (nat_lit 10066329587199)) ec4604_2031_1_383) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m ec4604_2031_1_383 Bool.false (nat_lit 10066329587199) (ec4604_2031_1_729 P T m)

theorem ec4604_2031_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_384 ec4604_2031_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_384 ec4604_2031_1_320 Bool.false Bool.false (ec4604_2031_1_731 P T m)

theorem ec4604_2031_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @Eq.{1} Real (ec4604_2031_1_303 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2031_1_39 m) (ec4604_2031_1_276 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_230 ec4604_2031_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_603 P T m (ec4604_2031_1_708 P T m)

theorem ec4604_2031_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_343 ec4604_2031_1_340) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_678 P T m (ec4604_2031_1_684 P T m)

theorem ec4604_2031_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_331 ec4604_2031_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_696 P T m (ec4604_2031_1_686 P T m)

theorem ec4604_2031_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_406 ec4604_2031_1_409) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_406 ec4604_2031_1_409 Bool.false Bool.false (ec4604_2031_1_735 P T m)

theorem ec4604_2031_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_339 ec4604_2031_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_668 P T m (ec4604_2031_1_704 P T m)

theorem ec4604_2031_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_404 ec4604_2031_1_405) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_404 ec4604_2031_1_405 Bool.false Bool.false (ec4604_2031_1_737 P T m)

theorem ec4604_2031_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_399 ec4604_2031_1_401) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_701 P T m (ec4604_2031_1_693 P T m)

theorem ec4604_2031_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_344 ec4604_2031_1_326) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_679 P T m (ec4604_2031_1_707 P T m)

theorem ec4604_2031_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_217 ec4604_2031_1_317) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_650 P T m (ec4604_2031_1_723 P T m)

theorem ec4604_2031_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_411 ec4604_2031_1_412) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_727 P T m (ec4604_2031_1_716 P T m)

theorem ec4604_2031_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_432 ec4604_2031_1_429) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_432 ec4604_2031_1_429 Bool.false Bool.false (ec4604_2031_1_742 P T m)

theorem ec4604_2031_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_413 ec4604_2031_1_424) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_691 P T m (ec4604_2031_1_739 P T m)

theorem ec4604_2031_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_384 ec4604_2031_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_732 P T m (ec4604_2031_1_720 P T m)

theorem ec4604_2031_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_407 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_410 ec4604_2031_1_407) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_410 ec4604_2031_1_407 Bool.false Bool.false (ec4604_2031_1_745 P T m)

theorem ec4604_2031_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_406 ec4604_2031_1_409) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_736 P T m (ec4604_2031_1_730 P T m)

theorem ec4604_2031_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_404 ec4604_2031_1_405) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_738 P T m (ec4604_2031_1_740 P T m)

theorem ec4604_2031_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_410 ec4604_2031_1_407) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_746 P T m (ec4604_2031_1_734 P T m)

theorem ec4604_2031_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_439 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_430 ec4604_2031_1_439) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_430 ec4604_2031_1_439 Bool.false Bool.false (ec4604_2031_1_749 P T m)

theorem ec4604_2031_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_432 ec4604_2031_1_429) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_743 P T m (ec4604_2031_1_747 P T m)

theorem ec4604_2031_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_430 ec4604_2031_1_439) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_750 P T m (ec4604_2031_1_744 P T m)

theorem ec4604_2031_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) ec4604_2031_1_459 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add ec4604_2031_1_456 ec4604_2031_1_459) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m ec4604_2031_1_456 ec4604_2031_1_459 Bool.false Bool.true (ec4604_2031_1_752 P T m)

theorem ec4604_2031_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_193 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_193 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_229 P T

theorem ec4604_2031_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2031_1_200 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_26 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_418 P T

theorem ec4604_2031_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_301 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_307 P T

theorem ec4604_2031_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2031_1_301 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_306 P T

theorem ec4604_2031_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) ec4604_2031_1_82 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) ec4604_2031_1_116 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) (Nat.add ec4604_2031_1_82 ec4604_2031_1_116) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_318 P T

theorem ec4604_2031_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)) (ec4604_2031_1_159 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_26 ec4604_2031_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_403 P T

theorem ec4604_2031_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_301 P T) (Nat.add ec4604_2031_1_76 ec4604_2031_1_75) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_447 P T

theorem ec4604_2031_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_466 P T m

@[reducible] noncomputable def ec4604_2880_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_50

@[reducible] noncomputable def ec4604_2880_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_50

@[reducible] noncomputable def ec4604_2880_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_64

@[reducible] noncomputable def ec4604_2880_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_64

@[reducible] noncomputable def ec4604_2880_1_80 :
    Nat :=
  ec4604_2880_1_70 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_87 :
    Nat :=
  ec4604_2880_1_67 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_96 :
    Nat :=
  ec4604_2880_1_76 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_100

@[reducible] noncomputable def ec4604_2880_1_130 :
    Nat :=
  ec4604_2880_1_75 ec4604_2880_1_11

@[reducible] noncomputable def ec4604_2880_1_135 :
    Nat :=
  Nat.mul (nat_lit 256) ec4604_2880_1_96

@[reducible] noncomputable def ec4604_2880_1_138 :
    Nat :=
  ec4604_2880_1_76 ec4604_2880_1_11

@[reducible] noncomputable def ec4604_2880_1_150 :
    Nat :=
  ec4604_2880_1_117 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_155 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_87

@[reducible] noncomputable def ec4604_2880_1_162 :
    Nat :=
  ec4604_2880_1_67 ec4604_2880_1_4

@[reducible] noncomputable def ec4604_2880_1_164 :
    Nat :=
  Nat.mul (nat_lit 69) ec4604_2880_1_80

@[reducible] noncomputable def ec4604_2880_1_178 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_138

@[reducible] noncomputable def ec4604_2880_1_179 :
    Nat :=
  ec4604_2880_1_117 ec4604_2880_1_30

@[reducible] noncomputable def ec4604_2880_1_201 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_150

@[reducible] noncomputable def ec4604_2880_1_206 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_2880_1_162

@[reducible] noncomputable def ec4604_2880_1_214 :
    Nat :=
  Nat.mul (nat_lit 594) ec4604_2880_1_130

@[reducible] noncomputable def ec4604_2880_1_221 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec4604_2880_1_155

@[reducible] noncomputable def ec4604_2880_1_228 :
    Nat :=
  ec4604_2880_1_117 ec4604_2880_1_54

@[reducible] noncomputable def ec4604_2880_1_247 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_179

@[reducible] noncomputable def ec4604_2880_1_250 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec4604_2880_1_178

@[reducible] noncomputable def ec4604_2880_1_303 :
    Nat :=
  Nat.add ec4604_2880_1_214 ec4604_2880_1_135

@[reducible] noncomputable def ec4604_2880_1_308 :
    Nat :=
  Nat.add ec4604_2880_1_164 ec4604_2880_1_206

@[reducible] noncomputable def ec4604_2880_1_404 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_393

@[reducible] noncomputable def ec4604_2880_1_415 :
    Nat :=
  ec4604_2880_1_404 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_419 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_19

@[reducible] noncomputable def ec4604_2880_1_425 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4604_2880_1_415

@[reducible] noncomputable def ec4604_2880_1_439 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_57

theorem ec4604_2880_1_445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394

theorem ec4604_2880_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394

theorem ec4604_2880_1_449 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394 ec4604_2880_1_64 ec4604_2880_1_394 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394

@[reducible] noncomputable def ec4604_2880_1_451 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_94

theorem ec4604_2880_1_458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409 ec4604_2880_1_50 ec4604_2880_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409

theorem ec4604_2880_1_459 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409

theorem ec4604_2880_1_463 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409

@[reducible] noncomputable def ec4604_2880_1_473 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_142

@[reducible] noncomputable def ec4604_2880_1_498 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_473

@[reducible] noncomputable def ec4604_2880_1_504 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_194

@[reducible] noncomputable def ec4604_2880_1_509 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_504

@[reducible] noncomputable def ec4604_2880_1_512 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_236

@[reducible] noncomputable def ec4604_2880_1_522 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_261

@[reducible] noncomputable def ec4604_2880_1_539 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_281

@[reducible] noncomputable def ec4604_2880_1_543 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_286

@[reducible] noncomputable def ec4604_2880_1_547 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_539

@[reducible] noncomputable def ec4604_2880_1_551 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_306

@[reducible] noncomputable def ec4604_2880_1_556 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_543

@[reducible] noncomputable def ec4604_2880_1_561 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_551

@[reducible] noncomputable def ec4604_2880_1_570 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_338

@[reducible] noncomputable def ec4604_2880_1_596 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_353

@[reducible] noncomputable def ec4604_2880_1_603 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_364

@[reducible] noncomputable def ec4604_2880_1_612 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_373

@[reducible] noncomputable def ec4604_2880_1_615 :
    Nat :=
  ec4604_2880_1_404 ec4604_2880_1_387

@[reducible] noncomputable def ec4604_2880_1_662 :
    Nat :=
  Nat.add ec4604_2880_1_419 ec4604_2880_1_522

theorem ec4604_2880_1_730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394 ec4604_2880_1_11 ec4604_2880_1_159 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394 ec4604_2880_1_11 ec4604_2880_1_302 ec4604_2880_1_159 ec4604_2880_1_449

theorem ec4604_2880_1_739 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409 ec4604_2880_1_4 ec4604_2880_1_189 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409 ec4604_2880_1_4 ec4604_2880_1_302 ec4604_2880_1_189 ec4604_2880_1_458

theorem ec4604_2880_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_282 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_944 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_282 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_944 P i)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)

theorem ec4604_2880_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_952 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_380 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_952 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_380 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)

theorem ec4604_2880_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_282 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_282 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_944 P i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_944 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_282 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_944 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_282 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_944 P i)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_2880_1_963 P i).2.2.2.2

theorem ec4604_2880_1_970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_952 P i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_952 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_380 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_952 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_380 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_952 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_380 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_2880_1_966 P i).2.2.2.2

theorem ec4604_2880_1_976 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_100 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)

theorem ec4604_2880_1_978 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_100 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)

theorem ec4604_2880_1_980 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_979 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_979 i)

theorem ec4604_2880_1_981 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_979 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_979 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_979 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_979 i)

theorem ec4604_2880_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)

theorem ec4604_2880_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_393 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)

theorem ec4604_2880_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_393 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)

theorem ec4604_2880_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)

theorem ec4604_2880_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2880_1_1027 P i)

theorem ec4604_2880_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_387 (ec4604_2880_1_1015 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_387 (ec4604_2880_1_942 P i) (ec4604_2880_1_1015 P i) (ec4604_2880_1_1030 P i)

theorem ec4604_2880_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_373 (ec4604_2880_1_1011 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_373 (ec4604_2880_1_297 P) (ec4604_2880_1_1011 P i) (ec4604_2880_1_1071 P i)

theorem ec4604_2880_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_364 (ec4604_2880_1_1008 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_364 (ec4604_2880_1_933 P i) (ec4604_2880_1_1008 P i) (ec4604_2880_1_1074 P i)

theorem ec4604_2880_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_353 (ec4604_2880_1_1002 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_353 (ec4604_2880_1_941 P i) (ec4604_2880_1_1002 P i) (ec4604_2880_1_1077 P i)

theorem ec4604_2880_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_338 (ec4604_2880_1_999 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_338 (ec4604_2880_1_372 P) (ec4604_2880_1_999 P i) (ec4604_2880_1_1080 P i)

theorem ec4604_2880_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_318 (ec4604_2880_1_995 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_318 (ec4604_2880_1_944 P i) (ec4604_2880_1_995 P i) (ec4604_2880_1_1083 P i)

theorem ec4604_2880_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_306 (ec4604_2880_1_986 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_306 (ec4604_2880_1_956 P i) (ec4604_2880_1_986 P i) (ec4604_2880_1_1086 P i)

theorem ec4604_2880_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_286 (ec4604_2880_1_974 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_286 (ec4604_2880_1_953 i) (ec4604_2880_1_974 P i) (ec4604_2880_1_1088 P i)

theorem ec4604_2880_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_281 (ec4604_2880_1_960 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_281 (ec4604_2880_1_945 i) (ec4604_2880_1_960 P i) (ec4604_2880_1_1091 P i)

theorem ec4604_2880_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_261 (ec4604_2880_1_779 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_261 (ec4604_2880_1_934 i) (ec4604_2880_1_779 P) (ec4604_2880_1_1093 P i)

theorem ec4604_2880_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)) (ec4604_2880_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_393 ec4604_2880_1_236) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1025 P i ec4604_2880_1_236 (ec4604_2880_1_313 P) (ec4604_2880_1_728 P) (ec4604_2880_1_1095 P i)

theorem ec4604_2880_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_236 (ec4604_2880_1_728 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_236 (ec4604_2880_1_313 P) (ec4604_2880_1_728 P) (ec4604_2880_1_1095 P i)

theorem ec4604_2880_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_194 (ec4604_2880_1_684 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_194 (ec4604_2880_1_77 P) (ec4604_2880_1_684 P) (ec4604_2880_1_1101 P i)

theorem ec4604_2880_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_142 (ec4604_2880_1_646 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_646 P) (ec4604_2880_1_1103 P i)

theorem ec4604_2880_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_94 (ec4604_2880_1_541 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_94 (ec4604_2880_1_295 P) (ec4604_2880_1_541 P) (ec4604_2880_1_1106 P i)

theorem ec4604_2880_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_57 (ec4604_2880_1_424 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_57 ec4604_2880_1_113 (ec4604_2880_1_424 P) (ec4604_2880_1_1108 P i)

theorem ec4604_2880_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) ec4604_2880_1_19 ec4604_2880_1_190 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1022 P i ec4604_2880_1_19 (ec4604_2880_1_321 P) ec4604_2880_1_190 (ec4604_2880_1_1112 P i)

theorem ec4604_2880_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_393 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1025 P i (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 174224571863520106484209205166961745461344)) (ec4604_2880_1_1114 P i)

theorem ec4604_2880_1_1117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2880_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_393 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1026 P i (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 174224571863520106484209205166961745461344)) (ec4604_2880_1_1114 P i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_StackRemainderBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price bound for the stacked transport errors

The split condition gives horizontal and vertical rank bounds. The rectangle
lemma converts these into a price bound on the high-discrepancy terms. The
numerical estimates are from `OAI.NumberTheory.ABC.Cost.TailResult`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log exp)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

abbrev errorStack :=
  tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

theorem horizontal_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (hcut (errorStack r)).rank ≤
      exp (adjust P.σ + (log (card d.DN) + log (card (Fin P.σ.n → r.B)))) := by
  have hlabels : card (Fin P.σ.N) * exp (thresh P.σ * (-P.σ.kappa * P.σ.B)) ≤
      exp (thresh P.σ * (-P.σ.lam * P.σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin P.σ.N) : ℝ) ≤ exp (labelCost P.σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels P.σ)
  have hlam : -P.σ.lam * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.lam_pos.le) P.σ.B_pos.le
  have hkappa : -P.σ.kappa * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.kappa_pos.le) P.σ.B_pos.le
  have hthresh : 2 * thresh P.σ ≤ P.σ.beta * P.σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail P.σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [errorStack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

theorem vertical_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (vcut (errorStack r)).rank ≤ exp (vertical P.σ) := by
  unfold errorStack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

theorem aspect_multi :
    log (card (Fin P.σ.n → r.V)) ≤ P.σ.n * P.σ.S ^ 5 + log (card (Fin P.σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- Price of the stack of high-discrepancy terms, before restoring
masks and probes. -/
theorem tail_bound (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom P.σ.scene.A _).prod
        ((Layout.atom P.σ.scene.L _).prod
          ((Layout.atom P.σ.scene.M _).prod (.atom P.σ.scene.T _))))
      (tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist P.σ.scene.L P.σ.scene.M * log (card d.DN) +
        dist P.σ.scene.A P.σ.scene.T * log (card (Fin P.σ.n → r.B)) - P.σ.n * P.σ.S ^ 180) := by
  have ht : 0 ≤ P.σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg P.σ.S_pos.le _)
  have hN : P.σ.N ≤ exp (labelCost P.σ) := Real.le_exp_of_log_le P.σ.log_N_le
  exact (R.cheap_rectangle P.σ.scene ht mid hw hn
    (horizontal_rank r hN) (vertical_rank r hN)).mono
    (budget P.σ _ (aspect_multi r))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_DecoderTest
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder as a test

Postcompose the stage decoder by the target probe; at the target
this restores the probe. This gives us the robust identities to
express the test errors by the tail (`Restore.test_error`). Then
the same restriction and price calculation as before gives the test
with cheap errors.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost Restore OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Transport (red)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

/-- General error bound with input probes S decoding to probes Q. -/
lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n)
    {S Q : Fin P.σ.N → Unit → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.Index → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => red p (d.R i t)) S U)
    (hU' : IsStack d.minus d.plus (fun i t => red p (d.R i t)) Q U')
    (D : d.PlusN → Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust P.σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (S i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin P.σ.n → r.B) (ZMod p)))
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  have hβ : 0 ≤ P.σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := r.tail_bound R mid hw hn
  have ht1 := R.tmul' ht (R.wire P.σ.scene.A P.σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire P.σ.scene.M P.σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire P.σ.scene.M P.σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, referencePrice, StackBound.benchmark, StackBound.fee]
  exact le_of_eq (by abel)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_StackBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- reuse numerical loss, balanced_pi, etc.



/-!
# Stack bounds

The helper stack needs only the upper bound; some or even all of its blocks
might a priori vanish. For the target stack we obtain the lower bound as in
the many-target obstruction. The decoded identity for a single residue gives
full column rank of the first probe.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost StackBound OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

local notation "up" => Int.castRingHom K

variable [CharZero K]

lemma probe_inv (hd : d.Decodable) :
    HasLeftInv ((d.probe P.star false).map up) := by
  obtain ⟨_, hf⟩ := hd
  obtain ⟨p, hp, r, -⟩ := hf.exists
  -- Decode at target on packet sections, no errors.
  obtain ⟨m⟩ := (inferInstance : Nonempty d.PlusN)
  obtain ⟨D, hD⟩ := r.decode m
  have hsmall : ((∅ : Finset (Fin P.σ.n)).card : ℝ) ≤ P.σ.beta * P.σ.n := by
    simpa using mul_nonneg P.σ.beta_pos.le (Nat.cast_nonneg P.σ.n)
  have h := (hD P.star (fun j => r.Fplus P.star j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  obtain ⟨_, hinv⟩ := leftInverse_of_kronecker h
  -- Lift full rank from residue.
  exact drop_dec (leftInverse_detect
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Int.cast_injective hinv)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end


