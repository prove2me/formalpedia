-- Prove2me | Definitions.hex_2e.hex_84.Def_OAIQ844VE082
-- name    : OAIQ844VE082
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:23:23.820488+00:00
-- url     : https://prove2.me/theorems/2e846999-649d-51a0-8720-cd20107a111c
-- title:
--   Definitions bundle OAIQ844VE082 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 622 declarations of OpenAI's Lean: 620 definitions and 2 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_100`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_102`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_103`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_104`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_105`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_106`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_107`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_110`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_111`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_112`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_113`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_114`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_116`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_117`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_118`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_119`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_121`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_122`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_123`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_124`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_126`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_129`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_135`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_137`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_138`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_140`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_144`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_145`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_146`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_147`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_149`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_151`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_153`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_157`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_158`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_159`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_165`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_167`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_168`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_169` and 580 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ModelContact_ReductionTest`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ModelContact/ReductionTest.lean), [`Transcendence_Eff_AlgOps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/AlgOps.lean), [`Transcendence_Eff_DataOps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/DataOps.lean), [`Transcendence_Eff_Search`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Search.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE044`, `OAIQ844VE054` and `OAIQ844VE055` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE106`, `OAIQ844VE108`, `OAIQ844VE109` and `OAIQ844VE123`; the proofs of `OAI.NumberTheory.Transcendence.Effective.can_enum_cover_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_sigma_index_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enumerate_s844` and `OAI.NumberTheory.Transcendence.Effective.splitOn_nat_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_1b.hex_f5.Def_OAIQ844VE044
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054
import Definitions.hex_77.hex_d2.Def_OAIQ844VE055

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_DataOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic


end Tactic

/-! ### Option -/

/-! ### Sum -/

universe z

/-! ### More recursors -/

/-! ### Natural numbers -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_nat_eq : Can (decEqE ℕ) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here))
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))))) (@OAI.NumberTheory.Transcendence.Effective.decEqE Nat OAI.NumberTheory.Transcendence.Effective.repNat) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop
    (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun
    (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))))) (@OAI.NumberTheory.Transcendence.Effective.decEqE Nat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun
    (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE
    (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) (@Eq Nat x)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat y)
    (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq Nat x y)) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat y)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))
    (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq Nat x y)) (@Eq.mpr (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun
    (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq Nat x y))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE
    (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y) (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x)))) (@id (@Eq Prop (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop
    (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun
    (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq Nat x y))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat
    (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y)
    (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x))))) (@congrArg Prop Prop (@Eq Nat x y) (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y) (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x)) (fun (_a : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun
    (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp _a)) (@propext (@Eq Nat x y) (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y)
    (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x)) (@le_antisymm_iff Nat Nat.instPartialOrder x y)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun
    (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y) (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y) (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop
    (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y)) (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun
    (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) (And (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) OAI.NumberTheory.Transcendence.Effective.eff_and (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) x y)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat
    (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat y) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LE.le Nat instLENat x y)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (y : Nat) ↦ @LE.le Nat instLENat x y) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) x) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) algorithm)) y) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat y) algorithm_1)) (@LE.le Nat (@Preorder.toLE Nat (@PartialOrder.toPreorder Nat Nat.instPartialOrder)) y x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LE.le Nat instLENat y x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat y) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (y_1 : Nat) ↦ @LE.le Nat instLENat y y_1) (@OAI.NumberTheory.Transcendence.Effective.Can.solves
    (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le Nat instLENat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_le (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) y) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat y) algorithm_1) x) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) algorithm))))))))

/-! ### Fin -/

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)


/-! ### Logic -/

/-! ### Dovetailing for natural numbers -/


/-! ### Parallel cases -/

/-! ### Effective enumeration -/


/-! ### Composing enumerations -/

@[reducible] noncomputable def ec10460_18304_1_21 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec10460_18304_1_8 OAI.NumberTheory.Transcendence.Effective.can_nat_eq

@[reducible] noncomputable def ec10460_18304_1_22 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} Nat Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec10460_18304_1_24 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_25 :
    Nat → Nat :=
  Nat.pair ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_27 :
    Nat → Nat :=
  Nat.pair ec10460_18304_1_18

@[reducible] noncomputable def ec10460_18304_1_28 :
    Nat → Prop :=
  @Eq.{1} Nat ec10460_18304_1_18

@[reducible] noncomputable def ec10460_18304_1_29 :
    Nat → Prop :=
  @Eq.{1} Nat ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_31 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prop → Prop) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Prop (fun (y : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec10460_18304_1_32 :
    Nat → Prod.{0, 0} Nat Nat :=
  ec10460_18304_1_6 ec10460_18304_1_18

@[reducible] noncomputable def ec10460_18304_1_33 :
    Nat → Prod.{0, 0} Nat Nat :=
  ec10460_18304_1_6 ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_34 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec10460_18304_1_3 ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_35 :
    Prod.{0, 0} Nat Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} Nat Nat) ec10460_18304_1_22

@[reducible] noncomputable def ec10460_18304_1_36 :
    (Nat → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp)

@[reducible] noncomputable def ec10460_18304_1_37 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Prod.{0, 0} Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (n : Nat) ↦ Prod.{0, 0} Nat Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec10460_18304_1_22) Nat.unpair

@[reducible] noncomputable def ec10460_18304_1_41 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 2} (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 2} (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{u + 1} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{v + 1} β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate.{max (v + 1) (u + 1)} (Sum.{u, v} α β) (@OAI.NumberTheory.Transcendence.Effective.repSum.{u, v} α β inst inst_1)))

@[reducible] noncomputable def ec10460_18304_1_42 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 2} (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 2} (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (u + 1) (v + 1)} (β → Sum.{u, v} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{v + 1, max u v} β (fun (val : β) ↦ Sum.{u, v} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{u, v} α β inst inst_1) (@Sum.inr.{u, v} α β)

@[reducible] noncomputable def ec10460_18304_1_43 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 2} (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 2} (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (u + 1) (v + 1)} (α → Sum.{u, v} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, max u v} α (fun (val : α) ↦ Sum.{u, v} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{u, v} α β inst inst_1) (@Sum.inl.{u, v} α β)

@[reducible] noncomputable def ec10460_18304_1_46 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Prod.{0, 0} α β) (fun (self : Prod.{0, 0} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) fun (x : Prod.{0, 0} α β) ↦ inst_1) (@Prod.snd.{0, 0} α β)

@[reducible] noncomputable def ec10460_18304_1_47 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Prod.{0, 0} α β) (fun (self : Prod.{0, 0} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) fun (x : Prod.{0, 0} α β) ↦ inst) (@Prod.fst.{0, 0} α β)

@[reducible] noncomputable def ec10460_18304_1_52 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec10460_18304_1_9 p) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite.{1} α p inst_1 x y)

@[reducible] noncomputable def ec10460_18304_1_53 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec10460_18304_1_52 OAI.NumberTheory.Transcendence.Effective.can_ite.{0}

@[reducible] noncomputable def ec10460_18304_1_73 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{u + 1} α h

@[reducible] noncomputable def ec10460_18304_1_74 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ @Sum.inl.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_76 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{v + 1} β h

@[reducible] noncomputable def ec10460_18304_1_78 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ @Sum.inr.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_80 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} α h

@[reducible] noncomputable def ec10460_18304_1_81 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{v + 1} β h

@[reducible] noncomputable def ec10460_18304_1_85 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ @Eq.{max (u + 1) (v + 1)} (Sum.{u, v} α β)

@[reducible] noncomputable def ec10460_18304_1_88 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (v + 1) (u + 1)} (Sum.{u, v} α β)

@[reducible] noncomputable def ec10460_18304_1_89 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ @Exists.{max (v + 1) (u + 1)} (Sum.{u, v} α β)

@[reducible] noncomputable def ec10460_18304_1_90 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ERep.{max (v + 1) (u + 1)} (Sum.{u, v} α β) :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_92 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{max (v + 1) (u + 1)} (Sum.{u, v} α β) (ec10460_18304_1_90.{u, v} α β h h_1)

@[reducible] noncomputable def ec10460_18304_1_93 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max u v) + 1} (Sum.{u, v} α β) (ec10460_18304_1_90.{u, v} α β h h_1)

@[reducible] noncomputable def ec10460_18304_1_94 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (v + 1) (u + 1)} (Sum.{u, v} α β) (ec10460_18304_1_90.{u, v} α β h h_1)

@[reducible] noncomputable def ec10460_18304_1_96 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_73.{u} α h

@[reducible] noncomputable def ec10460_18304_1_97 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_81.{v} β h

@[reducible] noncomputable def ec10460_18304_1_99 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_88.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_100 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_89.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_102 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_85.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_103 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_80.{u} α h

@[reducible] noncomputable def ec10460_18304_1_104 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_76.{v} β h

@[reducible] noncomputable def ec10460_18304_1_105 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec10460_18304_1_106 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_74.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_107 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_78.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_110 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec10460_18304_1_105 token)

@[reducible] noncomputable def ec10460_18304_1_111 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_94.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_112 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_92.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_113 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_93.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_114 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_100.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_116 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_106.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_117 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_104.{v} β h

@[reducible] noncomputable def ec10460_18304_1_118 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_102.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_119 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_96.{u} α h

@[reducible] noncomputable def ec10460_18304_1_121 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_103.{u} α h

@[reducible] noncomputable def ec10460_18304_1_122 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_110 token token_1

@[reducible] noncomputable def ec10460_18304_1_123 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_107.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_124 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_97.{v} β h

@[reducible] noncomputable def ec10460_18304_1_126 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_99.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_129 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec10460_18304_1_122 token token_1)

@[reducible] noncomputable def ec10460_18304_1_135 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec10460_18304_1_122 token token_1)

@[reducible] noncomputable def ec10460_18304_1_137 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_113.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_138 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_112.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_140 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_111.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_144 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_116.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_145 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_124.{v} β h

@[reducible] noncomputable def ec10460_18304_1_146 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_121.{u} α h

@[reducible] noncomputable def ec10460_18304_1_147 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_129 token token_1

@[reducible] noncomputable def ec10460_18304_1_149 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_118.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_151 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_123.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_153 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_122 token token_1

@[reducible] noncomputable def ec10460_18304_1_157 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_114.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_158 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_117.{v} β h

@[reducible] noncomputable def ec10460_18304_1_159 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_126.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_165 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_135 token token_1

@[reducible] noncomputable def ec10460_18304_1_167 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_138.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_168 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_137.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_169 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_140.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_170 :
    (α : Type u) → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (r : Nat → α → Prop) ↦ ec10460_18304_1_36 fun (n : Nat) ↦ @Exists.{u + 1} α fun (x : α) ↦ r n x

@[reducible] noncomputable def ec10460_18304_1_171 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_2 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (r n x) fun (x_1 : r n x) ↦ ec10460_18304_1_146.{u} α h x

@[reducible] noncomputable def ec10460_18304_1_172 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eBoth (ec10460_18304_1_170.{u} α r) (ec10460_18304_1_171.{u} α h r)

@[reducible] noncomputable def ec10460_18304_1_174 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_158.{v} β h

@[reducible] noncomputable def ec10460_18304_1_178 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_149.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_179 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_145.{v} β h

@[reducible] noncomputable def ec10460_18304_1_183 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_159.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_184 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_147 token token_1

@[reducible] noncomputable def ec10460_18304_1_185 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_144.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_186 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_165 token token_1

@[reducible] noncomputable def ec10460_18304_1_187 :
    (α : Type u) → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (r : Nat → α → Prop) ↦ ec10460_18304_1_170.{u} α r

@[reducible] noncomputable def ec10460_18304_1_188 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_146.{u} α h

@[reducible] noncomputable def ec10460_18304_1_193 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_151.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_196 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_157.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_197 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_153 token token_1

@[reducible] noncomputable def ec10460_18304_1_198 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_171.{u} α h r

@[reducible] noncomputable def ec10460_18304_1_199 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_172.{u} α h r

@[reducible] noncomputable def ec10460_18304_1_200 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_168.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_201 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_167.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_202 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_169.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_204 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_184 token token_1

@[reducible] noncomputable def ec10460_18304_1_205 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_188.{u} α h

@[reducible] noncomputable def ec10460_18304_1_206 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_186 token token_1

@[reducible] noncomputable def ec10460_18304_1_207 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_174.{v} β h

@[reducible] noncomputable def ec10460_18304_1_208 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_197 token token_1

@[reducible] noncomputable def ec10460_18304_1_209 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_183.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_211 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_196.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_214 :
    (α : Type u) → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (r : Nat → α → Prop) ↦ ec10460_18304_1_187.{u} α r

@[reducible] noncomputable def ec10460_18304_1_219 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_178.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_223 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_193.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_224 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_185.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_226 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_198.{u} α h r

@[reducible] noncomputable def ec10460_18304_1_227 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_199.{u} α h r

@[reducible] noncomputable def ec10460_18304_1_228 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_202.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_229 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_200.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_230 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_201.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_232 :
    (β : Type v) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (s : Nat → β → Prop) ↦ ec10460_18304_1_36 fun (n : Nat) ↦ @Exists.{v + 1} β fun (x : β) ↦ s n x

@[reducible] noncomputable def ec10460_18304_1_233 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (s : Nat → β → Prop) ↦ ec10460_18304_1_2 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{v + 1} β fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (s n x) fun (x_1 : s n x) ↦ ec10460_18304_1_207.{v} β h x

@[reducible] noncomputable def ec10460_18304_1_234 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (s : Nat → β → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eBoth (ec10460_18304_1_232.{v} β s) (ec10460_18304_1_233.{v} β h s)

@[reducible] noncomputable def ec10460_18304_1_236 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) (z : Sum.{u, v} α β) ↦ @ite.{1} Prop (@Eq.{1} Nat (ec10460_18304_1_0 (Nat.unpair n)) ec10460_18304_1_19) (instDecidableEqNat (ec10460_18304_1_0 (Nat.unpair n)) ec10460_18304_1_19) (@Exists.{u + 1} α fun (x : α) ↦ And (r (ec10460_18304_1_4 (Nat.unpair n)) x) (ec10460_18304_1_219.{u, v} α β z (ec10460_18304_1_224.{u, v} α β x))) (@Exists.{v + 1} β fun (y : β) ↦ And (s (ec10460_18304_1_4 (Nat.unpair n)) y) (ec10460_18304_1_219.{u, v} α β z (ec10460_18304_1_223.{u, v} α β y)))

@[reducible] noncomputable def ec10460_18304_1_237 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_36 fun (n : Nat) ↦ ec10460_18304_1_211.{u, v} α β fun (x : Sum.{u, v} α β) ↦ ec10460_18304_1_236.{u, v} α β r s n x

@[reducible] noncomputable def ec10460_18304_1_238 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_2 fun (n : Nat) ↦ ec10460_18304_1_209.{u, v} α β fun (x : Sum.{u, v} α β) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (ec10460_18304_1_236.{u, v} α β r s n x) fun (x_1 : ec10460_18304_1_236.{u, v} α β r s n x) ↦ ec10460_18304_1_228.{u, v} α β h h_1 x

@[reducible] noncomputable def ec10460_18304_1_239 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eBoth (ec10460_18304_1_237.{u, v} α β r s) (ec10460_18304_1_238.{u, v} α β h h_1 r s)

@[reducible] noncomputable def ec10460_18304_1_240 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : Sum.{u, v} α β), @Exists.{1} Nat fun (n : Nat) ↦ ec10460_18304_1_236.{u, v} α β r s n x) (ec10460_18304_1_239.{u, v} α β h h_1 r s)

@[reducible] noncomputable def ec10460_18304_1_241 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_211.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_243 :
    (α : Type u) → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (r : Nat → α → Prop) ↦ ec10460_18304_1_214.{u} α r

@[reducible] noncomputable def ec10460_18304_1_244 :
    (β : Type v) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (s : Nat → β → Prop) ↦ ec10460_18304_1_232.{v} β s

@[reducible] noncomputable def ec10460_18304_1_247 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_208 token token_1

@[reducible] noncomputable def ec10460_18304_1_248 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_205.{u} α h

@[reducible] noncomputable def ec10460_18304_1_251 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_209.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_253 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_224.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_254 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_206 token token_1

@[reducible] noncomputable def ec10460_18304_1_255 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_219.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_260 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_207.{v} β h

@[reducible] noncomputable def ec10460_18304_1_261 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_223.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_263 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (s : Nat → β → Prop) ↦ ec10460_18304_1_233.{v} β h s

@[reducible] noncomputable def ec10460_18304_1_264 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (s : Nat → β → Prop) ↦ ec10460_18304_1_234.{v} β h s

@[reducible] noncomputable def ec10460_18304_1_265 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_226.{u} α h r

@[reducible] noncomputable def ec10460_18304_1_266 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → (Nat → α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (r : Nat → α → Prop) ↦ ec10460_18304_1_227.{u} α h r

@[reducible] noncomputable def ec10460_18304_1_267 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_229.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_268 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_236.{u, v} α β r s

@[reducible] noncomputable def ec10460_18304_1_269 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_237.{u, v} α β r s

@[reducible] noncomputable def ec10460_18304_1_270 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_228.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_272 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_239.{u, v} α β h h_1 r s

@[reducible] noncomputable def ec10460_18304_1_273 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_240.{u, v} α β h h_1 r s

@[reducible] noncomputable def ec10460_18304_1_275 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → (Nat → α → Prop) → (Nat → β → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (r : Nat → α → Prop) (s : Nat → β → Prop) ↦ ec10460_18304_1_238.{u, v} α β h h_1 r s

@[reducible] noncomputable def ec10460_18304_1_276 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_254 token token_1

@[reducible] noncomputable def ec10460_18304_1_277 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_255.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_278 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec10460_18304_1_4 (Nat.unpair n)

@[reducible] noncomputable def ec10460_18304_1_280 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_253.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_281 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_35 (Nat.unpair n)

@[reducible] noncomputable def ec10460_18304_1_283 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec10460_18304_1_0 (Nat.unpair n)

@[reducible] noncomputable def ec10460_18304_1_284 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_241.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_285 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_261.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_286 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ r (ec10460_18304_1_278 n)

@[reducible] noncomputable def ec10460_18304_1_287 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ s (ec10460_18304_1_278 n)

@[reducible] noncomputable def ec10460_18304_1_288 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_3 (ec10460_18304_1_278 n)

@[reducible] noncomputable def ec10460_18304_1_289 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_3 (ec10460_18304_1_283 n)

@[reducible] noncomputable def ec10460_18304_1_290 :
    (n : Nat) → Decidable (@Eq.{1} Nat (ec10460_18304_1_283 n) ec10460_18304_1_19) :=
  fun (n : Nat) ↦ instDecidableEqNat (ec10460_18304_1_283 n) ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_291 :
    Nat → Nat → Prop :=
  fun (n : Nat) ↦ @Eq.{1} Nat (ec10460_18304_1_283 n)

@[reducible] noncomputable def ec10460_18304_1_292 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) (x : α) ↦ ec10460_18304_1_286.{u} α r n x

@[reducible] noncomputable def ec10460_18304_1_293 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) (y : β) ↦ ec10460_18304_1_287.{v} β s n y

@[reducible] noncomputable def ec10460_18304_1_297 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_9 (ec10460_18304_1_291 n ec10460_18304_1_19)

@[reducible] noncomputable def ec10460_18304_1_298 :
    (α : Type u) → (Nat → α → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_9 (@Exists.{u + 1} α (ec10460_18304_1_292.{u} α r n))

@[reducible] noncomputable def ec10460_18304_1_299 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ Or (@Exists.{u + 1} α (ec10460_18304_1_292.{u} α r n))

@[reducible] noncomputable def ec10460_18304_1_300 :
    (β : Type v) → (Nat → β → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_9 (@Exists.{v + 1} β (ec10460_18304_1_293.{v} β s n))

@[reducible] noncomputable def ec10460_18304_1_301 :
    (β : Type v) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ @Eq.{1} Prop (@Exists.{v + 1} β (ec10460_18304_1_293.{v} β s n))

@[reducible] noncomputable def ec10460_18304_1_302 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) (x : Sum.{u, v} α β) ↦ ec10460_18304_1_268.{u, v} α β r s n x

@[reducible] noncomputable def ec10460_18304_1_303 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ @Eq.{1} Prop (@Exists.{u + 1} α (ec10460_18304_1_292.{u} α r n))

@[reducible] noncomputable def ec10460_18304_1_307 :
    Nat → Prop → Prop → Prop :=
  fun (n : Nat) ↦ @ite.{1} Prop (ec10460_18304_1_291 n ec10460_18304_1_19) (ec10460_18304_1_290 n)

@[reducible] noncomputable def ec10460_18304_1_308 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_9 (ec10460_18304_1_284.{u, v} α β (ec10460_18304_1_302.{u, v} α β r s n))

@[reducible] noncomputable def ec10460_18304_1_311 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (x : Sum.{u, v} α β) ↦ @Exists.{v + 1} β fun (y : β) ↦ And (ec10460_18304_1_287.{v} β s n y) (ec10460_18304_1_277.{u, v} α β x (ec10460_18304_1_285.{u, v} α β y))

@[reducible] noncomputable def ec10460_18304_1_312 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (x : Sum.{u, v} α β) ↦ @Exists.{u + 1} α fun (x_1 : α) ↦ And (ec10460_18304_1_286.{u} α r n x_1) (ec10460_18304_1_277.{u, v} α β x (ec10460_18304_1_280.{u, v} α β x_1))

@[reducible] noncomputable def ec10460_18304_1_313 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (x : β) ↦ @Exists.{v + 1} β fun (y : β) ↦ And (ec10460_18304_1_287.{v} β s n y) (ec10460_18304_1_277.{u, v} α β (ec10460_18304_1_285.{u, v} α β x) (ec10460_18304_1_285.{u, v} α β y))

@[reducible] noncomputable def ec10460_18304_1_314 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (x : α) ↦ @Exists.{v + 1} β fun (y : β) ↦ And (ec10460_18304_1_287.{v} β s n y) (ec10460_18304_1_277.{u, v} α β (ec10460_18304_1_280.{u, v} α β x) (ec10460_18304_1_285.{u, v} α β y))

@[reducible] noncomputable def ec10460_18304_1_315 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (x : α) ↦ @Exists.{u + 1} α fun (x_1 : α) ↦ And (ec10460_18304_1_286.{u} α r n x_1) (ec10460_18304_1_277.{u, v} α β (ec10460_18304_1_280.{u, v} α β x) (ec10460_18304_1_280.{u, v} α β x_1))

@[reducible] noncomputable def ec10460_18304_1_316 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_307 n (@Exists.{u + 1} α (ec10460_18304_1_292.{u} α r n))

@[reducible] noncomputable def ec10460_18304_1_317 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (x : β) ↦ @Exists.{u + 1} α fun (x_1 : α) ↦ And (ec10460_18304_1_286.{u} α r n x_1) (ec10460_18304_1_277.{u, v} α β (ec10460_18304_1_285.{u, v} α β x) (ec10460_18304_1_280.{u, v} α β x_1))

@[reducible] noncomputable def ec10460_18304_1_318 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ Or (@Exists.{u + 1} α (ec10460_18304_1_314.{u, v} α β s n))

@[reducible] noncomputable def ec10460_18304_1_319 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ Or (@Exists.{u + 1} α (ec10460_18304_1_315.{u, v} α β r n))

@[reducible] noncomputable def ec10460_18304_1_320 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_9 (ec10460_18304_1_316.{u} α r n (@Exists.{v + 1} β (ec10460_18304_1_293.{v} β s n)))

@[reducible] noncomputable def ec10460_18304_1_322 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) ↦ @Eq.{1} Prop (ec10460_18304_1_316.{u} α r n (@Exists.{v + 1} β (ec10460_18304_1_293.{v} β s n)))

@[reducible] noncomputable def ec10460_18304_1_327 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_285.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_329 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_277.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_331 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_280.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_332 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_284.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_333 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_287.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_334 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_293.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_335 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_292.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_336 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_299.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_337 :
    (β : Type v) → (Nat → β → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_300.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_338 :
    (β : Type v) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_301.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_339 :
    (α : Type u) → (Nat → α → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_298.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_340 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_276 token token_1 token_2

@[reducible] noncomputable def ec10460_18304_1_341 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_316.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_342 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_303.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_344 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_286.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_345 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_311.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_346 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_318.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_347 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_315.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_348 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_317.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_350 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_319.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_352 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_312.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_353 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_314.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_355 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_313.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_363 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_320.{u, v} α β r s n

@[reducible] noncomputable def ec10460_18304_1_366 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_327.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_367 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_329.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_368 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_331.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_369 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_332.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_370 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_344.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_371 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_342.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_372 :
    (α : Type u) → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_336.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_373 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_335.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_374 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_352.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_375 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_350.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_376 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_347.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_377 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_348.{u, v} α β r n

@[reducible] noncomputable def ec10460_18304_1_380 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (x : Sum.{u, v} α β) ↦ ec10460_18304_1_367.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_381 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_368.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_382 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_370.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_383 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) (a x : α) ↦ And (ec10460_18304_1_382.{u} α r n x) (@Eq.{u + 1} α a x)

@[reducible] noncomputable def ec10460_18304_1_384 :
    (α : Type u) → Type v → (Nat → α → Prop) → Nat → α → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (a x : α) ↦ And (ec10460_18304_1_382.{u} α r n x) (ec10460_18304_1_367.{u, v} α β (ec10460_18304_1_381.{u, v} α β a) (ec10460_18304_1_381.{u, v} α β x))

@[reducible] noncomputable def ec10460_18304_1_385 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_381.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_386 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_368.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_387 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (b : β) ↦ ec10460_18304_1_366.{u, v} α β b

@[reducible] noncomputable def ec10460_18304_1_388 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → β → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (b : β) (x : α) ↦ And (ec10460_18304_1_370.{u} α r n x) (ec10460_18304_1_367.{u, v} α β (ec10460_18304_1_387.{u, v} α β b) (ec10460_18304_1_386.{u, v} α β x))

@[reducible] noncomputable def ec10460_18304_1_389 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (x : α) ↦ ec10460_18304_1_386.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_390 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (b : β) ↦ ec10460_18304_1_387.{u, v} α β b

@[reducible] noncomputable def ec10460_18304_1_391 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) (x : α) ↦ And (ec10460_18304_1_370.{u} α r n x)

@[reducible] noncomputable def ec10460_18304_1_392 :
    (α : Type u) → (β : Type v) → (Sum.{u, v} α β → Prop) → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_332.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_393 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_329.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_394 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_327.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_395 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_331.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_397 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_334.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_398 :
    (β : Type v) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_338.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_399 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_333.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_400 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → Prop → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_346.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_401 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_353.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_402 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_355.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_403 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_345.{u, v} α β s n

@[reducible] noncomputable def ec10460_18304_1_405 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (x : Sum.{u, v} α β) ↦ ec10460_18304_1_393.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_406 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_394.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_407 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (a : α) ↦ ec10460_18304_1_395.{u, v} α β a

@[reducible] noncomputable def ec10460_18304_1_408 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → α → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (a : α) (x : β) ↦ And (ec10460_18304_1_399.{v} β s n x) (ec10460_18304_1_393.{u, v} α β (ec10460_18304_1_407.{u, v} α β a) (ec10460_18304_1_406.{u, v} α β x))

@[reducible] noncomputable def ec10460_18304_1_409 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (y : β) ↦ ec10460_18304_1_406.{u, v} α β y

@[reducible] noncomputable def ec10460_18304_1_410 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (a : α) ↦ ec10460_18304_1_407.{u, v} α β a

@[reducible] noncomputable def ec10460_18304_1_411 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) (y : β) ↦ And (ec10460_18304_1_399.{v} β s n y)

@[reducible] noncomputable def ec10460_18304_1_412 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_394.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_413 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_399.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_414 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) (b x : β) ↦ And (ec10460_18304_1_413.{v} β s n x) (@Eq.{v + 1} β b x)

@[reducible] noncomputable def ec10460_18304_1_415 :
    Type u → (β : Type v) → (Nat → β → Prop) → Nat → β → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (b x : β) ↦ And (ec10460_18304_1_413.{v} β s n x) (ec10460_18304_1_393.{u, v} α β (ec10460_18304_1_412.{u, v} α β b) (ec10460_18304_1_412.{u, v} α β x))

@[reducible] noncomputable def ec10460_18304_1_416 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_412.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_417 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_261.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_418 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_248.{u} α h

@[reducible] noncomputable def ec10460_18304_1_419 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_260.{v} β h

@[reducible] noncomputable def ec10460_18304_1_420 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_255.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_422 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_253.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_423 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_254 token token_1

@[reducible] noncomputable def ec10460_18304_1_424 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec10460_18304_1_0 (Nat.unpair n)

@[reducible] noncomputable def ec10460_18304_1_425 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_35 (Nat.unpair n)

@[reducible] noncomputable def ec10460_18304_1_426 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec10460_18304_1_4 (Nat.unpair n)

@[reducible] noncomputable def ec10460_18304_1_427 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_3 (ec10460_18304_1_426 n)

@[reducible] noncomputable def ec10460_18304_1_428 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_3 (ec10460_18304_1_424 n)

@[reducible] noncomputable def ec10460_18304_1_429 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ s (ec10460_18304_1_426 n)

@[reducible] noncomputable def ec10460_18304_1_430 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ r (ec10460_18304_1_426 n)

@[reducible] noncomputable def ec10460_18304_1_431 :
    Nat → Nat → Prop :=
  fun (n : Nat) ↦ @Eq.{1} Nat (ec10460_18304_1_424 n)

@[reducible] noncomputable def ec10460_18304_1_432 :
    (n : Nat) → Decidable (@Eq.{1} Nat (ec10460_18304_1_424 n) ec10460_18304_1_19) :=
  fun (n : Nat) ↦ instDecidableEqNat (ec10460_18304_1_424 n) ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_433 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_270.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_434 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_267.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_435 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_268.{u, v} α β r s n

@[reducible] noncomputable def ec10460_18304_1_436 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec10460_18304_1_9 (ec10460_18304_1_431 n ec10460_18304_1_19)

@[reducible] noncomputable def ec10460_18304_1_438 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_422.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_439 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_419.{v} β h

@[reducible] noncomputable def ec10460_18304_1_440 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_417.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_441 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_418.{u} α h

@[reducible] noncomputable def ec10460_18304_1_442 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_420.{u, v} α β z

@[reducible] noncomputable def ec10460_18304_1_443 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_429.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_444 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_430.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_446 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec10460_18304_1_423 token token_1 token_2

@[reducible] noncomputable def ec10460_18304_1_447 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_433.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_451 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec10460_18304_1_446 token token_1 token_2)

@[reducible] noncomputable def ec10460_18304_1_454 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_434.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_455 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_447.{u, v} α β h h_1 z

@[reducible] noncomputable def ec10460_18304_1_459 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (z : Sum.{u, v} α β) (y : β) ↦ And (ec10460_18304_1_443.{v} β s n y) (ec10460_18304_1_442.{u, v} α β z (ec10460_18304_1_440.{u, v} α β y))

@[reducible] noncomputable def ec10460_18304_1_460 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → Sum.{u, v} α β → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (z : Sum.{u, v} α β) (x : α) ↦ And (ec10460_18304_1_444.{u} α r n x) (ec10460_18304_1_442.{u, v} α β z (ec10460_18304_1_438.{u, v} α β x))

@[reducible] noncomputable def ec10460_18304_1_463 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_441.{u} α h

@[reducible] noncomputable def ec10460_18304_1_464 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_438.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_465 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_442.{u, v} α β z

@[reducible] noncomputable def ec10460_18304_1_469 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_444.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_471 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_447.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_472 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_455.{u, v} α β h h_1 z

@[reducible] noncomputable def ec10460_18304_1_473 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → Nat → Sum.{u, v} α β → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (n : Nat) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_460.{u, v} α β r n z

@[reducible] noncomputable def ec10460_18304_1_474 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) ↦ ec10460_18304_1_463.{u} α h

@[reducible] noncomputable def ec10460_18304_1_475 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (n : Nat) ↦ ec10460_18304_1_469.{u} α r n

@[reducible] noncomputable def ec10460_18304_1_477 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (x : α) ↦ ec10460_18304_1_474.{u} α h x

@[reducible] noncomputable def ec10460_18304_1_478 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (x : α) ↦ ec10460_18304_1_464.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_481 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_471.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_482 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (x : α) ↦ ec10460_18304_1_478.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_485 :
    (α : Type u) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (x : α) ↦ ec10460_18304_1_477.{u} α h x

@[reducible] noncomputable def ec10460_18304_1_486 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_481.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_487 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_440.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_488 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_439.{v} β h

@[reducible] noncomputable def ec10460_18304_1_492 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_442.{u, v} α β z

@[reducible] noncomputable def ec10460_18304_1_494 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_443.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_495 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_447.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_496 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_455.{u, v} α β h h_1 z

@[reducible] noncomputable def ec10460_18304_1_497 :
    (α : Type u) → (β : Type v) → (Nat → β → Prop) → Nat → Sum.{u, v} α β → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (n : Nat) (z : Sum.{u, v} α β) ↦ ec10460_18304_1_459.{u, v} α β s n z

@[reducible] noncomputable def ec10460_18304_1_498 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_488.{v} β h

@[reducible] noncomputable def ec10460_18304_1_499 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (y : β) ↦ ec10460_18304_1_498.{v} β h y

@[reducible] noncomputable def ec10460_18304_1_502 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (n : Nat) ↦ ec10460_18304_1_494.{v} β s n

@[reducible] noncomputable def ec10460_18304_1_504 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (y : β) ↦ ec10460_18304_1_487.{u, v} α β y

@[reducible] noncomputable def ec10460_18304_1_505 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_495.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_507 :
    (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) (y : β) ↦ ec10460_18304_1_499.{v} β h y

@[reducible] noncomputable def ec10460_18304_1_508 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (y : β) ↦ ec10460_18304_1_504.{u, v} α β y

@[reducible] noncomputable def ec10460_18304_1_510 :
    (α : Type u) → (β : Type v) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β → Sum.{u, v} α β → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type u) (β : Type v) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{v + 1} β) ↦ ec10460_18304_1_505.{u, v} α β h h_1

@[reducible] noncomputable def ec10460_18304_1_511 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_261.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_512 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_253.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_513 :
    (α : Type u) → (β : Type v) → Sum.{u, v} α β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_255.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_514 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_512.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_515 :
    (α : Type u) → (Nat → α → Prop) → α → Nat → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (x : α) (n : Nat) ↦ r n x

@[reducible] noncomputable def ec10460_18304_1_516 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (x : α) ↦ ec10460_18304_1_514.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_517 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (x : α) ↦ ec10460_18304_1_513.{u, v} α β (ec10460_18304_1_516.{u, v} α β x)

@[reducible] noncomputable def ec10460_18304_1_518 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → α → Nat → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (x : α) (n : Nat) ↦ ec10460_18304_1_268.{u, v} α β r s n (ec10460_18304_1_516.{u, v} α β x)

@[reducible] noncomputable def ec10460_18304_1_519 :
    Nat → Prod.{0, 0} Nat Nat :=
  fun (k : Nat) ↦ Nat.unpair (ec10460_18304_1_25 k)

@[reducible] noncomputable def ec10460_18304_1_520 :
    Nat → Nat :=
  fun (k : Nat) ↦ ec10460_18304_1_0 (ec10460_18304_1_519 k)

@[reducible] noncomputable def ec10460_18304_1_521 :
    Nat → Nat :=
  fun (k : Nat) ↦ ec10460_18304_1_4 (ec10460_18304_1_519 k)

@[reducible] noncomputable def ec10460_18304_1_522 :
    (α : Type u) → (β : Type v) → α → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (x : α) ↦ ec10460_18304_1_517.{u, v} α β x

@[reducible] noncomputable def ec10460_18304_1_523 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (k : Nat) ↦ r (ec10460_18304_1_521 k)

@[reducible] noncomputable def ec10460_18304_1_525 :
    Nat → Nat → Prop :=
  fun (k : Nat) ↦ @Eq.{1} Nat (ec10460_18304_1_520 k)

@[reducible] noncomputable def ec10460_18304_1_526 :
    (k : Nat) → Decidable (@Eq.{1} Nat (ec10460_18304_1_520 k) ec10460_18304_1_19) :=
  fun (k : Nat) ↦ instDecidableEqNat (ec10460_18304_1_520 k) ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_527 :
    (α : Type u) → (Nat → α → Prop) → α → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (x : α) (k : Nat) (x_1 : α) ↦ And (r k x_1) (@Eq.{u + 1} α x x_1)

@[reducible] noncomputable def ec10460_18304_1_528 :
    (α : Type u) → Type v → (Nat → α → Prop) → α → Nat → α → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (x : α) (k : Nat) (x_1 : α) ↦ And (ec10460_18304_1_523.{u} α r k x_1) (ec10460_18304_1_522.{u, v} α β x (ec10460_18304_1_514.{u, v} α β x_1))

@[reducible] noncomputable def ec10460_18304_1_530 :
    (α : Type u) → (Nat → α → Prop) → Nat → α → Prop :=
  fun (α : Type u) (r : Nat → α → Prop) (k : Nat) ↦ ec10460_18304_1_523.{u} α r k

@[reducible] noncomputable def ec10460_18304_1_531 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) ↦ ec10460_18304_1_511.{u, v} α β

@[reducible] noncomputable def ec10460_18304_1_532 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β :=
  fun (α : Type u) (β : Type v) (y : β) ↦ ec10460_18304_1_531.{u, v} α β y

@[reducible] noncomputable def ec10460_18304_1_533 :
    (β : Type v) → (Nat → β → Prop) → β → Nat → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (y : β) (n : Nat) ↦ s n y

@[reducible] noncomputable def ec10460_18304_1_534 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (y : β) ↦ ec10460_18304_1_513.{u, v} α β (ec10460_18304_1_532.{u, v} α β y)

@[reducible] noncomputable def ec10460_18304_1_535 :
    (α : Type u) → (β : Type v) → (Nat → α → Prop) → (Nat → β → Prop) → β → Nat → Prop :=
  fun (α : Type u) (β : Type v) (r : Nat → α → Prop) (s : Nat → β → Prop) (y : β) (n : Nat) ↦ ec10460_18304_1_268.{u, v} α β r s n (ec10460_18304_1_532.{u, v} α β y)

@[reducible] noncomputable def ec10460_18304_1_536 :
    Nat → Prod.{0, 0} Nat Nat :=
  fun (k : Nat) ↦ Nat.unpair (ec10460_18304_1_27 k)

@[reducible] noncomputable def ec10460_18304_1_537 :
    (α : Type u) → (β : Type v) → β → Sum.{u, v} α β → Prop :=
  fun (α : Type u) (β : Type v) (y : β) ↦ ec10460_18304_1_534.{u, v} α β y

@[reducible] noncomputable def ec10460_18304_1_538 :
    Nat → Nat :=
  fun (k : Nat) ↦ ec10460_18304_1_4 (ec10460_18304_1_536 k)

@[reducible] noncomputable def ec10460_18304_1_539 :
    Nat → Nat :=
  fun (k : Nat) ↦ ec10460_18304_1_0 (ec10460_18304_1_536 k)

@[reducible] noncomputable def ec10460_18304_1_540 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (k : Nat) ↦ s (ec10460_18304_1_538 k)

@[reducible] noncomputable def ec10460_18304_1_541 :
    (k : Nat) → Decidable (@Eq.{1} Nat (ec10460_18304_1_539 k) ec10460_18304_1_19) :=
  fun (k : Nat) ↦ instDecidableEqNat (ec10460_18304_1_539 k) ec10460_18304_1_19

@[reducible] noncomputable def ec10460_18304_1_542 :
    Nat → Nat → Prop :=
  fun (k : Nat) ↦ @Eq.{1} Nat (ec10460_18304_1_539 k)

@[reducible] noncomputable def ec10460_18304_1_544 :
    (β : Type v) → (Nat → β → Prop) → β → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (y : β) (k : Nat) (x : β) ↦ And (s k x) (@Eq.{v + 1} β y x)

@[reducible] noncomputable def ec10460_18304_1_545 :
    Type u → (β : Type v) → (Nat → β → Prop) → β → Nat → β → Prop :=
  fun (α : Type u) (β : Type v) (s : Nat → β → Prop) (y : β) (k : Nat) (x : β) ↦ And (ec10460_18304_1_540.{v} β s k x) (ec10460_18304_1_537.{u, v} α β y (ec10460_18304_1_531.{u, v} α β x))

@[reducible] noncomputable def ec10460_18304_1_547 :
    (β : Type v) → (Nat → β → Prop) → Nat → β → Prop :=
  fun (β : Type v) (s : Nat → β → Prop) (k : Nat) ↦ ec10460_18304_1_540.{v} β s k

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_AlgOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic effective algebraic operations

Subtraction, powers, numerals, list sums/products; operations in Pi and Prod.
For integer and rational arithmetic (including casting and integer powers
etc.) see the later arithmetic file.

Automation conventions:
* Use standard notation `x + y`, `x • y`, etc.
* Bundles like `fieldOps` are convenient. We tend to state rules with small
  prerequisites (e.g., Pi multiplication just needs component multiplication).
* For relating algebra operations, the basic operation for automation is
  the **bundled** `algebraMap`; from that and multiplication, we can also
  handle scalar multiplication. (Not going in both directions.)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ## Derived operations -/

/-! ## Scalar multiplication -/

/-! ## Products -/

/-! ## Function spaces -/

/-! ## Inherited operations on subtypes

Automatic when the instances and definitional compatibilities synthesize.
If that fails, try manually with `eff_apply`, proving compatibility.
-/

/-! ## Order operations

`≤` preferred as the basic comparison for automation.
-/

/-! ## Tests -/

@[reducible, expose] noncomputable def ec86199_22093_1_0 :
    (Nat → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible, expose] noncomputable def ec86199_22093_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible, expose] noncomputable def ec86199_22093_1_2 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec86199_22093_1_1

@[reducible, expose] noncomputable def ec86199_22093_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec86199_22093_1_2

@[reducible, expose] noncomputable def ec86199_22093_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec86199_22093_1_2

@[reducible, expose] noncomputable def ec86199_22093_1_5 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec86199_22093_1_4

@[reducible, expose] noncomputable def ec86199_22093_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec86199_22093_1_3

@[reducible, expose] noncomputable def ec86199_22093_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec86199_22093_1_3

@[reducible, expose] noncomputable def ec86199_22093_1_8 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec86199_22093_1_6

@[reducible, expose] noncomputable def ec86199_22093_1_9 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec86199_22093_1_7

@[reducible, expose] noncomputable def ec86199_22093_1_10 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec86199_22093_1_7

@[reducible, expose] noncomputable def ec86199_22093_1_11 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec86199_22093_1_9

@[reducible, expose] noncomputable def ec86199_22093_1_12 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec86199_22093_1_9

@[reducible, expose] noncomputable def ec86199_22093_1_13 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec86199_22093_1_10

@[reducible, expose] noncomputable def ec86199_22093_1_14 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec86199_22093_1_10

@[reducible, expose] noncomputable def ec86199_22093_1_15 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec86199_22093_1_14

@[reducible, expose] noncomputable def ec86199_22093_1_16 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec86199_22093_1_11

@[reducible, expose] noncomputable def ec86199_22093_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec86199_22093_1_12

@[reducible, expose] noncomputable def ec86199_22093_1_18 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec86199_22093_1_13

@[reducible, expose] noncomputable def ec86199_22093_1_19 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec86199_22093_1_16

@[reducible, expose] noncomputable def ec86199_22093_1_21 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec86199_22093_1_19

@[reducible, expose] noncomputable def ec86199_22093_1_24 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (R : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (NatCast.{0} R) fun [inst_1 : NatCast.{0} R] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (a : Nat) ↦ R) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ inst) (@Nat.cast.{0} R inst_1)) (ec86199_22093_1_0 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (Nat.AtLeastTwo n) fun [inst_2 : Nat.AtLeastTwo n] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} R inst (@OfNat.ofNat.{0} R n (@instOfNatAtLeastTwo.{0} R n inst_1 inst_2)))

@[reducible, expose] noncomputable def ec86199_22093_1_28 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Zero.{0} (R i)) fun [inst_2 : (i : ι) → Zero.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i) (inst_1 i) (@OfNat.ofNat.{0} (R i) (nat_lit 0) (@Zero.toOfNat0.{0} (R i) (inst_2 i)))) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} ((i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) (@OfNat.ofNat.{0} ((i : ι) → R i) (nat_lit 0) (@Zero.toOfNat0.{0} ((i : ι) → R i) (@Pi.instZero.{0, 0} ι R inst_2))))

@[reducible, expose] noncomputable def ec86199_22093_1_29 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → One.{0} (R i)) fun [inst_2 : (i : ι) → One.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i) (inst_1 i) (@OfNat.ofNat.{0} (R i) (nat_lit 1) (@One.toOfNat1.{0} (R i) (inst_2 i)))) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} ((i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) (@OfNat.ofNat.{0} ((i : ι) → R i) (nat_lit 1) (@One.toOfNat1.{0} ((i : ι) → R i) (@Pi.instOne.{0, 0} ι R inst_2))))

@[reducible, expose] noncomputable def ec86199_22093_1_38 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (R : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (SubNegMonoid.{0} R) fun [inst_1 : SubNegMonoid.{0} R] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (y : R) ↦ R) inst fun (x : R) ↦ inst) fun (x y : R) ↦ @HAdd.hAdd.{0, 0, 0} R R R (@instHAdd.{0} R (@AddSemigroup.toAdd.{0} R (@AddMonoid.toAddSemigroup.{0} R (@SubNegMonoid.toAddMonoid.{0} R inst_1)))) x y) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (x : R) ↦ R) inst fun (x : R) ↦ inst) fun (x : R) ↦ @Neg.neg.{0} R (@SubNegMonoid.toNeg.{0} R inst_1) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (y : R) ↦ R) inst fun (x : R) ↦ inst) fun (x y : R) ↦ @HSub.hSub.{0, 0, 0} R R R (@instHSub.{0} R (@SubNegMonoid.toSub.{0} R inst_1)) x y))

@[reducible, expose] noncomputable def ec86199_22093_1_40 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (R : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (DivInvMonoid.{0} R) fun [inst_1 : DivInvMonoid.{0} R] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (y : R) ↦ R) inst fun (x : R) ↦ inst) fun (x y : R) ↦ @HMul.hMul.{0, 0, 0} R R R (@instHMul.{0} R (@MulOne.toMul.{0} R (@MulOneClass.toMulOne.{0} R (@Monoid.toMulOneClass.{0} R (@DivInvMonoid.toMonoid.{0} R inst_1))))) x y) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (x : R) ↦ R) inst fun (x : R) ↦ inst) fun (x : R) ↦ @Inv.inv.{0} R (@DivInvMonoid.toInv.{0} R inst_1) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} R (fun (y : R) ↦ R) inst fun (x : R) ↦ inst) fun (x y : R) ↦ @HDiv.hDiv.{0, 0, 0} R R R (@instHDiv.{0} R (@DivInvMonoid.toDiv.{0} R inst_1)) x y))

@[reducible, expose] noncomputable def ec86199_22093_1_42 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Inv.{0} (R i)) fun [inst_2 : (i : ι) → Inv.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x : R i) ↦ @Inv.inv.{0} (R i) (inst_2 i) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (x : (i : ι) → R i) ↦ (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @Inv.inv.{0} ((i : ι) → R i) (@Pi.instInv.{0, 0} ι R inst_2) x)

@[reducible, expose] noncomputable def ec86199_22093_1_43 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Neg.{0} (R i)) fun [inst_2 : (i : ι) → Neg.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x : R i) ↦ @Neg.neg.{0} (R i) (inst_2 i) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (x : (i : ι) → R i) ↦ (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @Neg.neg.{0} ((i : ι) → R i) (@Pi.instNeg.{0, 0} ι R inst_2) x)

@[reducible, expose] noncomputable def ec86199_22093_1_58 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Mul.{0} (R i)) fun [inst_2 : (i : ι) → Mul.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HMul.hMul.{0, 0, 0} (R i) (R i) (R i) (@instHMul.{0} (R i) (inst_2 i)) x y) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (x : (i : ι) → R i) ↦ ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (y : (i : ι) → R i) ↦ (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x y : (i : ι) → R i) ↦ @HMul.hMul.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHMul.{0} ((i : ι) → R i) (@Pi.instMul.{0, 0} ι R inst_2)) x y)

@[reducible, expose] noncomputable def ec86199_22093_1_59 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Div.{0} (R i)) fun [inst_2 : (i : ι) → Div.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HDiv.hDiv.{0, 0, 0} (R i) (R i) (R i) (@instHDiv.{0} (R i) (inst_2 i)) x y) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (x : (i : ι) → R i) ↦ ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (y : (i : ι) → R i) ↦ (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x y : (i : ι) → R i) ↦ @HDiv.hDiv.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHDiv.{0} ((i : ι) → R i) (@Pi.instDiv.{0, 0} ι R inst_2)) x y)

@[reducible, expose] noncomputable def ec86199_22093_1_60 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Sub.{0} (R i)) fun [inst_2 : (i : ι) → Sub.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HSub.hSub.{0, 0, 0} (R i) (R i) (R i) (@instHSub.{0} (R i) (inst_2 i)) x y) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (x : (i : ι) → R i) ↦ ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (y : (i : ι) → R i) ↦ (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x y : (i : ι) → R i) ↦ @HSub.hSub.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHSub.{0} ((i : ι) → R i) (@Pi.instSub.{0, 0} ι R inst_2)) x y)

@[reducible, expose] noncomputable def ec86199_22093_1_61 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (ι → Type) fun (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) fun [inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((i : ι) → Add.{0} (R i)) fun [inst_2 : (i : ι) → Add.{0} (R i)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HAdd.hAdd.{0, 0, 0} (R i) (R i) (R i) (@instHAdd.{0} (R i) (inst_2 i)) x y) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (x : (i : ι) → R i) ↦ ((i : ι) → R i) → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i) (fun (y : (i : ι) → R i) ↦ (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x : (i : ι) → R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1) fun (x y : (i : ι) → R i) ↦ @HAdd.hAdd.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHAdd.{0} ((i : ι) → R i) (@Pi.instAdd.{0, 0} ι R inst_2)) x y)

@[reducible, expose] noncomputable def ec86199_22093_1_99 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → (ι → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_100 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_101 :
    (ι : Type) → (R : ι → Type) → One.{0} ((i : ι) → R i) → OfNat.{0} ((i : ι) → R i) (nat_lit 1) :=
  fun (ι : Type) (R : ι → Type) ↦ @One.toOfNat1.{0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_102 :
    (ι : Type) → (R : ι → Type) → Add.{0} ((i : ι) → R i) → HAdd.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) ↦ @instHAdd.{0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_103 :
    (ι : Type) → (R : ι → Type) → (x : Nat) → OfNat.{0} ((i : ι) → R i) x → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) ↦ @OfNat.ofNat.{0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_104 :
    (ι : Type) → (R : ι → Type) → {β : ((i : ι) → R i) → Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((i : ι) → R i) → ((x : (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : (i : ι) → R i) → β x) :=
  fun (ι : Type) (R : ι → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_105 :
    (ι : Type) → (R : ι → Type) → Zero.{0} ((i : ι) → R i) → OfNat.{0} ((i : ι) → R i) (nat_lit 0) :=
  fun (ι : Type) (R : ι → Type) ↦ @Zero.toOfNat0.{0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_106 :
    (ι : Type) → (R : ι → Type) → NatCast.{0} ((i : ι) → R i) → Nat → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) ↦ @Nat.cast.{0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_107 :
    (ι : Type) → (R : ι → Type) → {n : Nat} → NatCast.{0} ((i : ι) → R i) → Nat.AtLeastTwo n → OfNat.{0} ((i : ι) → R i) n :=
  fun (ι : Type) (R : ι → Type) ↦ @instOfNatAtLeastTwo.{0} ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_108 :
    (ι : Type) → (R : ι → Type) → OfNat.{0} ((i : ι) → R i) (nat_lit 1) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) ↦ ec86199_22093_1_103 ι R (nat_lit 1)

@[reducible, expose] noncomputable def ec86199_22093_1_109 :
    (ι : Type) → (R : ι → Type) → OfNat.{0} ((i : ι) → R i) (nat_lit 27) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) ↦ ec86199_22093_1_103 ι R (nat_lit 27)

@[reducible, expose] noncomputable def ec86199_22093_1_110 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : ι) → R x) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_111 :
    (ι : Type) → (R : ι → Type) → OfNat.{0} ((i : ι) → R i) (nat_lit 0) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) ↦ ec86199_22093_1_103 ι R (nat_lit 0)

@[reducible, expose] noncomputable def ec86199_22093_1_112 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} ((i : ι) → R i) (ec86199_22093_1_110 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_114 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} ((i : ι) → R i)) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} ((i : ι) → R i) (ec86199_22093_1_110 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_115 :
    (ι : Type) → (R : ι → Type) → HAdd.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) ↦ @HAdd.hAdd.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i)

@[reducible, expose] noncomputable def ec86199_22093_1_116 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Div.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @DivInvMonoid.toDiv.{0} (R i) (@DivisionRing.toDivInvMonoid.{0} (R i) (@Field.toDivisionRing.{0} (R i) (inst i)))

@[reducible, expose] noncomputable def ec86199_22093_1_117 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} ((i : ι) → R i)) (ec86199_22093_1_114 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_119 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toMul.{0} (R i) (@instDistribOfSemiring.{0} (R i) (@CommSemiring.toSemiring.{0} (R i) (@Semifield.toCommSemiring.{0} (R i) (@Field.toSemifield.{0} (R i) (inst i)))))

@[reducible, expose] noncomputable def ec86199_22093_1_120 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → AddMonoidWithOne.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.addMonoidWithOne.{0, 0} ι R fun (i : ι) ↦ @AddGroupWithOne.toAddMonoidWithOne.{0} (R i) (@Ring.toAddGroupWithOne.{0} (R i) (@DivisionRing.toRing.{0} (R i) (@Field.toDivisionRing.{0} (R i) (inst i))))

@[reducible, expose] noncomputable def ec86199_22093_1_121 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @MulZeroClass.toZero.{0} (R i) (@instMulZeroClassOfSemiring.{0} (R i) (@CommSemiring.toSemiring.{0} (R i) (@Semifield.toCommSemiring.{0} (R i) (@Field.toSemifield.{0} (R i) (inst i)))))

@[reducible, expose] noncomputable def ec86199_22093_1_122 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toAdd.{0} (R i) (@instDistribOfSemiring.{0} (R i) (@CommSemiring.toSemiring.{0} (R i) (@Semifield.toCommSemiring.{0} (R i) (@Field.toSemifield.{0} (R i) (inst i)))))

@[reducible, expose] noncomputable def ec86199_22093_1_123 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @AddMonoidWithOne.toOne.{0} (R i) (@AddGroupWithOne.toAddMonoidWithOne.{0} (R i) (@Ring.toAddGroupWithOne.{0} (R i) (@DivisionRing.toRing.{0} (R i) (@Field.toDivisionRing.{0} (R i) (inst i)))))

@[reducible, expose] noncomputable def ec86199_22093_1_124 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (Nat → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → (i : ι) → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (a : Nat) ↦ (i : ι) → R i) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec86199_22093_1_110 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_125 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instAdd.{0, 0} ι R (ec86199_22093_1_122 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_126 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → NatCast.{0} ((a : ι) → R a) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instNatCast.{0, 0} ι R fun (a : ι) ↦ @AddMonoidWithOne.toNatCast.{0} (R a) (@AddGroupWithOne.toAddMonoidWithOne.{0} (R a) (@Ring.toAddGroupWithOne.{0} (R a) (@DivisionRing.toRing.{0} (R a) (@Field.toDivisionRing.{0} (R a) (inst a)))))

@[reducible, expose] noncomputable def ec86199_22093_1_127 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instZero.{0, 0} ι R (ec86199_22093_1_121 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_128 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → One.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instOne.{0, 0} ι R (ec86199_22093_1_123 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_129 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Sub.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @SubNegMonoid.toSub.{0} (R i) (@AddGroup.toSubNegMonoid.{0} (R i) (@AddGroupWithOne.toAddGroup.{0} (R i) (@Ring.toAddGroupWithOne.{0} (R i) (@DivisionRing.toRing.{0} (R i) (@Field.toDivisionRing.{0} (R i) (inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_130 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Mul.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instMul.{0, 0} ι R (ec86199_22093_1_119 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_131 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → AddMonoid.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @AddMonoidWithOne.toAddMonoid.{0} ((i : ι) → R i) (ec86199_22093_1_120 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_132 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (((i : ι) → R i) → (i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @ec86199_22093_1_104 ι R (fun (y : (i : ι) → R i) ↦ (i : ι) → R i) (ec86199_22093_1_110 ι R inst inst_1) fun (x : (i : ι) → R i) ↦ ec86199_22093_1_110 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_133 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @InvOneClass.toInv.{0} (R i) (@DivInvOneMonoid.toInvOneClass.{0} (R i) (@DivisionMonoid.toDivInvOneMonoid.{0} (R i) (@DivisionCommMonoid.toDivisionMonoid.{0} (R i) (@CommGroupWithZero.toDivisionCommMonoid.{0} (R i) (@Semifield.toCommGroupWithZero.{0} (R i) (@Field.toSemifield.{0} (R i) (inst i)))))))

@[reducible, expose] noncomputable def ec86199_22093_1_134 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @NegZeroClass.toNeg.{0} (R i) (@SubNegZeroMonoid.toNegZeroClass.{0} (R i) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (R i) (@SubtractionCommMonoid.toSubtractionMonoid.{0} (R i) (@AddCommGroup.toDivisionAddCommMonoid.{0} (R i) (@Ring.toAddCommGroup.{0} (R i) (@DivisionRing.toRing.{0} (R i) (@Field.toDivisionRing.{0} (R i) (inst i))))))))

@[reducible, expose] noncomputable def ec86199_22093_1_135 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Inv.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instInv.{0, 0} ι R (ec86199_22093_1_133 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_136 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @HDiv.hDiv.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHDiv.{0} ((i : ι) → R i) (@Pi.instDiv.{0, 0} ι R (ec86199_22093_1_116 ι R inst)))

@[reducible, expose] noncomputable def ec86199_22093_1_137 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} ((i : ι) → R i) → (i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} ((i : ι) → R i)) (fun (l : List.{0} ((i : ι) → R i)) ↦ (i : ι) → R i) (ec86199_22093_1_114 ι R inst inst_1) fun (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_110 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_138 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @AddSemigroup.toAdd.{0} ((i : ι) → R i) (@AddMonoid.toAddSemigroup.{0} ((i : ι) → R i) (ec86199_22093_1_131 ι R inst))

@[reducible, expose] noncomputable def ec86199_22093_1_139 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_108 ι R (ec86199_22093_1_101 ι R (ec86199_22093_1_128 ι R inst))

@[reducible, expose] noncomputable def ec86199_22093_1_140 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → (i : ι) → R i) (ec86199_22093_1_132 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_141 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Neg.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @Pi.instNeg.{0, 0} ι R (ec86199_22093_1_134 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_143 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @AddZero.toZero.{0} ((i : ι) → R i) (@AddZeroClass.toAddZero.{0} ((i : ι) → R i) (@AddMonoid.toAddZeroClass.{0} ((i : ι) → R i) (ec86199_22093_1_131 ι R inst)))

@[reducible, expose] noncomputable def ec86199_22093_1_144 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_99 ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i) (inst_1 i) (@OfNat.ofNat.{0} (R i) (nat_lit 1) (@One.toOfNat1.{0} (R i) (ec86199_22093_1_123 ι R inst_2 i)))

@[reducible, expose] noncomputable def ec86199_22093_1_145 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_115 ι R (ec86199_22093_1_102 ι R (ec86199_22093_1_125 ι R inst))

@[reducible, expose] noncomputable def ec86199_22093_1_146 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_99 ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i) (inst_1 i) (@OfNat.ofNat.{0} (R i) (nat_lit 0) (@Zero.toOfNat0.{0} (R i) (ec86199_22093_1_121 ι R inst_2 i)))

@[reducible, expose] noncomputable def ec86199_22093_1_147 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (List.{0} ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} ((i : ι) → R i) → (i : ι) → R i) (ec86199_22093_1_137 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_148 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @HSub.hSub.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHSub.{0} ((i : ι) → R i) (@Pi.instSub.{0, 0} ι R (ec86199_22093_1_129 ι R inst)))

@[reducible, expose] noncomputable def ec86199_22093_1_149 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_112 ι R inst inst_1 (ec86199_22093_1_111 ι R (ec86199_22093_1_105 ι R (ec86199_22093_1_127 ι R inst_2)))

@[reducible, expose] noncomputable def ec86199_22093_1_150 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_112 ι R inst inst_1 (ec86199_22093_1_139 ι R inst_2)

@[reducible, expose] noncomputable def ec86199_22093_1_151 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_112 ι R inst inst_1 (ec86199_22093_1_108 ι R (ec86199_22093_1_101 ι R (@AddMonoidWithOne.toOne.{0} ((i : ι) → R i) (ec86199_22093_1_120 ι R inst_2))))

@[reducible, expose] noncomputable def ec86199_22093_1_153 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_124 ι R inst inst_1 (ec86199_22093_1_106 ι R (@AddMonoidWithOne.toNatCast.{0} ((i : ι) → R i) (ec86199_22093_1_120 ι R inst_2)))

@[reducible, expose] noncomputable def ec86199_22093_1_154 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ @List.sum.{0} ((i : ι) → R i) (ec86199_22093_1_125 ι R inst) (ec86199_22093_1_127 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_156 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) (@ec86199_22093_1_104 ι R (fun (x : (i : ι) → R i) ↦ ((i : ι) → R i) → (i : ι) → R i) (ec86199_22093_1_110 ι R inst inst_1) fun (x : (i : ι) → R i) ↦ ec86199_22093_1_132 ι R inst inst_1)

@[reducible, expose] noncomputable def ec86199_22093_1_158 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_140 ι R inst inst_1 fun (x : (i : ι) → R i) ↦ @Inv.inv.{0} ((i : ι) → R i) (ec86199_22093_1_135 ι R inst_2) x

@[reducible, expose] noncomputable def ec86199_22093_1_159 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_99 ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HDiv.hDiv.{0, 0, 0} (R i) (R i) (R i) (@instHDiv.{0} (R i) (ec86199_22093_1_116 ι R inst_2 i)) x y

@[reducible, expose] noncomputable def ec86199_22093_1_160 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_140 ι R inst inst_1 fun (x : (i : ι) → R i) ↦ @Neg.neg.{0} ((i : ι) → R i) (ec86199_22093_1_141 ι R inst_2) x

@[reducible, expose] noncomputable def ec86199_22093_1_161 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_99 ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HAdd.hAdd.{0, 0, 0} (R i) (R i) (R i) (@instHAdd.{0} (R i) (ec86199_22093_1_122 ι R inst_2 i)) x y

@[reducible, expose] noncomputable def ec86199_22093_1_162 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_99 ι inst fun (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i → R i) (inst_1 i) fun (x : R i) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (y : R i) ↦ R i) (inst_1 i) fun (x : R i) ↦ inst_1 i) fun (x y : R i) ↦ @HSub.hSub.{0, 0, 0} (R i) (R i) (R i) (@instHSub.{0} (R i) (ec86199_22093_1_129 ι R inst_2 i)) x y

@[reducible, expose] noncomputable def ec86199_22093_1_163 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_156 ι R inst inst_1 fun (x y : (i : ι) → R i) ↦ ec86199_22093_1_145 ι R inst_2 x y

@[reducible, expose] noncomputable def ec86199_22093_1_164 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_156 ι R inst inst_1 fun (x y : (i : ι) → R i) ↦ @HMul.hMul.{0, 0, 0} ((i : ι) → R i) ((i : ι) → R i) ((i : ι) → R i) (@instHMul.{0} ((i : ι) → R i) (ec86199_22093_1_130 ι R inst_2)) x y

@[reducible, expose] noncomputable def ec86199_22093_1_167 :
    (ι : Type) → (R : ι → Type) → {n : Nat} → NatCast.{0} ((i : ι) → R i) → Nat.AtLeastTwo n → OfNat.{0} ((i : ι) → R i) n :=
  fun (ι : Type) (R : ι → Type) ↦ @ec86199_22093_1_107 ι R

@[reducible, expose] noncomputable def ec86199_22093_1_168 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible, expose] noncomputable def ec86199_22093_1_169 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ ec86199_22093_1_100 ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_170 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → (ι → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ ec86199_22093_1_99 ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_171 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_139 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_173 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_148 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_174 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Div.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_116 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_176 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_122 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_177 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_133 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_180 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_134 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_181 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Sub.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_129 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_182 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_143 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_183 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → NatCast.{0} ((a : ι) → R a) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_126 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_184 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec86199_22093_1_168 token)

@[reducible, expose] noncomputable def ec86199_22093_1_185 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_145 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_186 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_154 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_188 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_119 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_189 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Mul.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_130 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_190 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_127 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_191 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_138 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_192 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_125 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_193 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → One.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_128 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_194 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_121 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_195 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_123 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_196 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_156 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_197 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (List.{0} ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_147 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_198 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_112 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_199 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_117 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_200 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_140 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_201 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : ι) → R x) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_110 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_202 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_161 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_203 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_151 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_204 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_163 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_205 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_150 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_206 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_164 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_208 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_162 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_209 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_158 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_211 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_153 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_212 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_160 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_213 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_159 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_216 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_149 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_222 :
    (ι : Type) → (R : ι → Type) → (i : ι) → {β : R i → Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i) → ((x : R i) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : R i) → β x) :=
  fun (ι : Type) (R : ι → Type) (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i)

@[reducible, expose] noncomputable def ec86199_22093_1_223 :
    (ι : Type) → (R : ι → Type) → (i : ι) → {β : R i → Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i) → ((x : R i) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : R i) → β x) :=
  fun (ι : Type) (R : ι → Type) (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i)

@[reducible, expose] noncomputable def ec86199_22093_1_224 :
    (ι : Type) → (R : ι → Type) → (i : ι) → Mul.{0} (R i) → HMul.{0, 0, 0} (R i) (R i) (R i) :=
  fun (ι : Type) (R : ι → Type) (i : ι) ↦ @instHMul.{0} (R i)

@[reducible, expose] noncomputable def ec86199_22093_1_225 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (i : ι) ↦ ec86199_22093_1_169 ι inst i

@[reducible, expose] noncomputable def ec86199_22093_1_226 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → DivisionRing.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Field.toDivisionRing.{0} (R i) (inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_228 :
    (ι : Type) → (R : ι → Type) → (i : ι) → HMul.{0, 0, 0} (R i) (R i) (R i) → R i → R i → R i :=
  fun (ι : Type) (R : ι → Type) (i : ι) ↦ @HMul.hMul.{0, 0, 0} (R i) (R i) (R i)

@[reducible, expose] noncomputable def ec86199_22093_1_229 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Ring.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @DivisionRing.toRing.{0} (R i) (ec86199_22093_1_226 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_230 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Semiring.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Ring.toSemiring.{0} (R i) (ec86199_22093_1_229 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_231 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ @ec86199_22093_1_223 ι R i (fun (x : R i) ↦ R i) (inst i) fun (x : R i) ↦ inst i

@[reducible, expose] noncomputable def ec86199_22093_1_232 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Distrib.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @instDistribOfSemiring.{0} (R i) (ec86199_22093_1_230 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_233 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toMul.{0} (R i) (ec86199_22093_1_232 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_234 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @MulZeroClass.toZero.{0} (R i) (@instMulZeroClassOfSemiring.{0} (R i) (ec86199_22093_1_230 ι R inst i))

@[reducible, expose] noncomputable def ec86199_22093_1_235 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @AddMonoidWithOne.toOne.{0} (R i) (@AddGroupWithOne.toAddMonoidWithOne.{0} (R i) (@Ring.toAddGroupWithOne.{0} (R i) (ec86199_22093_1_229 ι R inst i)))

@[reducible, expose] noncomputable def ec86199_22093_1_236 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toAdd.{0} (R i) (ec86199_22093_1_232 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_237 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → (R i → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i) (ec86199_22093_1_231 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_238 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @InvOneClass.toInv.{0} (R i) (@DivInvOneMonoid.toInvOneClass.{0} (R i) (@DivisionMonoid.toDivInvOneMonoid.{0} (R i) (@GroupWithZero.toDivisionMonoid.{0} (R i) (@DivisionSemiring.toGroupWithZero.{0} (R i) (@DivisionRing.toDivisionSemiring.{0} (R i) (ec86199_22093_1_226 ι R inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_239 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @NegZeroClass.toNeg.{0} (R i) (@SubNegZeroMonoid.toNegZeroClass.{0} (R i) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (R i) (@SubtractionCommMonoid.toSubtractionMonoid.{0} (R i) (@AddCommGroup.toDivisionAddCommMonoid.{0} (R i) (@Ring.toAddCommGroup.{0} (R i) (ec86199_22093_1_229 ι R inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_240 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → (R i → R i → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i → R i) (@ec86199_22093_1_223 ι R i (fun (x : R i) ↦ R i → R i) (inst i) fun (x : R i) ↦ ec86199_22093_1_231 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_241 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22093_1_184 token token_1

@[reducible, expose] noncomputable def ec86199_22093_1_244 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (i : ι) ↦ ec86199_22093_1_225 ι inst i

@[reducible, expose] noncomputable def ec86199_22093_1_245 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_238 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_246 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → (R i → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ ec86199_22093_1_237 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_247 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_233 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_248 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_236 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_249 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_235 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_250 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_239 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_251 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_234 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_253 :
    (ι : Type) → (R : ι → Type) → (i : ι) → Neg.{0} (R i) → R i → R i :=
  fun (ι : Type) (R : ι → Type) (i : ι) ↦ @Neg.neg.{0} (R i)

@[reducible, expose] noncomputable def ec86199_22093_1_254 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (i : ι) ↦ ec86199_22093_1_169 ι inst i

@[reducible, expose] noncomputable def ec86199_22093_1_255 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → DivisionRing.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Field.toDivisionRing.{0} (R i) (inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_257 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Ring.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @DivisionRing.toRing.{0} (R i) (ec86199_22093_1_255 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_258 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Semiring.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Ring.toSemiring.{0} (R i) (ec86199_22093_1_257 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_259 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Distrib.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @instDistribOfSemiring.{0} (R i) (ec86199_22093_1_258 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_260 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toMul.{0} (R i) (ec86199_22093_1_259 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_261 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @MulZeroClass.toZero.{0} (R i) (@instMulZeroClassOfSemiring.{0} (R i) (ec86199_22093_1_258 ι R inst i))

@[reducible, expose] noncomputable def ec86199_22093_1_262 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toAdd.{0} (R i) (ec86199_22093_1_259 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_263 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @AddMonoidWithOne.toOne.{0} (R i) (@AddGroupWithOne.toAddMonoidWithOne.{0} (R i) (@Ring.toAddGroupWithOne.{0} (R i) (ec86199_22093_1_257 ι R inst i)))

@[reducible, expose] noncomputable def ec86199_22093_1_264 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → (R i → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i) (inst i) fun (x : R i) ↦ inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_265 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @InvOneClass.toInv.{0} (R i) (@DivInvOneMonoid.toInvOneClass.{0} (R i) (@DivisionMonoid.toDivInvOneMonoid.{0} (R i) (@GroupWithZero.toDivisionMonoid.{0} (R i) (@DivisionSemiring.toGroupWithZero.{0} (R i) (@DivisionRing.toDivisionSemiring.{0} (R i) (ec86199_22093_1_255 ι R inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_266 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @NegZeroClass.toNeg.{0} (R i) (@SubNegZeroMonoid.toNegZeroClass.{0} (R i) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (R i) (@SubtractionCommMonoid.toSubtractionMonoid.{0} (R i) (@AddCommGroup.toDivisionAddCommMonoid.{0} (R i) (@Ring.toAddCommGroup.{0} (R i) (ec86199_22093_1_257 ι R inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_267 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22093_1_184 token token_1

@[reducible, expose] noncomputable def ec86199_22093_1_268 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (i : ι) ↦ ec86199_22093_1_254 ι inst i

@[reducible, expose] noncomputable def ec86199_22093_1_270 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_266 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_271 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_261 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_272 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → (R i → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ ec86199_22093_1_264 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_273 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_265 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_274 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_262 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_275 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_263 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_276 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_260 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_278 :
    (ι : Type) → (R : ι → Type) → (i : ι) → Inv.{0} (R i) → R i → R i :=
  fun (ι : Type) (R : ι → Type) (i : ι) ↦ @Inv.inv.{0} (R i)

@[reducible, expose] noncomputable def ec86199_22093_1_279 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (i : ι) ↦ ec86199_22093_1_169 ι inst i

@[reducible, expose] noncomputable def ec86199_22093_1_280 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → DivisionRing.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Field.toDivisionRing.{0} (R i) (inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_282 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Ring.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @DivisionRing.toRing.{0} (R i) (ec86199_22093_1_280 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_283 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Semiring.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Ring.toSemiring.{0} (R i) (ec86199_22093_1_282 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_284 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Distrib.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @instDistribOfSemiring.{0} (R i) (ec86199_22093_1_283 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_285 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @MulZeroClass.toZero.{0} (R i) (@instMulZeroClassOfSemiring.{0} (R i) (ec86199_22093_1_283 ι R inst i))

@[reducible, expose] noncomputable def ec86199_22093_1_286 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @AddMonoidWithOne.toOne.{0} (R i) (@AddGroupWithOne.toAddMonoidWithOne.{0} (R i) (@Ring.toAddGroupWithOne.{0} (R i) (ec86199_22093_1_282 ι R inst i)))

@[reducible, expose] noncomputable def ec86199_22093_1_287 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toMul.{0} (R i) (ec86199_22093_1_284 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_288 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @Distrib.toAdd.{0} (R i) (ec86199_22093_1_284 ι R inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_289 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (i : ι) → (R i → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (i : ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (R i → R i) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (R i) (fun (x : R i) ↦ R i) (inst i) fun (x : R i) ↦ inst i)

@[reducible, expose] noncomputable def ec86199_22093_1_290 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @InvOneClass.toInv.{0} (R i) (@DivInvOneMonoid.toInvOneClass.{0} (R i) (@DivisionMonoid.toDivInvOneMonoid.{0} (R i) (@GroupWithZero.toDivisionMonoid.{0} (R i) (@DivisionSemiring.toGroupWithZero.{0} (R i) (@DivisionRing.toDivisionSemiring.{0} (R i) (ec86199_22093_1_280 ι R inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_291 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ @NegZeroClass.toNeg.{0} (R i) (@SubNegZeroMonoid.toNegZeroClass.{0} (R i) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (R i) (@SubtractionCommMonoid.toSubtractionMonoid.{0} (R i) (@AddCommGroup.toDivisionAddCommMonoid.{0} (R i) (@Ring.toAddCommGroup.{0} (R i) (ec86199_22093_1_282 ι R inst i))))))

@[reducible, expose] noncomputable def ec86199_22093_1_292 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22093_1_184 token token_1

@[reducible, expose] noncomputable def ec86199_22093_1_293 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (i : ι) ↦ ec86199_22093_1_279 ι inst i

@[reducible, expose] noncomputable def ec86199_22093_1_294 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Neg.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_291 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_295 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Zero.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_285 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_296 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Mul.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_287 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_297 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Inv.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_290 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_298 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → One.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_286 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_299 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Add.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (i : ι) ↦ ec86199_22093_1_288 ι R inst i

@[reducible, expose] noncomputable def ec86199_22093_1_301 :
    (ι : Type) → (R : ι → Type) → {n : Nat} → NatCast.{0} ((i : ι) → R i) → Nat.AtLeastTwo n → OfNat.{0} ((i : ι) → R i) n :=
  fun (ι : Type) (R : ι → Type) ↦ @ec86199_22093_1_167 ι R

@[reducible, expose] noncomputable def ec86199_22093_1_302 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ ec86199_22093_1_169 ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_303 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Div.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_174 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_304 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_185 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_305 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_171 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_306 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → NatCast.{0} ((a : ι) → R a) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_183 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_307 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Sub.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_181 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_308 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_186 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_309 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_191 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_310 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_182 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_311 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_173 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_313 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_200 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_314 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_196 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_315 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_198 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_316 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : ι) → R x) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_201 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_317 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_199 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_318 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (List.{0} ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_197 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_319 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_211 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_320 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_205 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_321 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_202 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_322 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_213 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_324 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_203 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_327 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_208 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_328 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (x : (i : ι) → R i) ↦ ec86199_22093_1_315 ι R inst inst_1 x

@[reducible, expose] noncomputable def ec86199_22093_1_330 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ ec86199_22093_1_302 ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_331 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22093_1_184 token token_1

@[reducible, expose] noncomputable def ec86199_22093_1_332 :
    (ι : Type) → (R : ι → Type) → {n : Nat} → NatCast.{0} ((i : ι) → R i) → Nat.AtLeastTwo n → OfNat.{0} ((i : ι) → R i) n :=
  fun (ι : Type) (R : ι → Type) ↦ @ec86199_22093_1_301 ι R

@[reducible, expose] noncomputable def ec86199_22093_1_334 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_305 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_335 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Sub.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_307 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_337 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec86199_22093_1_331 token token_1)

@[reducible, expose] noncomputable def ec86199_22093_1_338 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_309 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_339 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_311 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_340 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Div.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_303 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_341 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_308 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_342 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_310 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_343 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → NatCast.{0} ((a : ι) → R a) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_306 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_344 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_315 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_345 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_341 ι R inst x

@[reducible, expose] noncomputable def ec86199_22093_1_346 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : ι) → R x) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_316 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_347 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_314 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_348 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_313 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_350 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_327 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_351 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (x : (i : ι) → R i) ↦ ec86199_22093_1_328 ι R inst inst_1 x

@[reducible, expose] noncomputable def ec86199_22093_1_352 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_317 ι R inst inst_1 x

@[reducible, expose] noncomputable def ec86199_22093_1_353 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_324 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_354 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_320 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_356 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_321 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_357 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_319 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_358 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_322 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_361 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_304 ι R inst (ec86199_22093_1_345 ι R inst x)

@[reducible, expose] noncomputable def ec86199_22093_1_362 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_344 ι R inst inst_1 (ec86199_22093_1_345 ι R inst_2 x)

@[reducible, expose] noncomputable def ec86199_22093_1_363 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → (i : ι) → R i :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_361 ι R inst x (ec86199_22093_1_334 ι R inst)

@[reducible, expose] noncomputable def ec86199_22093_1_365 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_344 ι R inst inst_1 (ec86199_22093_1_363 ι R inst_2 x)

@[reducible, expose] noncomputable def ec86199_22093_1_369 :
    (ι : Type) → (R : ι → Type) → {n : Nat} → NatCast.{0} ((i : ι) → R i) → Nat.AtLeastTwo n → OfNat.{0} ((i : ι) → R i) n :=
  fun (ι : Type) (R : ι → Type) ↦ @ec86199_22093_1_332 ι R

@[reducible, expose] noncomputable def ec86199_22093_1_370 :
    (ι : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) ↦ ec86199_22093_1_330 ι inst

@[reducible, expose] noncomputable def ec86199_22093_1_372 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22093_1_331 token token_1

@[reducible, expose] noncomputable def ec86199_22093_1_373 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Add.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_338 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_374 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → NatCast.{0} ((a : ι) → R a) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_343 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_375 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Div.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_340 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_376 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → (i : ι) → Sub.{0} (R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_335 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_377 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22093_1_337 token token_1 token_2

@[reducible, expose] noncomputable def ec86199_22093_1_378 :
    (ι : Type) → (R : ι → Type) → ((i : ι) → Field.{0} (R i)) → Zero.{0} ((i : ι) → R i) :=
  fun (ι : Type) (R : ι → Type) (inst : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_342 ι R inst

@[reducible, expose] noncomputable def ec86199_22093_1_379 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_344 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_380 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → ((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_347 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_381 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : ι) → R x) :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_346 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_382 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → (((i : ι) → R i) → (i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) ↦ ec86199_22093_1_348 ι R inst inst_1

@[reducible, expose] noncomputable def ec86199_22093_1_385 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_357 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_386 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_358 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_388 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → List.{0} ((i : ι) → R i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (x : List.{0} ((i : ι) → R i)) ↦ ec86199_22093_1_352 ι R inst inst_1 x

@[reducible, expose] noncomputable def ec86199_22093_1_389 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_356 ι R inst inst_1 inst_2

@[reducible, expose] noncomputable def ec86199_22093_1_390 :
    (ι : Type) → (R : ι → Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι → ((i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) → ((i : ι) → Field.{0} (R i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type) (R : ι → Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} ι) (inst_1 : (i : ι) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (R i)) (inst_2 : (i : ι) → Field.{0} (R i)) ↦ ec86199_22093_1_354 ι R inst inst_1 inst_2

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContact_ReductionTest
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting contact in a model

Reduction exists and is unique at each nonexcluded finite place. Lifting
in a patch disjoint from the closed target proves finiteness of the
contacts. When the guards pass, `Presented.test_iff` characterizes
contact by evaluating coordinates and polynomials at the original point.
This argument works for arbitrary valuations.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.ModelContact

open ContactCode

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] {R : ValuationSubring F}

theorem base_mem {A : Type} [CommRing A] (f : X ⟶ Sp A)
    {x : X.pt F} (y : X.pt R) (hy : y.map R.subtype = x) (a : A) :
    (f.pt x).toRingHom a ∈ R := by
  rw [← hy, Scheme.pt.pt_map, Sp.toRingHom_map]
  exact ((f.pt y).toRingHom a).property

end OAI.NumberTheory.EffectiveVojta.ModelContact
end
end


