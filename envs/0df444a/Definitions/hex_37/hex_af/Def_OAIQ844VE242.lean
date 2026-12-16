-- Prove2me | Definitions.hex_37.hex_af.Def_OAIQ844VE242
-- name    : OAIQ844VE242
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:03:36.381642+00:00
-- url     : https://prove2.me/theorems/37af6e5b-106f-5cda-834d-160a27a2ea06
-- title:
--   Definitions bundle OAIQ844VE242 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 844 declarations of OpenAI's Lean: 490 definitions and 354 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1006`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1017`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1025`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1044`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1059`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1077`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1081`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1087`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1088`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1097`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1134` and 450 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE218`, `OAIQ844VE226` and `OAIQ844VE227` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE255`, `OAIQ844VE256` and `OAIQ844VE258`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.Order.Ring.StandardPart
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e6.hex_9d.Def_OAIQ844VE218
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226
import Definitions.hex_eb.hex_cf.Def_OAIQ844VE227

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldHomomorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of number field

Along an internal homomorphism `f : M.Hom K L`, absolute values
restrict correctly on the map of places, and means are unchanged
by pullback. See also the raw `NFHom` laws.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

/-! ### Pullback -/

@[simp] lemma pull_abs (a) : f.pull |a| = |f.pull a| := by
  ext; simp

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec96553_3747_1_853 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843

@[reducible] noncomputable def ec96553_3747_1_854 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843

@[reducible] noncomputable def ec96553_3747_1_860 :
    Nat :=
  ec96553_3747_1_853 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_878 :
    Nat :=
  ec96553_3747_1_854 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_889 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858

@[reducible] noncomputable def ec96553_3747_1_891 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858

@[reducible] noncomputable def ec96553_3747_1_893 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_6

@[reducible] noncomputable def ec96553_3747_1_911 :
    Nat :=
  ec96553_3747_1_891 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_913 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_6

@[reducible] noncomputable def ec96553_3747_1_914 :
    Nat :=
  ec96553_3747_1_889 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_917 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894

@[reducible] noncomputable def ec96553_3747_1_919 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894

@[reducible] noncomputable def ec96553_3747_1_921 :
    Nat :=
  ec96553_3747_1_919 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_922 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_39

@[reducible] noncomputable def ec96553_3747_1_925 :
    Nat :=
  ec96553_3747_1_917 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_927 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_893

@[reducible] noncomputable def ec96553_3747_1_934 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_103

@[reducible] noncomputable def ec96553_3747_1_935 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_39

@[reducible] noncomputable def ec96553_3747_1_938 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_893

@[reducible] noncomputable def ec96553_3747_1_939 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_911

@[reducible] noncomputable def ec96553_3747_1_941 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_911

@[reducible] noncomputable def ec96553_3747_1_945 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_103

@[reducible] noncomputable def ec96553_3747_1_948 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_169

@[reducible] noncomputable def ec96553_3747_1_950 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_47

@[reducible] noncomputable def ec96553_3747_1_951 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_47

@[reducible] noncomputable def ec96553_3747_1_955 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_921

@[reducible] noncomputable def ec96553_3747_1_956 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_945

@[reducible] noncomputable def ec96553_3747_1_961 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_922

@[reducible] noncomputable def ec96553_3747_1_962 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_169

@[reducible] noncomputable def ec96553_3747_1_963 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_921

@[reducible] noncomputable def ec96553_3747_1_966 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_114

@[reducible] noncomputable def ec96553_3747_1_967 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_114

@[reducible] noncomputable def ec96553_3747_1_975 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 856715255)) ec96553_3747_1_939

@[reducible] noncomputable def ec96553_3747_1_981 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6847430647)) ec96553_3747_1_927

@[reducible] noncomputable def ec96553_3747_1_982 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_950

@[reducible] noncomputable def ec96553_3747_1_983 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_178

@[reducible] noncomputable def ec96553_3747_1_984 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_178

@[reducible] noncomputable def ec96553_3747_1_990 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_966

@[reducible] noncomputable def ec96553_3747_1_993 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_948

@[reducible] noncomputable def ec96553_3747_1_1002 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_232

@[reducible] noncomputable def ec96553_3747_1_1006 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_104

@[reducible] noncomputable def ec96553_3747_1_1007 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_232

@[reducible] noncomputable def ec96553_3747_1_1009 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_104

@[reducible] noncomputable def ec96553_3747_1_1016 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_956

@[reducible] noncomputable def ec96553_3747_1_1017 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1711857655)) ec96553_3747_1_963

@[reducible] noncomputable def ec96553_3747_1_1018 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_961

@[reducible] noncomputable def ec96553_3747_1_1021 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_233

@[reducible] noncomputable def ec96553_3747_1_1025 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_289

@[reducible] noncomputable def ec96553_3747_1_1026 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_1007

@[reducible] noncomputable def ec96553_3747_1_1027 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_233

@[reducible] noncomputable def ec96553_3747_1_1032 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_1006

@[reducible] noncomputable def ec96553_3747_1_1033 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_3747_1_1002

@[reducible] noncomputable def ec96553_3747_1_1037 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_289

@[reducible] noncomputable def ec96553_3747_1_1040 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_194

@[reducible] noncomputable def ec96553_3747_1_1044 :
    Nat :=
  Nat.mul (nat_lit 8) ec96553_3747_1_984

@[reducible] noncomputable def ec96553_3747_1_1049 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_194

@[reducible] noncomputable def ec96553_3747_1_1053 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_982

@[reducible] noncomputable def ec96553_3747_1_1055 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_1049

@[reducible] noncomputable def ec96553_3747_1_1058 :
    Nat :=
  Nat.mul (nat_lit 8) ec96553_3747_1_1025

@[reducible] noncomputable def ec96553_3747_1_1059 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_291

@[reducible] noncomputable def ec96553_3747_1_1061 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_291

@[reducible] noncomputable def ec96553_3747_1_1062 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_364

@[reducible] noncomputable def ec96553_3747_1_1072 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_248

@[reducible] noncomputable def ec96553_3747_1_1074 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_364

@[reducible] noncomputable def ec96553_3747_1_1077 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_1040

@[reducible] noncomputable def ec96553_3747_1_1081 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_248

@[reducible] noncomputable def ec96553_3747_1_1087 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_363

@[reducible] noncomputable def ec96553_3747_1_1088 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_394

@[reducible] noncomputable def ec96553_3747_1_1095 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_306

@[reducible] noncomputable def ec96553_3747_1_1097 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_363

@[reducible] noncomputable def ec96553_3747_1_1101 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_394

@[reducible] noncomputable def ec96553_3747_1_1102 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_306

@[reducible] noncomputable def ec96553_3747_1_1104 :
    Nat :=
  Nat.mul (nat_lit 8) ec96553_3747_1_1072

@[reducible] noncomputable def ec96553_3747_1_1106 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_1059

@[reducible] noncomputable def ec96553_3747_1_1126 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_354

@[reducible] noncomputable def ec96553_3747_1_1127 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_407

@[reducible] noncomputable def ec96553_3747_1_1130 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_407

@[reducible] noncomputable def ec96553_3747_1_1131 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_382

@[reducible] noncomputable def ec96553_3747_1_1134 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_382

@[reducible] noncomputable def ec96553_3747_1_1135 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_354

@[reducible] noncomputable def ec96553_3747_1_1143 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_390

@[reducible] noncomputable def ec96553_3747_1_1147 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_435

@[reducible] noncomputable def ec96553_3747_1_1149 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_411

@[reducible] noncomputable def ec96553_3747_1_1151 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_390

@[reducible] noncomputable def ec96553_3747_1_1152 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_411

@[reducible] noncomputable def ec96553_3747_1_1155 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_435

@[reducible] noncomputable def ec96553_3747_1_1164 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_409

@[reducible] noncomputable def ec96553_3747_1_1167 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_429

@[reducible] noncomputable def ec96553_3747_1_1171 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1149

@[reducible] noncomputable def ec96553_3747_1_1176 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_409

@[reducible] noncomputable def ec96553_3747_1_1178 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1152

@[reducible] noncomputable def ec96553_3747_1_1180 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_469

@[reducible] noncomputable def ec96553_3747_1_1182 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_469

@[reducible] noncomputable def ec96553_3747_1_1183 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_429

@[reducible] noncomputable def ec96553_3747_1_1192 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_439

@[reducible] noncomputable def ec96553_3747_1_1194 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_496

@[reducible] noncomputable def ec96553_3747_1_1195 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1180

@[reducible] noncomputable def ec96553_3747_1_1196 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_467

@[reducible] noncomputable def ec96553_3747_1_1197 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1183

@[reducible] noncomputable def ec96553_3747_1_1204 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_439

@[reducible] noncomputable def ec96553_3747_1_1207 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_467

@[reducible] noncomputable def ec96553_3747_1_1213 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1182

@[reducible] noncomputable def ec96553_3747_1_1217 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_496

@[reducible] noncomputable def ec96553_3747_1_1223 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1194

@[reducible] noncomputable def ec96553_3747_1_1227 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_466

@[reducible] noncomputable def ec96553_3747_1_1228 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1204

@[reducible] noncomputable def ec96553_3747_1_1230 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_494

@[reducible] noncomputable def ec96553_3747_1_1231 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_494

@[reducible] noncomputable def ec96553_3747_1_1240 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_508

@[reducible] noncomputable def ec96553_3747_1_1243 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_508

@[reducible] noncomputable def ec96553_3747_1_1246 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_466

@[reducible] noncomputable def ec96553_3747_1_1247 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1192

@[reducible] noncomputable def ec96553_3747_1_1252 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1227

@[reducible] noncomputable def ec96553_3747_1_1253 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_495

@[reducible] noncomputable def ec96553_3747_1_1261 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_535

@[reducible] noncomputable def ec96553_3747_1_1262 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_535

@[reducible] noncomputable def ec96553_3747_1_1264 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_515

@[reducible] noncomputable def ec96553_3747_1_1266 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_515

@[reducible] noncomputable def ec96553_3747_1_1272 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_495

@[reducible] noncomputable def ec96553_3747_1_1280 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_554

@[reducible] noncomputable def ec96553_3747_1_1281 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_513

@[reducible] noncomputable def ec96553_3747_1_1284 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_513

@[reducible] noncomputable def ec96553_3747_1_1286 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1264

@[reducible] noncomputable def ec96553_3747_1_1292 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_531

@[reducible] noncomputable def ec96553_3747_1_1298 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_554

@[reducible] noncomputable def ec96553_3747_1_1299 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_531

@[reducible] noncomputable def ec96553_3747_1_1304 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_550

@[reducible] noncomputable def ec96553_3747_1_1305 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_550

@[reducible] noncomputable def ec96553_3747_1_1306 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_537

@[reducible] noncomputable def ec96553_3747_1_1311 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1298

@[reducible] noncomputable def ec96553_3747_1_1314 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_568

@[reducible] noncomputable def ec96553_3747_1_1316 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_568

@[reducible] noncomputable def ec96553_3747_1_1318 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_537

@[reducible] noncomputable def ec96553_3747_1_1328 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1306

@[reducible] noncomputable def ec96553_3747_1_1332 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_580

@[reducible] noncomputable def ec96553_3747_1_1336 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_546

@[reducible] noncomputable def ec96553_3747_1_1339 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_580

@[reducible] noncomputable def ec96553_3747_1_1342 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_587

@[reducible] noncomputable def ec96553_3747_1_1343 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_546

@[reducible] noncomputable def ec96553_3747_1_1345 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_587

@[reducible] noncomputable def ec96553_3747_1_1347 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_613

@[reducible] noncomputable def ec96553_3747_1_1348 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_596

@[reducible] noncomputable def ec96553_3747_1_1349 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_582

@[reducible] noncomputable def ec96553_3747_1_1351 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_613

@[reducible] noncomputable def ec96553_3747_1_1356 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_582

@[reducible] noncomputable def ec96553_3747_1_1358 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_596

@[reducible] noncomputable def ec96553_3747_1_1374 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_624

@[reducible] noncomputable def ec96553_3747_1_1375 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_624

@[reducible] noncomputable def ec96553_3747_1_1376 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_592

@[reducible] noncomputable def ec96553_3747_1_1378 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_608

@[reducible] noncomputable def ec96553_3747_1_1381 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_592

@[reducible] noncomputable def ec96553_3747_1_1385 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_608

@[reducible] noncomputable def ec96553_3747_1_1389 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1374

@[reducible] noncomputable def ec96553_3747_1_1395 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_616

@[reducible] noncomputable def ec96553_3747_1_1396 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_616

@[reducible] noncomputable def ec96553_3747_1_1397 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_648

@[reducible] noncomputable def ec96553_3747_1_1400 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_635

@[reducible] noncomputable def ec96553_3747_1_1402 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1375

@[reducible] noncomputable def ec96553_3747_1_1403 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_648

@[reducible] noncomputable def ec96553_3747_1_1404 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_635

@[reducible] noncomputable def ec96553_3747_1_1415 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1400

@[reducible] noncomputable def ec96553_3747_1_1416 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_627

@[reducible] noncomputable def ec96553_3747_1_1418 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_664

@[reducible] noncomputable def ec96553_3747_1_1420 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_664

@[reducible] noncomputable def ec96553_3747_1_1423 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1404

@[reducible] noncomputable def ec96553_3747_1_1425 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_627

@[reducible] noncomputable def ec96553_3747_1_1426 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_655

@[reducible] noncomputable def ec96553_3747_1_1428 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_655

@[reducible] noncomputable def ec96553_3747_1_1436 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_654

@[reducible] noncomputable def ec96553_3747_1_1437 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_692

@[reducible] noncomputable def ec96553_3747_1_1439 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_670

@[reducible] noncomputable def ec96553_3747_1_1440 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_670

@[reducible] noncomputable def ec96553_3747_1_1445 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_654

@[reducible] noncomputable def ec96553_3747_1_1446 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_692

@[reducible] noncomputable def ec96553_3747_1_1450 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_710

@[reducible] noncomputable def ec96553_3747_1_1452 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_672

@[reducible] noncomputable def ec96553_3747_1_1453 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_689

@[reducible] noncomputable def ec96553_3747_1_1456 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1436

@[reducible] noncomputable def ec96553_3747_1_1457 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_672

@[reducible] noncomputable def ec96553_3747_1_1460 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_710

@[reducible] noncomputable def ec96553_3747_1_1461 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1445

@[reducible] noncomputable def ec96553_3747_1_1464 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_689

@[reducible] noncomputable def ec96553_3747_1_1467 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_695

@[reducible] noncomputable def ec96553_3747_1_1471 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_709

@[reducible] noncomputable def ec96553_3747_1_1472 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_718

@[reducible] noncomputable def ec96553_3747_1_1475 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_695

@[reducible] noncomputable def ec96553_3747_1_1479 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_709

@[reducible] noncomputable def ec96553_3747_1_1480 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_718

@[reducible] noncomputable def ec96553_3747_1_1483 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_756

@[reducible] noncomputable def ec96553_3747_1_1484 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_726

@[reducible] noncomputable def ec96553_3747_1_1487 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_756

@[reducible] noncomputable def ec96553_3747_1_1488 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_706

@[reducible] noncomputable def ec96553_3747_1_1489 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_706

@[reducible] noncomputable def ec96553_3747_1_1492 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_726

@[reducible] noncomputable def ec96553_3747_1_1500 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_767

@[reducible] noncomputable def ec96553_3747_1_1501 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_767

@[reducible] noncomputable def ec96553_3747_1_1504 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_748

@[reducible] noncomputable def ec96553_3747_1_1505 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_720

@[reducible] noncomputable def ec96553_3747_1_1506 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_748

@[reducible] noncomputable def ec96553_3747_1_1507 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_720

@[reducible] noncomputable def ec96553_3747_1_1511 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_755

@[reducible] noncomputable def ec96553_3747_1_1512 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_788

@[reducible] noncomputable def ec96553_3747_1_1518 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_775

@[reducible] noncomputable def ec96553_3747_1_1519 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_788

@[reducible] noncomputable def ec96553_3747_1_1520 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_755

@[reducible] noncomputable def ec96553_3747_1_1521 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1500

@[reducible] noncomputable def ec96553_3747_1_1525 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_775

@[reducible] noncomputable def ec96553_3747_1_1530 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_789

@[reducible] noncomputable def ec96553_3747_1_1533 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_789

@[reducible] noncomputable def ec96553_3747_1_1537 :
    Nat :=
  ec96553_3747_1_853 ec96553_3747_1_810

@[reducible] noncomputable def ec96553_3747_1_1539 :
    Nat :=
  ec96553_3747_1_854 ec96553_3747_1_810

@[reducible] noncomputable def ec96553_3747_1_1540 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_763

@[reducible] noncomputable def ec96553_3747_1_1542 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_763

@[reducible] noncomputable def ec96553_3747_1_1552 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_784

@[reducible] noncomputable def ec96553_3747_1_1555 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_811

@[reducible] noncomputable def ec96553_3747_1_1557 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_811

@[reducible] noncomputable def ec96553_3747_1_1560 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_784

@[reducible] noncomputable def ec96553_3747_1_1568 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1555

@[reducible] noncomputable def ec96553_3747_1_1571 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_809

@[reducible] noncomputable def ec96553_3747_1_1573 :
    Nat :=
  ec96553_3747_1_889 ec96553_3747_1_848

@[reducible] noncomputable def ec96553_3747_1_1574 :
    Nat :=
  ec96553_3747_1_891 ec96553_3747_1_848

@[reducible] noncomputable def ec96553_3747_1_1577 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_809

@[reducible] noncomputable def ec96553_3747_1_1579 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_837

@[reducible] noncomputable def ec96553_3747_1_1580 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_837

@[reducible] noncomputable def ec96553_3747_1_1586 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1580

@[reducible] noncomputable def ec96553_3747_1_1588 :
    Nat :=
  ec96553_3747_1_917 ec96553_3747_1_868

@[reducible] noncomputable def ec96553_3747_1_1590 :
    Nat :=
  ec96553_3747_1_919 ec96553_3747_1_868

@[reducible] noncomputable def ec96553_3747_1_1602 :
    Nat :=
  Nat.add ec96553_3747_1_914 ec96553_3747_1_967

@[reducible] noncomputable def ec96553_3747_1_1608 :
    Nat :=
  Nat.add ec96553_3747_1_913 ec96553_3747_1_1002

@[reducible] noncomputable def ec96553_3747_1_1616 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 860909567)) ec96553_3747_1_1602

@[reducible] noncomputable def ec96553_3747_1_1621 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6880985087)) ec96553_3747_1_1608

@[reducible] noncomputable def ec96553_3747_1_1627 :
    Nat :=
  Nat.add ec96553_3747_1_925 ec96553_3747_1_1049

@[reducible] noncomputable def ec96553_3747_1_1637 :
    Nat :=
  Nat.add ec96553_3747_1_981 ec96553_3747_1_1016

@[reducible] noncomputable def ec96553_3747_1_1640 :
    Nat :=
  Nat.add ec96553_3747_1_975 ec96553_3747_1_1018

@[reducible] noncomputable def ec96553_3747_1_1642 :
    Nat :=
  Nat.add ec96553_3747_1_962 ec96553_3747_1_1033

@[reducible] noncomputable def ec96553_3747_1_1646 :
    Nat :=
  ec96553_3747_1_53 ec96553_3747_1_1627

@[reducible] noncomputable def ec96553_3747_1_1662 :
    Nat :=
  Nat.add ec96553_3747_1_1017 ec96553_3747_1_1053

@[reducible] noncomputable def ec96553_3747_1_1664 :
    Nat :=
  Nat.add ec96553_3747_1_1009 ec96553_3747_1_1055

@[reducible] noncomputable def ec96553_3747_1_1675 :
    Nat :=
  Nat.add ec96553_3747_1_1087 ec96553_3747_1_1027

@[reducible] noncomputable def ec96553_3747_1_1683 :
    Nat :=
  Nat.add ec96553_3747_1_1196 ec96553_3747_1_941

@[reducible] noncomputable def ec96553_3747_1_1684 :
    Nat :=
  ec96553_3747_1_3 ec96553_3747_1_1675

@[reducible] noncomputable def ec96553_3747_1_1690 :
    Nat :=
  Nat.add ec96553_3747_1_935 ec96553_3747_1_1230

@[reducible] noncomputable def ec96553_3747_1_1693 :
    Nat :=
  Nat.add ec96553_3747_1_990 ec96553_3747_1_1171

@[reducible] noncomputable def ec96553_3747_1_1695 :
    Nat :=
  Nat.add ec96553_3747_1_1127 ec96553_3747_1_1101

@[reducible] noncomputable def ec96553_3747_1_1701 :
    Nat :=
  Nat.add ec96553_3747_1_934 ec96553_3747_1_1262

@[reducible] noncomputable def ec96553_3747_1_1706 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1013759)) ec96553_3747_1_1693

@[reducible] noncomputable def ec96553_3747_1_1707 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_1690

@[reducible] noncomputable def ec96553_3747_1_1712 :
    Nat :=
  Nat.add ec96553_3747_1_1143 ec96553_3747_1_1102

@[reducible] noncomputable def ec96553_3747_1_1715 :
    Nat :=
  Nat.add ec96553_3747_1_1026 ec96553_3747_1_1195

@[reducible] noncomputable def ec96553_3747_1_1719 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1701

@[reducible] noncomputable def ec96553_3747_1_1721 :
    Nat :=
  ec96553_3747_1_68 ec96553_3747_1_1695

@[reducible] noncomputable def ec96553_3747_1_1725 :
    Nat :=
  Nat.add ec96553_3747_1_951 ec96553_3747_1_1281

@[reducible] noncomputable def ec96553_3747_1_1734 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8110079)) ec96553_3747_1_1715

@[reducible] noncomputable def ec96553_3747_1_1740 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1712

@[reducible] noncomputable def ec96553_3747_1_1741 :
    Nat :=
  Nat.add ec96553_3747_1_1021 ec96553_3747_1_1266

@[reducible] noncomputable def ec96553_3747_1_1743 :
    Nat :=
  Nat.add ec96553_3747_1_1077 ec96553_3747_1_1228

@[reducible] noncomputable def ec96553_3747_1_1744 :
    Nat :=
  Nat.add ec96553_3747_1_1178 ec96553_3747_1_1131

@[reducible] noncomputable def ec96553_3747_1_1750 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1725

@[reducible] noncomputable def ec96553_3747_1_1757 :
    Nat :=
  ec96553_3747_1_3 ec96553_3747_1_1744

@[reducible] noncomputable def ec96553_3747_1_1760 :
    Nat :=
  ec96553_3747_1_3 ec96553_3747_1_1741

@[reducible] noncomputable def ec96553_3747_1_1761 :
    Nat :=
  ec96553_3747_1_20 ec96553_3747_1_1743

@[reducible] noncomputable def ec96553_3747_1_1763 :
    Nat :=
  Nat.add ec96553_3747_1_1397 ec96553_3747_1_893

@[reducible] noncomputable def ec96553_3747_1_1772 :
    Nat :=
  Nat.add ec96553_3747_1_860 ec96553_3747_1_1418

@[reducible] noncomputable def ec96553_3747_1_1773 :
    Nat :=
  Nat.add ec96553_3747_1_1213 ec96553_3747_1_1147

@[reducible] noncomputable def ec96553_3747_1_1775 :
    Nat :=
  Nat.add ec96553_3747_1_1088 ec96553_3747_1_1280

@[reducible] noncomputable def ec96553_3747_1_1777 :
    Nat :=
  Nat.add ec96553_3747_1_1167 ec96553_3747_1_1196

@[reducible] noncomputable def ec96553_3747_1_1783 :
    Nat :=
  ec96553_3747_1_68 ec96553_3747_1_1773

@[reducible] noncomputable def ec96553_3747_1_1784 :
    Nat :=
  Nat.add ec96553_3747_1_1351 ec96553_3747_1_1037

@[reducible] noncomputable def ec96553_3747_1_1786 :
    Nat :=
  Nat.add ec96553_3747_1_1339 ec96553_3747_1_1061

@[reducible] noncomputable def ec96553_3747_1_1788 :
    Nat :=
  Nat.add ec96553_3747_1_1007 ec96553_3747_1_1375

@[reducible] noncomputable def ec96553_3747_1_1791 :
    Nat :=
  Nat.add ec96553_3747_1_1095 ec96553_3747_1_1318

@[reducible] noncomputable def ec96553_3747_1_1793 :
    Nat :=
  Nat.add ec96553_3747_1_966 ec96553_3747_1_1404

@[reducible] noncomputable def ec96553_3747_1_1794 :
    Nat :=
  Nat.add ec96553_3747_1_1378 ec96553_3747_1_983

@[reducible] noncomputable def ec96553_3747_1_1795 :
    Nat :=
  Nat.add ec96553_3747_1_1247 ec96553_3747_1_1164

@[reducible] noncomputable def ec96553_3747_1_1796 :
    Nat :=
  Nat.add ec96553_3747_1_1439 ec96553_3747_1_911

@[reducible] noncomputable def ec96553_3747_1_1801 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_1777

@[reducible] noncomputable def ec96553_3747_1_1805 :
    Nat :=
  ec96553_3747_1_68 ec96553_3747_1_1775

@[reducible] noncomputable def ec96553_3747_1_1806 :
    Nat :=
  Nat.add ec96553_3747_1_1217 ec96553_3747_1_1243

@[reducible] noncomputable def ec96553_3747_1_1816 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2071986175)) ec96553_3747_1_1788

@[reducible] noncomputable def ec96553_3747_1_1819 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1795

@[reducible] noncomputable def ec96553_3747_1_1820 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 258736127)) ec96553_3747_1_1793

@[reducible] noncomputable def ec96553_3747_1_1821 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_1786

@[reducible] noncomputable def ec96553_3747_1_1822 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1791

@[reducible] noncomputable def ec96553_3747_1_1825 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_1806

@[reducible] noncomputable def ec96553_3747_1_1830 :
    Nat :=
  Nat.add ec96553_3747_1_1246 ec96553_3747_1_1253

@[reducible] noncomputable def ec96553_3747_1_1835 :
    Nat :=
  Nat.add ec96553_3747_1_1467 ec96553_3747_1_921

@[reducible] noncomputable def ec96553_3747_1_1839 :
    Nat :=
  Nat.add ec96553_3747_1_1381 ec96553_3747_1_1135

@[reducible] noncomputable def ec96553_3747_1_1840 :
    Nat :=
  Nat.add ec96553_3747_1_1416 ec96553_3747_1_1081

@[reducible] noncomputable def ec96553_3747_1_1841 :
    Nat :=
  Nat.add ec96553_3747_1_1040 ec96553_3747_1_1445

@[reducible] noncomputable def ec96553_3747_1_1844 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_1830

@[reducible] noncomputable def ec96553_3747_1_1860 :
    Nat :=
  Nat.add ec96553_3747_1_1500 ec96553_3747_1_938

@[reducible] noncomputable def ec96553_3747_1_1861 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1839

@[reducible] noncomputable def ec96553_3747_1_1863 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 517472255)) ec96553_3747_1_1841

@[reducible] noncomputable def ec96553_3747_1_1864 :
    Nat :=
  Nat.add ec96553_3747_1_1316 ec96553_3747_1_1261

@[reducible] noncomputable def ec96553_3747_1_1865 :
    Nat :=
  Nat.add ec96553_3747_1_1415 ec96553_3747_1_1134

@[reducible] noncomputable def ec96553_3747_1_1869 :
    Nat :=
  Nat.add ec96553_3747_1_1389 ec96553_3747_1_1155

@[reducible] noncomputable def ec96553_3747_1_1876 :
    Nat :=
  Nat.add ec96553_3747_1_1305 ec96553_3747_1_1299

@[reducible] noncomputable def ec96553_3747_1_1877 :
    Nat :=
  Nat.add ec96553_3747_1_1286 ec96553_3747_1_1304

@[reducible] noncomputable def ec96553_3747_1_1878 :
    Nat :=
  Nat.add ec96553_3747_1_1358 ec96553_3747_1_1231

@[reducible] noncomputable def ec96553_3747_1_1886 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_1876

@[reducible] noncomputable def ec96553_3747_1_1889 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_1877

@[reducible] noncomputable def ec96553_3747_1_1896 :
    Nat :=
  Nat.add ec96553_3747_1_1342 ec96553_3747_1_1314

@[reducible] noncomputable def ec96553_3747_1_1897 :
    Nat :=
  Nat.add ec96553_3747_1_1311 ec96553_3747_1_1345

@[reducible] noncomputable def ec96553_3747_1_1903 :
    Nat :=
  Nat.add ec96553_3747_1_1058 ec96553_3747_1_1519

@[reducible] noncomputable def ec96553_3747_1_1904 :
    Nat :=
  Nat.add ec96553_3747_1_1456 ec96553_3747_1_1176

@[reducible] noncomputable def ec96553_3747_1_1908 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1896

@[reducible] noncomputable def ec96553_3747_1_1910 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1897

@[reducible] noncomputable def ec96553_3747_1_1913 :
    Nat :=
  Nat.add ec96553_3747_1_1328 ec96553_3747_1_1356

@[reducible] noncomputable def ec96553_3747_1_1914 :
    Nat :=
  Nat.add ec96553_3747_1_1537 ec96553_3747_1_1074

@[reducible] noncomputable def ec96553_3747_1_1918 :
    Nat :=
  Nat.add ec96553_3747_1_1349 ec96553_3747_1_1336

@[reducible] noncomputable def ec96553_3747_1_1920 :
    Nat :=
  Nat.add ec96553_3747_1_1580 ec96553_3747_1_955

@[reducible] noncomputable def ec96553_3747_1_1921 :
    Nat :=
  Nat.add ec96553_3747_1_1396 ec96553_3747_1_1284

@[reducible] noncomputable def ec96553_3747_1_1924 :
    Nat :=
  Nat.add ec96553_3747_1_1044 ec96553_3747_1_1574

@[reducible] noncomputable def ec96553_3747_1_1926 :
    Nat :=
  Nat.add ec96553_3747_1_1428 ec96553_3747_1_1292

@[reducible] noncomputable def ec96553_3747_1_1929 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1913

@[reducible] noncomputable def ec96553_3747_1_1932 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1914

@[reducible] noncomputable def ec96553_3747_1_1933 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1918

@[reducible] noncomputable def ec96553_3747_1_1937 :
    Nat :=
  Nat.add ec96553_3747_1_1487 ec96553_3747_1_1223

@[reducible] noncomputable def ec96553_3747_1_1941 :
    Nat :=
  Nat.add ec96553_3747_1_1280 ec96553_3747_1_1480

@[reducible] noncomputable def ec96553_3747_1_1948 :
    Nat :=
  Nat.add ec96553_3747_1_1104 ec96553_3747_1_1590

@[reducible] noncomputable def ec96553_3747_1_1949 :
    Nat :=
  Nat.add ec96553_3747_1_1457 ec96553_3747_1_1343

@[reducible] noncomputable def ec96553_3747_1_1950 :
    Nat :=
  Nat.add ec96553_3747_1_1530 ec96553_3747_1_1197

@[reducible] noncomputable def ec96553_3747_1_1953 :
    Nat :=
  Nat.add ec96553_3747_1_1266 ec96553_3747_1_1518

@[reducible] noncomputable def ec96553_3747_1_1956 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_1950

@[reducible] noncomputable def ec96553_3747_1_1963 :
    Nat :=
  Nat.add ec96553_3747_1_1437 ec96553_3747_1_1420

@[reducible] noncomputable def ec96553_3747_1_1971 :
    Nat :=
  Nat.add ec96553_3747_1_1577 ec96553_3747_1_1252

@[reducible] noncomputable def ec96553_3747_1_1972 :
    Nat :=
  Nat.add ec96553_3747_1_1472 ec96553_3747_1_1402

@[reducible] noncomputable def ec96553_3747_1_1975 :
    Nat :=
  Nat.add ec96553_3747_1_1404 ec96553_3747_1_1479

@[reducible] noncomputable def ec96553_3747_1_1981 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1963

@[reducible] noncomputable def ec96553_3747_1_1982 :
    Nat :=
  Nat.add ec96553_3747_1_1460 ec96553_3747_1_1446

@[reducible] noncomputable def ec96553_3747_1_1983 :
    Nat :=
  Nat.add ec96553_3747_1_1318 ec96553_3747_1_1560

@[reducible] noncomputable def ec96553_3747_1_1989 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1972

@[reducible] noncomputable def ec96553_3747_1_1990 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_1971

@[reducible] noncomputable def ec96553_3747_1_1993 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_1975

@[reducible] noncomputable def ec96553_3747_1_2001 :
    Nat :=
  Nat.add ec96553_3747_1_1062 ec96553_3747_1_1642

@[reducible] noncomputable def ec96553_3747_1_2004 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_1982

@[reducible] noncomputable def ec96553_3747_1_2006 :
    Nat :=
  Nat.add ec96553_3747_1_1464 ec96553_3747_1_1471

@[reducible] noncomputable def ec96553_3747_1_2010 :
    Nat :=
  Nat.add ec96553_3747_1_1403 ec96553_3747_1_1521

@[reducible] noncomputable def ec96553_3747_1_2014 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_2001

@[reducible] noncomputable def ec96553_3747_1_2017 :
    Nat :=
  Nat.add ec96553_3747_1_1445 ec96553_3747_1_1507

@[reducible] noncomputable def ec96553_3747_1_2019 :
    Nat :=
  Nat.add ec96553_3747_1_1484 ec96553_3747_1_1453

@[reducible] noncomputable def ec96553_3747_1_2021 :
    Nat :=
  Nat.add ec96553_3747_1_1525 ec96553_3747_1_1423

@[reducible] noncomputable def ec96553_3747_1_2023 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2010

theorem ec96553_3747_1_2028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) ec96553_3747_1_50 (ec96553_3747_1_322 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) ec96553_3747_1_50 (ec96553_3747_1_762 g T) (ec96553_3747_1_322 g T) (ec96553_3747_1_1120 g T)

@[reducible] noncomputable def ec96553_3747_1_2031 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2019

@[reducible] noncomputable def ec96553_3747_1_2032 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2021

@[reducible] noncomputable def ec96553_3747_1_2034 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2017

@[reducible] noncomputable def ec96553_3747_1_2036 :
    Nat :=
  Nat.add ec96553_3747_1_1126 ec96553_3747_1_1664

@[reducible] noncomputable def ec96553_3747_1_2039 :
    Nat :=
  Nat.add ec96553_3747_1_1489 ec96553_3747_1_1505

@[reducible] noncomputable def ec96553_3747_1_2040 :
    Nat :=
  Nat.add ec96553_3747_1_1504 ec96553_3747_1_1492

@[reducible] noncomputable def ec96553_3747_1_2041 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2036

@[reducible] noncomputable def ec96553_3747_1_2043 :
    Nat :=
  Nat.add ec96553_3747_1_1520 ec96553_3747_1_1488

@[reducible] noncomputable def ec96553_3747_1_2045 :
    Nat :=
  Nat.add ec96553_3747_1_1440 ec96553_3747_1_1568

@[reducible] noncomputable def ec96553_3747_1_2046 :
    Nat :=
  Nat.add ec96553_3747_1_1106 ec96553_3747_1_1683

@[reducible] noncomputable def ec96553_3747_1_2048 :
    Nat :=
  Nat.add ec96553_3747_1_1512 ec96553_3747_1_1483

@[reducible] noncomputable def ec96553_3747_1_2049 :
    Nat :=
  Nat.add ec96553_3747_1_1552 ec96553_3747_1_1461

@[reducible] noncomputable def ec96553_3747_1_2053 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2040

@[reducible] noncomputable def ec96553_3747_1_2060 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2049

@[reducible] noncomputable def ec96553_3747_1_2061 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2043

@[reducible] noncomputable def ec96553_3747_1_2063 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_2046

@[reducible] noncomputable def ec96553_3747_1_2064 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2045

@[reducible] noncomputable def ec96553_3747_1_2070 :
    Nat :=
  Nat.add ec96553_3747_1_1542 ec96553_3747_1_1511

@[reducible] noncomputable def ec96553_3747_1_2073 :
    Nat :=
  Nat.add ec96553_3747_1_1475 ec96553_3747_1_1586

@[reducible] noncomputable def ec96553_3747_1_2076 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2070

@[reducible] noncomputable def ec96553_3747_1_2077 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2073

@[reducible] noncomputable def ec96553_3747_1_2081 :
    Nat :=
  Nat.add ec96553_3747_1_1573 ec96553_3747_1_1533

@[reducible] noncomputable def ec96553_3747_1_2084 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_2081

@[reducible] noncomputable def ec96553_3747_1_2088 :
    Nat :=
  Nat.add ec96553_3747_1_1864 ec96553_3747_1_878

@[reducible] noncomputable def ec96553_3747_1_2094 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_2088

@[reducible] noncomputable def ec96553_3747_1_2095 :
    Nat :=
  Nat.add ec96553_3747_1_1588 ec96553_3747_1_1571

@[reducible] noncomputable def ec96553_3747_1_2098 :
    Nat :=
  Nat.add ec96553_3747_1_993 ec96553_3747_1_1860

@[reducible] noncomputable def ec96553_3747_1_2100 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_2095

@[reducible] noncomputable def ec96553_3747_1_2103 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec96553_3747_1_2098

@[reducible] noncomputable def ec96553_3747_1_2107 :
    Nat :=
  Nat.add ec96553_3747_1_1207 ec96553_3747_1_1794

@[reducible] noncomputable def ec96553_3747_1_2112 :
    Nat :=
  Nat.add ec96553_3747_1_1240 ec96553_3747_1_1784

@[reducible] noncomputable def ec96553_3747_1_2115 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2107

@[reducible] noncomputable def ec96553_3747_1_2116 :
    Nat :=
  Nat.add ec96553_3747_1_1865 ec96553_3747_1_1097

@[reducible] noncomputable def ec96553_3747_1_2118 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2112

@[reducible] noncomputable def ec96553_3747_1_2126 :
    Nat :=
  Nat.add ec96553_3747_1_1869 ec96553_3747_1_1130

@[reducible] noncomputable def ec96553_3747_1_2127 :
    Nat :=
  ec96553_3747_1_3 ec96553_3747_1_2116

@[reducible] noncomputable def ec96553_3747_1_2130 :
    Nat :=
  Nat.add ec96553_3747_1_1347 ec96553_3747_1_1763

@[reducible] noncomputable def ec96553_3747_1_2134 :
    Nat :=
  ec96553_3747_1_68 ec96553_3747_1_2126

@[reducible] noncomputable def ec96553_3747_1_2138 :
    Nat :=
  Nat.add ec96553_3747_1_1032 ec96553_3747_1_1920

@[reducible] noncomputable def ec96553_3747_1_2140 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2130

@[reducible] noncomputable def ec96553_3747_1_2144 :
    Nat :=
  Nat.add ec96553_3747_1_1272 ec96553_3747_1_1840

@[reducible] noncomputable def ec96553_3747_1_2147 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2138

@[reducible] noncomputable def ec96553_3747_1_2149 :
    Nat :=
  Nat.add ec96553_3747_1_1385 ec96553_3747_1_1796

@[reducible] noncomputable def ec96553_3747_1_2152 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2144

@[reducible] noncomputable def ec96553_3747_1_2155 :
    Nat :=
  Nat.add ec96553_3747_1_1904 ec96553_3747_1_1151

@[reducible] noncomputable def ec96553_3747_1_2156 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2149

@[reducible] noncomputable def ec96553_3747_1_2159 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_2155

@[reducible] noncomputable def ec96553_3747_1_2161 :
    Nat :=
  Nat.add ec96553_3747_1_1425 ec96553_3747_1_1835

@[reducible] noncomputable def ec96553_3747_1_2162 :
    Nat :=
  Nat.add ec96553_3747_1_1878 ec96553_3747_1_1332

@[reducible] noncomputable def ec96553_3747_1_2164 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2162

@[reducible] noncomputable def ec96553_3747_1_2165 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2161

@[reducible] noncomputable def ec96553_3747_1_2167 :
    Nat :=
  Nat.add ec96553_3747_1_1772 ec96553_3747_1_1539

@[reducible] noncomputable def ec96553_3747_1_2175 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_2167

@[reducible] noncomputable def ec96553_3747_1_2178 :
    Nat :=
  Nat.add ec96553_3747_1_1926 ec96553_3747_1_1348

@[reducible] noncomputable def ec96553_3747_1_2180 :
    Nat :=
  Nat.add ec96553_3747_1_1921 ec96553_3747_1_1376

@[reducible] noncomputable def ec96553_3747_1_2185 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2180

@[reducible] noncomputable def ec96553_3747_1_2186 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2178

@[reducible] noncomputable def ec96553_3747_1_2196 :
    Nat :=
  Nat.add ec96553_3747_1_1949 ec96553_3747_1_1395

@[reducible] noncomputable def ec96553_3747_1_2199 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2196

@[reducible] noncomputable def ec96553_3747_1_2200 :
    Nat :=
  Nat.add ec96553_3747_1_1450 ec96553_3747_1_1941

@[reducible] noncomputable def ec96553_3747_1_2207 :
    Nat :=
  ec96553_3747_1_82 ec96553_3747_1_2200

@[reducible] noncomputable def ec96553_3747_1_2210 :
    Nat :=
  Nat.add ec96553_3747_1_1801 ec96553_3747_1_1640

@[reducible] noncomputable def ec96553_3747_1_2214 :
    Nat :=
  Nat.add ec96553_3747_1_1825 ec96553_3747_1_1637

@[reducible] noncomputable def ec96553_3747_1_2217 :
    Nat :=
  Nat.add ec96553_3747_1_1506 ec96553_3747_1_1953

@[reducible] noncomputable def ec96553_3747_1_2220 :
    Nat :=
  Nat.add ec96553_3747_1_2006 ec96553_3747_1_1426

@[reducible] noncomputable def ec96553_3747_1_2221 :
    Nat :=
  Nat.add ec96553_3747_1_1760 ec96553_3747_1_1707

@[reducible] noncomputable def ec96553_3747_1_2222 :
    Nat :=
  Nat.add ec96553_3747_1_1757 ec96553_3747_1_1706

@[reducible] noncomputable def ec96553_3747_1_2224 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2217

@[reducible] noncomputable def ec96553_3747_1_2225 :
    Nat :=
  Nat.add ec96553_3747_1_1616 ec96553_3747_1_1889

@[reducible] noncomputable def ec96553_3747_1_2226 :
    Nat :=
  ec96553_3747_1_19 ec96553_3747_1_2220

@[reducible] noncomputable def ec96553_3747_1_2227 :
    Nat :=
  Nat.add ec96553_3747_1_1844 ec96553_3747_1_1662

@[reducible] noncomputable def ec96553_3747_1_2231 :
    Nat :=
  Nat.add ec96553_3747_1_1621 ec96553_3747_1_1910

@[reducible] noncomputable def ec96553_3747_1_2233 :
    Nat :=
  Nat.add ec96553_3747_1_1805 ec96553_3747_1_1719

@[reducible] noncomputable def ec96553_3747_1_2235 :
    Nat :=
  Nat.add ec96553_3747_1_1783 ec96553_3747_1_1734

@[reducible] noncomputable def ec96553_3747_1_2238 :
    Nat :=
  Nat.add ec96553_3747_1_1540 ec96553_3747_1_1983

@[reducible] noncomputable def ec96553_3747_1_2240 :
    Nat :=
  Nat.add ec96553_3747_1_2039 ec96553_3747_1_1452

@[reducible] noncomputable def ec96553_3747_1_2242 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2238

@[reducible] noncomputable def ec96553_3747_1_2244 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2240

@[reducible] noncomputable def ec96553_3747_1_2245 :
    Nat :=
  Nat.add ec96553_3747_1_1761 ec96553_3747_1_1822

@[reducible] noncomputable def ec96553_3747_1_2246 :
    Nat :=
  Nat.add ec96553_3747_1_1646 ec96553_3747_1_1929

@[reducible] noncomputable def ec96553_3747_1_2283 :
    Nat :=
  Nat.add ec96553_3747_1_1903 ec96553_3747_1_2014

@[reducible] noncomputable def ec96553_3747_1_2288 :
    Nat :=
  Nat.add ec96553_3747_1_1863 ec96553_3747_1_2061

@[reducible] noncomputable def ec96553_3747_1_2292 :
    Nat :=
  Nat.add ec96553_3747_1_1989 ec96553_3747_1_1937

@[reducible] noncomputable def ec96553_3747_1_2294 :
    Nat :=
  Nat.add ec96553_3747_1_1684 ec96553_3747_1_2127

@[reducible] noncomputable def ec96553_3747_1_2301 :
    Nat :=
  Nat.add ec96553_3747_1_1721 ec96553_3747_1_2134

@[reducible] noncomputable def ec96553_3747_1_2304 :
    Nat :=
  Nat.add ec96553_3747_1_1981 ec96553_3747_1_2004

@[reducible] noncomputable def ec96553_3747_1_2305 :
    Nat :=
  Nat.add ec96553_3747_1_1948 ec96553_3747_1_2041

@[reducible] noncomputable def ec96553_3747_1_2308 :
    Nat :=
  Nat.add ec96553_3747_1_2031 ec96553_3747_1_1993

@[reducible] noncomputable def ec96553_3747_1_2309 :
    Nat :=
  Nat.add ec96553_3747_1_1956 ec96553_3747_1_2064

@[reducible] noncomputable def ec96553_3747_1_2313 :
    Nat :=
  Nat.add ec96553_3747_1_2060 ec96553_3747_1_1990

@[reducible] noncomputable def ec96553_3747_1_2314 :
    Nat :=
  Nat.add ec96553_3747_1_2103 ec96553_3747_1_1908

@[reducible] noncomputable def ec96553_3747_1_2318 :
    Nat :=
  Nat.add ec96553_3747_1_2159 ec96553_3747_1_1819

@[reducible] noncomputable def ec96553_3747_1_2321 :
    Nat :=
  Nat.add ec96553_3747_1_2023 ec96553_3747_1_2048

@[reducible] noncomputable def ec96553_3747_1_2324 :
    Nat :=
  Nat.add ec96553_3747_1_2053 ec96553_3747_1_2032

@[reducible] noncomputable def ec96553_3747_1_2329 :
    Nat :=
  Nat.add ec96553_3747_1_1821 ec96553_3747_1_2164

@[reducible] noncomputable def ec96553_3747_1_2332 :
    Nat :=
  Nat.add ec96553_3747_1_2034 ec96553_3747_1_2076

@[reducible] noncomputable def ec96553_3747_1_2333 :
    Nat :=
  Nat.add ec96553_3747_1_2147 ec96553_3747_1_1933

@[reducible] noncomputable def ec96553_3747_1_2345 :
    Nat :=
  Nat.add ec96553_3747_1_2186 ec96553_3747_1_1924

@[reducible] noncomputable def ec96553_3747_1_2347 :
    Nat :=
  Nat.add ec96553_3747_1_2077 ec96553_3747_1_2100

@[reducible] noncomputable def ec96553_3747_1_2350 :
    Nat :=
  Nat.add ec96553_3747_1_1750 ec96553_3747_1_2242

@[reducible] noncomputable def ec96553_3747_1_2357 :
    Nat :=
  Nat.add ec96553_3747_1_2224 ec96553_3747_1_1886

@[reducible] noncomputable def ec96553_3747_1_2361 :
    Nat :=
  Nat.add ec96553_3747_1_2244 ec96553_3747_1_1861

@[reducible] noncomputable def ec96553_3747_1_2363 :
    Nat :=
  Nat.add ec96553_3747_1_2118 ec96553_3747_1_2140

@[reducible] noncomputable def ec96553_3747_1_2367 :
    Nat :=
  Nat.add ec96553_3747_1_2115 ec96553_3747_1_2156

@[reducible] noncomputable def ec96553_3747_1_2369 :
    Nat :=
  Nat.add ec96553_3747_1_2175 ec96553_3747_1_2094

@[reducible] noncomputable def ec96553_3747_1_2379 :
    Nat :=
  Nat.add ec96553_3747_1_2152 ec96553_3747_1_2165

@[reducible] noncomputable def ec96553_3747_1_2380 :
    Nat :=
  Nat.add ec96553_3747_1_2063 ec96553_3747_1_2226

@[reducible] noncomputable def ec96553_3747_1_2397 :
    Nat :=
  Nat.add ec96553_3747_1_1816 ec96553_3747_1_2304

@[reducible] noncomputable def ec96553_3747_1_2400 :
    Nat :=
  Nat.add ec96553_3747_1_2185 ec96553_3747_1_2199

@[reducible] noncomputable def ec96553_3747_1_2406 :
    Nat :=
  Nat.add ec96553_3747_1_1740 ec96553_3747_1_2318

@[reducible] noncomputable def ec96553_3747_1_2407 :
    Nat :=
  Nat.add ec96553_3747_1_1820 ec96553_3747_1_2308

@[reducible] noncomputable def ec96553_3747_1_2414 :
    Nat :=
  Nat.add ec96553_3747_1_1932 ec96553_3747_1_2301

@[reducible] noncomputable def ec96553_3747_1_2424 :
    Nat :=
  Nat.add ec96553_3747_1_2222 ec96553_3747_1_2221

@[reducible] noncomputable def ec96553_3747_1_2429 :
    Nat :=
  Nat.add ec96553_3747_1_2084 ec96553_3747_1_2294

@[reducible] noncomputable def ec96553_3747_1_2431 :
    Nat :=
  Nat.add ec96553_3747_1_2235 ec96553_3747_1_2233

@[reducible] noncomputable def ec96553_3747_1_2458 :
    Nat :=
  Nat.add ec96553_3747_1_2207 ec96553_3747_1_2314

@[reducible] noncomputable def ec96553_3747_1_2470 :
    Nat :=
  Nat.add ec96553_3747_1_2245 ec96553_3747_1_2350

@[reducible] noncomputable def ec96553_3747_1_2472 :
    Nat :=
  Nat.add ec96553_3747_1_2225 ec96553_3747_1_2367

@[reducible] noncomputable def ec96553_3747_1_2477 :
    Nat :=
  Nat.add ec96553_3747_1_2231 ec96553_3747_1_2363

@[reducible] noncomputable def ec96553_3747_1_2480 :
    Nat :=
  Nat.add ec96553_3747_1_2292 ec96553_3747_1_2321

@[reducible] noncomputable def ec96553_3747_1_2486 :
    Nat :=
  Nat.add ec96553_3747_1_2288 ec96553_3747_1_2332

@[reducible] noncomputable def ec96553_3747_1_2489 :
    Nat :=
  Nat.add ec96553_3747_1_2324 ec96553_3747_1_2309

@[reducible] noncomputable def ec96553_3747_1_2490 :
    Nat :=
  Nat.add ec96553_3747_1_2246 ec96553_3747_1_2379

@[reducible] noncomputable def ec96553_3747_1_2501 :
    Nat :=
  Nat.add ec96553_3747_1_2313 ec96553_3747_1_2347

@[reducible] noncomputable def ec96553_3747_1_2504 :
    Nat :=
  Nat.add ec96553_3747_1_2369 ec96553_3747_1_2283

@[reducible] noncomputable def ec96553_3747_1_2506 :
    Nat :=
  Nat.add ec96553_3747_1_2329 ec96553_3747_1_2345

@[reducible] noncomputable def ec96553_3747_1_2513 :
    Nat :=
  Nat.add ec96553_3747_1_2333 ec96553_3747_1_2361

@[reducible] noncomputable def ec96553_3747_1_2520 :
    Nat :=
  Nat.add ec96553_3747_1_2400 ec96553_3747_1_2305

@[reducible] noncomputable def ec96553_3747_1_2526 :
    Nat :=
  Nat.add ec96553_3747_1_2357 ec96553_3747_1_2380

@[reducible] noncomputable def ec96553_3747_1_2552 :
    Nat :=
  Nat.add ec96553_3747_1_2210 ec96553_3747_1_2472

@[reducible] noncomputable def ec96553_3747_1_2557 :
    Nat :=
  Nat.add ec96553_3747_1_2214 ec96553_3747_1_2477

@[reducible] noncomputable def ec96553_3747_1_2562 :
    Nat :=
  Nat.add ec96553_3747_1_2227 ec96553_3747_1_2490

@[reducible] noncomputable def ec96553_3747_1_2590 :
    Nat :=
  Nat.add ec96553_3747_1_2414 ec96553_3747_1_2431

@[reducible] noncomputable def ec96553_3747_1_2595 :
    Nat :=
  Nat.add ec96553_3747_1_2429 ec96553_3747_1_2424

@[reducible] noncomputable def ec96553_3747_1_2612 :
    Nat :=
  Nat.add ec96553_3747_1_2406 ec96553_3747_1_2470

@[reducible] noncomputable def ec96553_3747_1_2629 :
    Nat :=
  Nat.add ec96553_3747_1_2397 ec96553_3747_1_2480

@[reducible] noncomputable def ec96553_3747_1_2631 :
    Nat :=
  Nat.add ec96553_3747_1_2407 ec96553_3747_1_2489

@[reducible] noncomputable def ec96553_3747_1_2655 :
    Nat :=
  Nat.add ec96553_3747_1_2458 ec96553_3747_1_2504

theorem ec96553_3747_1_2673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)

theorem ec96553_3747_1_2675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)

theorem ec96553_3747_1_2677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)

theorem ec96553_3747_1_2682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)

theorem ec96553_3747_1_2688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2674 g T a)

@[reducible] noncomputable def ec96553_3747_1_2716 :
    Nat :=
  Nat.add ec96553_3747_1_2486 ec96553_3747_1_2501

@[reducible] noncomputable def ec96553_3747_1_2728 :
    Nat :=
  Nat.add ec96553_3747_1_2526 ec96553_3747_1_2506

@[reducible] noncomputable def ec96553_3747_1_2729 :
    Nat :=
  Nat.add ec96553_3747_1_2513 ec96553_3747_1_2520

theorem ec96553_3747_1_2730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)

theorem ec96553_3747_1_2732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)

theorem ec96553_3747_1_2733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)

theorem ec96553_3747_1_2734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)

theorem ec96553_3747_1_2735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2731 g T a)

theorem ec96553_3747_1_2751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)

theorem ec96553_3747_1_2752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)

theorem ec96553_3747_1_2753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)

theorem ec96553_3747_1_2754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)

theorem ec96553_3747_1_2756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2755 g T a)

@[reducible] noncomputable def ec96553_3747_1_2792 :
    Nat :=
  Nat.add ec96553_3747_1_2557 ec96553_3747_1_2629

@[reducible] noncomputable def ec96553_3747_1_2795 :
    Nat :=
  Nat.add ec96553_3747_1_2552 ec96553_3747_1_2631

@[reducible] noncomputable def ec96553_3747_1_2798 :
    Nat :=
  Nat.add ec96553_3747_1_2590 ec96553_3747_1_2655

@[reducible] noncomputable def ec96553_3747_1_2800 :
    Nat :=
  Nat.add ec96553_3747_1_2562 ec96553_3747_1_2716

@[reducible] noncomputable def ec96553_3747_1_2804 :
    Nat :=
  Nat.add ec96553_3747_1_2595 ec96553_3747_1_2728

@[reducible] noncomputable def ec96553_3747_1_2807 :
    Nat :=
  Nat.add ec96553_3747_1_2612 ec96553_3747_1_2729

theorem ec96553_3747_1_2816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_810 (ec96553_3747_1_2644 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_810 (ec96553_3747_1_979 g T) (ec96553_3747_1_2644 g T a) (ec96553_3747_1_2673 g T a)

theorem ec96553_3747_1_2823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_848 (ec96553_3747_1_2718 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_848 (ec96553_3747_1_762 g T) (ec96553_3747_1_2718 g T a) (ec96553_3747_1_2730 g T a)

theorem ec96553_3747_1_2824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_848) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_848 (ec96553_3747_1_762 g T) (ec96553_3747_1_2718 g T a) (ec96553_3747_1_2730 g T a)

theorem ec96553_3747_1_2825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_868) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_868 (ec96553_3747_1_762 g T) (ec96553_3747_1_2722 g T a) (ec96553_3747_1_2751 g T a)

theorem ec96553_3747_1_2826 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_868 (ec96553_3747_1_2722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_868 (ec96553_3747_1_762 g T) (ec96553_3747_1_2722 g T a) (ec96553_3747_1_2751 g T a)

theorem ec96553_3747_1_2833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_788 (ec96553_3747_1_2632 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_788 (ec96553_3747_1_762 g T) (ec96553_3747_1_2632 g T a) (ec96553_3747_1_2816 g T a)

theorem ec96553_3747_1_2839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_811 (ec96553_3747_1_2666 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_811 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2666 g T a) (ec96553_3747_1_2823 g T a)

theorem ec96553_3747_1_2842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_837 (ec96553_3747_1_2719 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_837 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2719 g T a) (ec96553_3747_1_2826 g T a)

theorem ec96553_3747_1_2844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_541 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_837) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_837 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2719 g T a) (ec96553_3747_1_2826 g T a)

theorem ec96553_3747_1_2866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_767 (ec96553_3747_1_2608 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_767 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2608 g T a) (ec96553_3747_1_2833 g T a)

theorem ec96553_3747_1_2868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_541 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_767) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_767 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2608 g T a) (ec96553_3747_1_2833 g T a)

theorem ec96553_3747_1_2873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a))) (Nat.mul (nat_lit 16) ec96553_3747_1_1557) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1557 (nat_lit 16) (ec96553_3747_1_2733 g T a ec96553_3747_1_811 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2666 g T a) (ec96553_3747_1_2823 g T a))

theorem ec96553_3747_1_2874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_541 g T a)) (Nat.mul (nat_lit 2) ec96553_3747_1_1555) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2745 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1555 (nat_lit 2) (ec96553_3747_1_2734 g T a ec96553_3747_1_811 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2666 g T a) (ec96553_3747_1_2823 g T a))

theorem ec96553_3747_1_2881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_541 g T a))) (Nat.mul (nat_lit 8) ec96553_3747_1_1579) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1579 (nat_lit 8) (ec96553_3747_1_2844 g T a)

theorem ec96553_3747_1_2896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_947 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_789) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_789 (ec96553_3747_1_947 g T) (ec96553_3747_1_2648 g T a) (ec96553_3747_1_2839 g T a)

theorem ec96553_3747_1_2897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_947 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_789) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_789 (ec96553_3747_1_947 g T) (ec96553_3747_1_2648 g T a) (ec96553_3747_1_2839 g T a)

theorem ec96553_3747_1_2898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_789 (ec96553_3747_1_2648 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_789 (ec96553_3747_1_947 g T) (ec96553_3747_1_2648 g T a) (ec96553_3747_1_2839 g T a)

theorem ec96553_3747_1_2906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_541 g T a))) (Nat.mul (nat_lit 8) ec96553_3747_1_1501) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1501 (nat_lit 8) (ec96553_3747_1_2868 g T a)

theorem ec96553_3747_1_2915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a))) (Nat.mul (nat_lit 16) ec96553_3747_1_1557) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9393373408) ec96553_3747_1_858 (Nat.add (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 16) ec96553_3747_1_1557) ec96553_3747_1_1574)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a)) ec96553_3747_1_1574 (Nat.mul (nat_lit 16) ec96553_3747_1_1557) (ec96553_3747_1_2824 g T a)

theorem ec96553_3747_1_2917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_809 (ec96553_3747_1_2662 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_809 (ec96553_3747_1_947 g T) (ec96553_3747_1_2662 g T a) (ec96553_3747_1_2842 g T a)

theorem ec96553_3747_1_2931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_756 (ec96553_3747_1_2599 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_756 (ec96553_3747_1_947 g T) (ec96553_3747_1_2599 g T a) (ec96553_3747_1_2866 g T a)

theorem ec96553_3747_1_2939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_561 g T a)) (Nat.mul (nat_lit 8) ec96553_3747_1_1579) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18782552352) ec96553_3747_1_894 (Nat.add (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1579) ec96553_3747_1_1590)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) ec96553_3747_1_1590 (Nat.mul (nat_lit 8) ec96553_3747_1_1579) (ec96553_3747_1_2825 g T a)

theorem ec96553_3747_1_2956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1363 g T) ec96553_3747_1_1197 → @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1530 ec96553_3747_1_1197) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_947 g T) (ec96553_3747_1_1363 g T) ec96553_3747_1_1530 ec96553_3747_1_1197 (ec96553_3747_1_2896 g T a)

theorem ec96553_3747_1_2976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_775) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_775 ec96553_3747_1_85 (ec96553_3747_1_2642 g T a) (ec96553_3747_1_2898 g T a)

theorem ec96553_3747_1_2977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_775 (ec96553_3747_1_2642 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_775 ec96553_3747_1_85 (ec96553_3747_1_2642 g T a) (ec96553_3747_1_2898 g T a)

theorem ec96553_3747_1_2978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_775) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_775 ec96553_3747_1_85 (ec96553_3747_1_2642 g T a) (ec96553_3747_1_2898 g T a)

theorem ec96553_3747_1_2987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_784 (ec96553_3747_1_2652 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_784 ec96553_3747_1_85 (ec96553_3747_1_2652 g T a) (ec96553_3747_1_2917 g T a)

theorem ec96553_3747_1_2993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_718 (ec96553_3747_1_2583 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_718 ec96553_3747_1_85 (ec96553_3747_1_2583 g T a) (ec96553_3747_1_2931 g T a)

theorem ec96553_3747_1_3017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_160 ec96553_3747_1_1423 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1525 ec96553_3747_1_1423) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2740 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1525 ec96553_3747_1_1423 (ec96553_3747_1_2976 g T a)

theorem ec96553_3747_1_3037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_748) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_748 (ec96553_3747_1_559 g) (ec96553_3747_1_2637 g T a) (ec96553_3747_1_2977 g T a)

theorem ec96553_3747_1_3038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_748 (ec96553_3747_1_2637 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_748 (ec96553_3747_1_559 g) (ec96553_3747_1_2637 g T a) (ec96553_3747_1_2977 g T a)

theorem ec96553_3747_1_3039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_748) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_748 (ec96553_3747_1_559 g) (ec96553_3747_1_2637 g T a) (ec96553_3747_1_2977 g T a)

theorem ec96553_3747_1_3047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_710 (ec96553_3747_1_2554 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_710 (ec96553_3747_1_559 g) (ec96553_3747_1_2554 g T a) (ec96553_3747_1_2993 g T a)

theorem ec96553_3747_1_3061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_763 (ec96553_3747_1_2641 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_763 (ec96553_3747_1_559 g) (ec96553_3747_1_2641 g T a) (ec96553_3747_1_2987 g T a)

theorem ec96553_3747_1_3062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1573 ec96553_3747_1_1533) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_762 g T) (ec96553_3747_1_947 g T) ec96553_3747_1_1573 ec96553_3747_1_1533 (ec96553_3747_1_2733 g T a ec96553_3747_1_848 (ec96553_3747_1_762 g T) (ec96553_3747_1_2718 g T a) (ec96553_3747_1_2730 g T a)) (ec96553_3747_1_2897 g T a)

theorem ec96553_3747_1_3075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1504 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2741 g T a (ec96553_3747_1_559 g) ec96553_3747_1_1504 (ec96553_3747_1_3037 g T a)

theorem ec96553_3747_1_3080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1953 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1506 ec96553_3747_1_1953) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2740 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1506 ec96553_3747_1_1953 (ec96553_3747_1_3039 g T a)

theorem ec96553_3747_1_3100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_692 (ec96553_3747_1_2531 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_692 (ec96553_3747_1_593 g) (ec96553_3747_1_2531 g T a) (ec96553_3747_1_3047 g T a)

theorem ec96553_3747_1_3106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_726 (ec96553_3747_1_2610 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_726 (ec96553_3747_1_593 g) (ec96553_3747_1_2610 g T a) (ec96553_3747_1_3038 g T a)

theorem ec96553_3747_1_3107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_726 (ec96553_3747_1_593 g) (ec96553_3747_1_2610 g T a) (ec96553_3747_1_3038 g T a)

theorem ec96553_3747_1_3108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_726 (ec96553_3747_1_593 g) (ec96553_3747_1_2610 g T a) (ec96553_3747_1_3038 g T a)

theorem ec96553_3747_1_3121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1492 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1504 ec96553_3747_1_1492) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1504 ec96553_3747_1_1492 (ec96553_3747_1_3075 g T a)

theorem ec96553_3747_1_3125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_755 (ec96553_3747_1_2635 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_755 (ec96553_3747_1_593 g) (ec96553_3747_1_2635 g T a) (ec96553_3747_1_3061 g T a)

theorem ec96553_3747_1_3142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9393373408) ec96553_3747_1_858 (Nat.add (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 16) ec96553_3747_1_1557) ec96553_3747_1_1574)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2915 g T a (ec96553_3747_1_2873 g T a)

theorem ec96553_3747_1_3143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9393373408) ec96553_3747_1_858 (Nat.add (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 16) ec96553_3747_1_1557) ec96553_3747_1_1574)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3142 g T a (nat_lit 0)

theorem ec96553_3747_1_3144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3143 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_3145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (Nat.add ec96553_3747_1_2795 ec96553_3747_1_2804) Bool.true → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_3747_1_541 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3144 g T a Bool.true

theorem ec96553_3747_1_3158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_1453 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1484 ec96553_3747_1_1453) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1484 ec96553_3747_1_1453 (ec96553_3747_1_3108 g T a)

theorem ec96553_3747_1_3164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_664 (ec96553_3747_1_2516 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_664 (ec96553_3747_1_713 g) (ec96553_3747_1_2516 g T a) (ec96553_3747_1_3100 g T a)

theorem ec96553_3747_1_3176 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18782552352) ec96553_3747_1_894 (Nat.add (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1579) ec96553_3747_1_1590)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2939 g T a (ec96553_3747_1_2881 g T a)

theorem ec96553_3747_1_3177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18782552352) ec96553_3747_1_894 (Nat.add (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1579) ec96553_3747_1_1590)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3176 g T a (nat_lit 2)

theorem ec96553_3747_1_3178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3177 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_3179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (Nat.add ec96553_3747_1_2800 ec96553_3747_1_2807) Bool.true → @LE.le.{0} Real Real.instLE (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3178 g T a Bool.true

theorem ec96553_3747_1_3183 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_709) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_709 ec96553_3747_1_87 (ec96553_3747_1_2603 g T a) (ec96553_3747_1_3106 g T a)

theorem ec96553_3747_1_3184 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_709) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_709 ec96553_3747_1_87 (ec96553_3747_1_2603 g T a) (ec96553_3747_1_3106 g T a)

theorem ec96553_3747_1_3185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_709 (ec96553_3747_1_2603 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_709 ec96553_3747_1_87 (ec96553_3747_1_2603 g T a) (ec96553_3747_1_3106 g T a)

theorem ec96553_3747_1_3201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_720) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_720 ec96553_3747_1_87 (ec96553_3747_1_2627 g T a) (ec96553_3747_1_3125 g T a)

theorem ec96553_3747_1_3203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_720 (ec96553_3747_1_2627 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_720 ec96553_3747_1_87 (ec96553_3747_1_2627 g T a) (ec96553_3747_1_3125 g T a)

theorem ec96553_3747_1_3217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_648 (ec96553_3747_1_2492 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_648 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2492 g T a) (ec96553_3747_1_3164 g T a)

theorem ec96553_3747_1_3243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_689) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_689 (ec96553_3747_1_713 g) (ec96553_3747_1_2593 g T a) (ec96553_3747_1_3185 g T a)

theorem ec96553_3747_1_3244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_689 (ec96553_3747_1_2593 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_689 (ec96553_3747_1_713 g) (ec96553_3747_1_2593 g T a) (ec96553_3747_1_3185 g T a)

theorem ec96553_3747_1_3245 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_689) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_689 (ec96553_3747_1_713 g) (ec96553_3747_1_2593 g T a) (ec96553_3747_1_3185 g T a)

theorem ec96553_3747_1_3268 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_624 (ec96553_3747_1_2473 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_624 ec96553_3747_1_89 (ec96553_3747_1_2473 g T a) (ec96553_3747_1_3217 g T a)

theorem ec96553_3747_1_3281 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_706 (ec96553_3747_1_2602 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_706 (ec96553_3747_1_713 g) (ec96553_3747_1_2602 g T a) (ec96553_3747_1_3203 g T a)

theorem ec96553_3747_1_3283 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_706) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_706 (ec96553_3747_1_713 g) (ec96553_3747_1_2602 g T a) (ec96553_3747_1_3203 g T a)

theorem ec96553_3747_1_3290 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_87) ec96553_3747_1_1471 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87)) (Nat.add ec96553_3747_1_1464 ec96553_3747_1_1471) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2742 g T a (ec96553_3747_1_713 g) ec96553_3747_1_87 ec96553_3747_1_1464 ec96553_3747_1_1471 (ec96553_3747_1_3245 g T a)

theorem ec96553_3747_1_3318 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_670) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_670 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2560 g T a) (ec96553_3747_1_3244 g T a)

theorem ec96553_3747_1_3319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_670 (ec96553_3747_1_2560 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_670 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2560 g T a) (ec96553_3747_1_3244 g T a)

theorem ec96553_3747_1_3320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_670) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_670 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2560 g T a) (ec96553_3747_1_3244 g T a)

theorem ec96553_3747_1_3343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_613 (ec96553_3747_1_2449 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_613 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2449 g T a) (ec96553_3747_1_3268 g T a)

theorem ec96553_3747_1_3349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_87) ec96553_3747_1_1505 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87)) (Nat.add ec96553_3747_1_1489 ec96553_3747_1_1505) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2756 g T a (ec96553_3747_1_713 g) ec96553_3747_1_87 ec96553_3747_1_1489 ec96553_3747_1_1505 (ec96553_3747_1_3283 g T a)

theorem ec96553_3747_1_3364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_695 (ec96553_3747_1_2587 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_695 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2587 g T a) (ec96553_3747_1_3281 g T a)

theorem ec96553_3747_1_3376 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_164 ec96553_3747_1_911 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1439 ec96553_3747_1_911) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2737 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_1439 ec96553_3747_1_911 (ec96553_3747_1_3320 g T a)

theorem ec96553_3747_1_3377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1568 → @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1440 ec96553_3747_1_1568) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2740 g T a (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1440 ec96553_3747_1_1568 (ec96553_3747_1_3318 g T a)

theorem ec96553_3747_1_3395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_587 (ec96553_3747_1_2438 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_587 (ec96553_3747_1_462 g) (ec96553_3747_1_2438 g T a) (ec96553_3747_1_3343 g T a)

theorem ec96553_3747_1_3406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1113 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_655) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_655 (ec96553_3747_1_1113 g) (ec96553_3747_1_2525 g T a) (ec96553_3747_1_3319 g T a)

theorem ec96553_3747_1_3407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_655 (ec96553_3747_1_2525 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_655 (ec96553_3747_1_1113 g) (ec96553_3747_1_2525 g T a) (ec96553_3747_1_3319 g T a)

theorem ec96553_3747_1_3408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_1113 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_655) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_655 (ec96553_3747_1_1113 g) (ec96553_3747_1_2525 g T a) (ec96553_3747_1_3319 g T a)

theorem ec96553_3747_1_3437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_672 (ec96553_3747_1_2550 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_672 (ec96553_3747_1_1113 g) (ec96553_3747_1_2550 g T a) (ec96553_3747_1_3364 g T a)

theorem ec96553_3747_1_3438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_1113 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_672) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_672 (ec96553_3747_1_1113 g) (ec96553_3747_1_2550 g T a) (ec96553_3747_1_3364 g T a)

theorem ec96553_3747_1_3447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) ec96553_3747_1_1292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g))) (Nat.add ec96553_3747_1_1428 ec96553_3747_1_1292) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2742 g T a (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g) ec96553_3747_1_1428 ec96553_3747_1_1292 (ec96553_3747_1_3406 g T a)

theorem ec96553_3747_1_3451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_568 (ec96553_3747_1_2427 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_568 (ec96553_3747_1_91 g) (ec96553_3747_1_2427 g T a) (ec96553_3747_1_3395 g T a)

theorem ec96553_3747_1_3463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_635 (ec96553_3747_1_2517 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_635 ec96553_3747_1_89 (ec96553_3747_1_2517 g T a) (ec96553_3747_1_3407 g T a)

theorem ec96553_3747_1_3464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_635) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_635 ec96553_3747_1_89 (ec96553_3747_1_2517 g T a) (ec96553_3747_1_3407 g T a)

theorem ec96553_3747_1_3465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_635) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_635 ec96553_3747_1_89 (ec96553_3747_1_2517 g T a) (ec96553_3747_1_3407 g T a)

theorem ec96553_3747_1_3492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_554 (ec96553_3747_1_2409 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_554 (ec96553_3747_1_83 g) (ec96553_3747_1_2409 g T a) (ec96553_3747_1_3451 g T a)

theorem ec96553_3747_1_3503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_654 (ec96553_3747_1_2532 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_654 ec96553_3747_1_89 (ec96553_3747_1_2532 g T a) (ec96553_3747_1_3437 g T a)

theorem ec96553_3747_1_3506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89)) ec96553_3747_1_1404 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2741 g T a ec96553_3747_1_89 ec96553_3747_1_1404 (ec96553_3747_1_3465 g T a)

theorem ec96553_3747_1_3507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1404) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2745 g T a ec96553_3747_1_89 ec96553_3747_1_1404 (nat_lit 2) (ec96553_3747_1_3465 g T a)

theorem ec96553_3747_1_3508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1400) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a ec96553_3747_1_89 ec96553_3747_1_1400 (nat_lit 10) (ec96553_3747_1_3464 g T a)

theorem ec96553_3747_1_3519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_608) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_608 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2498 g T a) (ec96553_3747_1_3463 g T a)

theorem ec96553_3747_1_3520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_997 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_608) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_608 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2498 g T a) (ec96553_3747_1_3463 g T a)

theorem ec96553_3747_1_3521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_608 (ec96553_3747_1_2498 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_608 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2498 g T a) (ec96553_3747_1_3463 g T a)

theorem ec96553_3747_1_3540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_535 (ec96553_3747_1_2391 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_535 (ec96553_3747_1_154 T) (ec96553_3747_1_2391 g T a) (ec96553_3747_1_3492 g T a)

theorem ec96553_3747_1_3555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1415 ec96553_3747_1_1134) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2742 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1415 ec96553_3747_1_1134 (ec96553_3747_1_3508 g T a)

theorem ec96553_3747_1_3557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_87 ec96553_3747_1_1479 → @Eq.{1} Real ec96553_3747_1_87 ec96553_3747_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1404 ec96553_3747_1_1479) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a ec96553_3747_1_134 ec96553_3747_1_87 ec96553_3747_1_1404 ec96553_3747_1_1479 (ec96553_3747_1_3506 g T a)

theorem ec96553_3747_1_3569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_627 (ec96553_3747_1_2512 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_627 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2512 g T a) (ec96553_3747_1_3503 g T a)

theorem ec96553_3747_1_3571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_983 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1378 ec96553_3747_1_983) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2737 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1378 ec96553_3747_1_983 (ec96553_3747_1_3519 g T a)

theorem ec96553_3747_1_3574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1796 → @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1385 ec96553_3747_1_1796) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2740 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1385 ec96553_3747_1_1796 (ec96553_3747_1_3520 g T a)

theorem ec96553_3747_1_3585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_596 (ec96553_3747_1_2460 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_596 (ec96553_3747_1_1221 g) (ec96553_3747_1_2460 g T a) (ec96553_3747_1_3521 g T a)

theorem ec96553_3747_1_3586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1221 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_596) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_596 (ec96553_3747_1_1221 g) (ec96553_3747_1_2460 g T a) (ec96553_3747_1_3521 g T a)

theorem ec96553_3747_1_3587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_1221 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_596) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_596 (ec96553_3747_1_1221 g) (ec96553_3747_1_2460 g T a) (ec96553_3747_1_3521 g T a)

theorem ec96553_3747_1_3594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_508 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2337 g T a) (ec96553_3747_1_3540 g T a)

theorem ec96553_3747_1_3598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_508 (ec96553_3747_1_2337 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_508 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2337 g T a) (ec96553_3747_1_3540 g T a)

theorem ec96553_3747_1_3620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1440 ec96553_3747_1_1568) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3377 g T a (ec96553_3747_1_2874 g T a)

theorem ec96553_3747_1_3623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1358 ec96553_3747_1_1231) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2742 g T a (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T) ec96553_3747_1_1358 ec96553_3747_1_1231 (ec96553_3747_1_3586 g T a)

theorem ec96553_3747_1_3628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_616 (ec96553_3747_1_2479 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_616 (ec96553_3747_1_1221 g) (ec96553_3747_1_2479 g T a) (ec96553_3747_1_3569 g T a)

theorem ec96553_3747_1_3642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_496 (ec96553_3747_1_2256 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_496 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2256 g T a) (ec96553_3747_1_3598 g T a)

theorem ec96553_3747_1_3646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1331 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_496 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2256 g T a) (ec96553_3747_1_3598 g T a)

theorem ec96553_3747_1_3651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_580 (ec96553_3747_1_2433 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_580 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2433 g T a) (ec96553_3747_1_3585 g T a)

theorem ec96553_3747_1_3652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1365 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_580) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_580 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2433 g T a) (ec96553_3747_1_3585 g T a)

theorem ec96553_3747_1_3653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_1365 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_580) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_580 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2433 g T a) (ec96553_3747_1_3585 g T a)

theorem ec96553_3747_1_3657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1504 ec96553_3747_1_1492) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3121 g T a (ec96553_3747_1_3107 g T a)

theorem ec96553_3747_1_3659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1504 ec96553_3747_1_1492) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3657 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_469 (ec96553_3747_1_2218 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_469 ec96553_3747_1_84 (ec96553_3747_1_2218 g T a) (ec96553_3747_1_3642 g T a)

theorem ec96553_3747_1_3694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1243 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1217 ec96553_3747_1_1243) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2688 g T a (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1217 ec96553_3747_1_1243 (ec96553_3747_1_3646 g T a)

theorem ec96553_3747_1_3697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1220 g T a) ec96553_3747_1_1061 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1339 ec96553_3747_1_1061) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2739 g T a (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) ec96553_3747_1_1339 ec96553_3747_1_1061 (ec96553_3747_1_3652 g T a)

theorem ec96553_3747_1_3703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_592 (ec96553_3747_1_2447 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_592 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2447 g T a) (ec96553_3747_1_3628 g T a)

theorem ec96553_3747_1_3704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1365 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_592 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2447 g T a) (ec96553_3747_1_3628 g T a)

theorem ec96553_3747_1_3705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2040) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2040 Bool.false (nat_lit 262143) (ec96553_3747_1_3659 g T a)

theorem ec96553_3747_1_3709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_462 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_550) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_550 (ec96553_3747_1_462 g) (ec96553_3747_1_2404 g T a) (ec96553_3747_1_3651 g T a)

theorem ec96553_3747_1_3710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_462 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_550) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_550 (ec96553_3747_1_462 g) (ec96553_3747_1_2404 g T a) (ec96553_3747_1_3651 g T a)

theorem ec96553_3747_1_3711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_550 (ec96553_3747_1_2404 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_550 (ec96553_3747_1_462 g) (ec96553_3747_1_2404 g T a) (ec96553_3747_1_3651 g T a)

theorem ec96553_3747_1_3744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_435 (ec96553_3747_1_2182 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_435 ec96553_3747_1_93 (ec96553_3747_1_2182 g T a) (ec96553_3747_1_3691 g T a)

theorem ec96553_3747_1_3752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1299 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1305 ec96553_3747_1_1299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2743 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1305 ec96553_3747_1_1299 (ec96553_3747_1_3710 g T a)

theorem ec96553_3747_1_3753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1220 g T a) ec96553_3747_1_1135 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1381 ec96553_3747_1_1135) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2757 g T a (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) ec96553_3747_1_1381 ec96553_3747_1_1135 (ec96553_3747_1_3704 g T a)

theorem ec96553_3747_1_3757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2053 ec96553_3747_1_2032) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2053 ec96553_3747_1_2032 Bool.false Bool.false (ec96553_3747_1_3705 g T a)

theorem ec96553_3747_1_3764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_531) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_531 (ec96553_3747_1_91 g) (ec96553_3747_1_2387 g T a) (ec96553_3747_1_3711 g T a)

theorem ec96553_3747_1_3765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_531 (ec96553_3747_1_2387 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_531 (ec96553_3747_1_91 g) (ec96553_3747_1_2387 g T a) (ec96553_3747_1_3711 g T a)

theorem ec96553_3747_1_3766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_531) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_531 (ec96553_3747_1_91 g) (ec96553_3747_1_2387 g T a) (ec96553_3747_1_3711 g T a)

theorem ec96553_3747_1_3767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_561 g T a)) (Nat.mul (nat_lit 8) ec96553_3747_1_1501) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 75121819984) ec96553_3747_1_843 (Nat.add (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1501) ec96553_3747_1_1243)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) (ec96553_3747_1_1191 g T a) (ec96553_3747_1_561 g T a) ec96553_3747_1_1243 (Nat.mul (nat_lit 8) ec96553_3747_1_1501) (ec96553_3747_1_3594 g T a)

theorem ec96553_3747_1_3769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_582 (ec96553_3747_1_2435 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_582 (ec96553_3747_1_462 g) (ec96553_3747_1_2435 g T a) (ec96553_3747_1_3703 g T a)

theorem ec96553_3747_1_3788 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_407 (ec96553_3747_1_2151 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_407 ec96553_3747_1_98 (ec96553_3747_1_2151 g T a) (ec96553_3747_1_3744 g T a)

theorem ec96553_3747_1_3813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_515 (ec96553_3747_1_2375 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_515 (ec96553_3747_1_83 g) (ec96553_3747_1_2375 g T a) (ec96553_3747_1_3765 g T a)

theorem ec96553_3747_1_3814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_515) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_515 (ec96553_3747_1_83 g) (ec96553_3747_1_2375 g T a) (ec96553_3747_1_3765 g T a)

theorem ec96553_3747_1_3815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_515) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_515 (ec96553_3747_1_83 g) (ec96553_3747_1_2375 g T a) (ec96553_3747_1_3765 g T a)

theorem ec96553_3747_1_3820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_546 (ec96553_3747_1_2417 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_546 (ec96553_3747_1_91 g) (ec96553_3747_1_2417 g T a) (ec96553_3747_1_3769 g T a)

theorem ec96553_3747_1_3831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_394 (ec96553_3747_1_1977 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_394 ec96553_3747_1_638 (ec96553_3747_1_1977 g T a) (ec96553_3747_1_3788 g T a)

theorem ec96553_3747_1_3841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1484 ec96553_3747_1_1453) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3158 g T a (ec96553_3747_1_3243 g T a)

theorem ec96553_3747_1_3854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1264) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1264 (nat_lit 100) (ec96553_3747_1_3814 g T a)

theorem ec96553_3747_1_3856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_85 ec96553_3747_1_1518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1266 ec96553_3747_1_1518) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2737 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1266 ec96553_3747_1_1518 (ec96553_3747_1_3815 g T a)

theorem ec96553_3747_1_3857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_364 (ec96553_3747_1_1644 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_364 (ec96553_3747_1_781 g T) (ec96553_3747_1_1644 g T a) (ec96553_3747_1_3831 g T a)

theorem ec96553_3747_1_3871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_494 (ec96553_3747_1_2354 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_494 (ec96553_3747_1_154 T) (ec96553_3747_1_2354 g T a) (ec96553_3747_1_3813 g T a)

theorem ec96553_3747_1_3872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_494) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_494 (ec96553_3747_1_154 T) (ec96553_3747_1_2354 g T a) (ec96553_3747_1_3813 g T a)

theorem ec96553_3747_1_3873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_494) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_494 (ec96553_3747_1_154 T) (ec96553_3747_1_2354 g T a) (ec96553_3747_1_3813 g T a)

theorem ec96553_3747_1_3878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_537 (ec96553_3747_1_2396 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_537 (ec96553_3747_1_83 g) (ec96553_3747_1_2396 g T a) (ec96553_3747_1_3820 g T a)

theorem ec96553_3747_1_3889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87)) (Nat.add ec96553_3747_1_1464 ec96553_3747_1_1471) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3290 g T a (ec96553_3747_1_3183 g T a)

theorem ec96553_3747_1_3895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_159 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_289) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_289 (ec96553_3747_1_159 g T) (ec96553_3747_1_1569 g T a) (ec96553_3747_1_3857 g T a)

theorem ec96553_3747_1_3899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1304 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1286 ec96553_3747_1_1304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1286 ec96553_3747_1_1304 (ec96553_3747_1_3854 g T a)

theorem ec96553_3747_1_3910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1525 ec96553_3747_1_1423) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3017 g T a (ec96553_3747_1_3507 g T a)

theorem ec96553_3747_1_3911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1525 ec96553_3747_1_1423) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3910 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_467 (ec96553_3747_1_2277 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_467 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2277 g T a) (ec96553_3747_1_3871 g T a)

theorem ec96553_3747_1_3913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_467) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_467 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2277 g T a) (ec96553_3747_1_3871 g T a)

theorem ec96553_3747_1_3914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_467) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_467 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2277 g T a) (ec96553_3747_1_3871 g T a)

theorem ec96553_3747_1_3923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_513 (ec96553_3747_1_2383 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_513 (ec96553_3747_1_154 T) (ec96553_3747_1_2383 g T a) (ec96553_3747_1_3878 g T a)

theorem ec96553_3747_1_3929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_159 g T))) (Nat.mul (nat_lit 8) ec96553_3747_1_1025) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a (ec96553_3747_1_159 g T) ec96553_3747_1_1025 (nat_lit 8) (ec96553_3747_1_3895 g T a)

theorem ec96553_3747_1_3940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1113 g) ec96553_3747_1_1426 → @Eq.{1} Real (ec96553_3747_1_1113 g) (ec96553_3747_1_766 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2006 ec96553_3747_1_1426) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_766 g) (ec96553_3747_1_1113 g) ec96553_3747_1_2006 ec96553_3747_1_1426 (ec96553_3747_1_3889 g T a)

theorem ec96553_3747_1_3945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87)) (Nat.add ec96553_3747_1_1489 ec96553_3747_1_1505) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3349 g T a (ec96553_3747_1_3201 g T a)

theorem ec96553_3747_1_3949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2021) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2021 Bool.false (nat_lit 262143) (ec96553_3747_1_3911 g T a)

theorem ec96553_3747_1_3950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_217 ec96553_3747_1_941 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1196 ec96553_3747_1_941) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2737 g T a (ec96553_3747_1_1191 g T a) ec96553_3747_1_217 ec96553_3747_1_1196 ec96553_3747_1_941 (ec96553_3747_1_3914 g T a)

theorem ec96553_3747_1_3954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_1331 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_429) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_429 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2171 g T a) (ec96553_3747_1_3912 g T a)

theorem ec96553_3747_1_3955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_429 (ec96553_3747_1_2171 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_429 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2171 g T a) (ec96553_3747_1_3912 g T a)

theorem ec96553_3747_1_3956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1331 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_429) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_429 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2171 g T a) (ec96553_3747_1_3912 g T a)

theorem ec96553_3747_1_3957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1794 → @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1207 ec96553_3747_1_1794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2740 g T a (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1207 ec96553_3747_1_1794 (ec96553_3747_1_3913 g T a)

theorem ec96553_3747_1_3981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_762 g T) ec96553_3747_1_1519 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1058 ec96553_3747_1_1519) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2688 g T a (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) ec96553_3747_1_1058 ec96553_3747_1_1519 (ec96553_3747_1_3929 g T a)

theorem ec96553_3747_1_3984 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_495 (ec96553_3747_1_2330 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_495 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2330 g T a) (ec96553_3747_1_3923 g T a)

theorem ec96553_3747_1_3986 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_495) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_495 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2330 g T a) (ec96553_3747_1_3923 g T a)

theorem ec96553_3747_1_3992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1113 g) ec96553_3747_1_1452 → @Eq.{1} Real (ec96553_3747_1_1113 g) (ec96553_3747_1_766 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2039 ec96553_3747_1_1452) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_766 g) (ec96553_3747_1_1113 g) ec96553_3747_1_2039 ec96553_3747_1_1452 (ec96553_3747_1_3945 g T a)

theorem ec96553_3747_1_3993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1331 g T)) (Nat.mul (nat_lit 2) ec96553_3747_1_1183) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2745 g T a (ec96553_3747_1_1331 g T) ec96553_3747_1_1183 (nat_lit 2) (ec96553_3747_1_3954 g T a)

theorem ec96553_3747_1_3994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_411) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_411 ec96553_3747_1_84 (ec96553_3747_1_2123 g T a) (ec96553_3747_1_3955 g T a)

theorem ec96553_3747_1_3996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_411) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_411 ec96553_3747_1_84 (ec96553_3747_1_2123 g T a) (ec96553_3747_1_3955 g T a)

theorem ec96553_3747_1_3999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_411 (ec96553_3747_1_2123 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_411 ec96553_3747_1_84 (ec96553_3747_1_2123 g T a) (ec96553_3747_1_3955 g T a)

theorem ec96553_3747_1_4001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1196 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1167 ec96553_3747_1_1196) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2739 g T a (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1167 ec96553_3747_1_1196 (ec96553_3747_1_3956 g T a)

theorem ec96553_3747_1_4031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1331 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_466) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_466 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2247 g T a) (ec96553_3747_1_3984 g T a)

theorem ec96553_3747_1_4032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_466 (ec96553_3747_1_2247 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_466 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2247 g T a) (ec96553_3747_1_3984 g T a)

theorem ec96553_3747_1_4037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 75121819984) ec96553_3747_1_843 (Nat.add (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1501) ec96553_3747_1_1243)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3767 g T a (ec96553_3747_1_2906 g T a)

theorem ec96553_3747_1_4038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 75121819984) ec96553_3747_1_843 (Nat.add (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) (Nat.mul (Nat.succ (nat_lit 5)) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1501) ec96553_3747_1_1243)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4037 g T a (nat_lit 5)

theorem ec96553_3747_1_4039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4038 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_4040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (Nat.add ec96553_3747_1_2792 ec96553_3747_1_2798) Bool.true → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4039 g T a Bool.true

theorem ec96553_3747_1_4056 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1152) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a ec96553_3747_1_84 ec96553_3747_1_1152 (nat_lit 10) (ec96553_3747_1_3996 g T a)

theorem ec96553_3747_1_4057 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2745 g T a ec96553_3747_1_84 ec96553_3747_1_1149 (nat_lit 256) (ec96553_3747_1_3994 g T a)

theorem ec96553_3747_1_4058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_382 (ec96553_3747_1_2078 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_382 ec96553_3747_1_93 (ec96553_3747_1_2078 g T a) (ec96553_3747_1_3999 g T a)

theorem ec96553_3747_1_4059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_382) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_382 ec96553_3747_1_93 (ec96553_3747_1_2078 g T a) (ec96553_3747_1_3999 g T a)

theorem ec96553_3747_1_4060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_382) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_382 ec96553_3747_1_93 (ec96553_3747_1_2078 g T a) (ec96553_3747_1_3999 g T a)

theorem ec96553_3747_1_4079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_439 (ec96553_3747_1_2206 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_439 ec96553_3747_1_84 (ec96553_3747_1_2206 g T a) (ec96553_3747_1_4032 g T a)

theorem ec96553_3747_1_4106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_93 ec96553_3747_1_1131 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1178 ec96553_3747_1_1131) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1178 ec96553_3747_1_1131 (ec96553_3747_1_4056 g T a)

theorem ec96553_3747_1_4110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_363 (ec96553_3747_1_2018 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_363 ec96553_3747_1_98 (ec96553_3747_1_2018 g T a) (ec96553_3747_1_4058 g T a)

theorem ec96553_3747_1_4111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_363) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_363 ec96553_3747_1_98 (ec96553_3747_1_2018 g T a) (ec96553_3747_1_4058 g T a)

theorem ec96553_3747_1_4112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_363) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_363 ec96553_3747_1_98 (ec96553_3747_1_2018 g T a) (ec96553_3747_1_4058 g T a)

theorem ec96553_3747_1_4135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_87 ec96553_3747_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1404 ec96553_3747_1_1479) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3557 g T a (ec96553_3747_1_3184 g T a)

theorem ec96553_3747_1_4136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1404 ec96553_3747_1_1479) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4135 g T a ec96553_3747_1_54

theorem ec96553_3747_1_4142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_409 (ec96553_3747_1_2176 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_409 ec96553_3747_1_93 (ec96553_3747_1_2176 g T a) (ec96553_3747_1_4079 g T a)

theorem ec96553_3747_1_4152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_638 ec96553_3747_1_1027 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1087 ec96553_3747_1_1027) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1087 ec96553_3747_1_1027 (ec96553_3747_1_4111 g T a)

theorem ec96553_3747_1_4153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_291 (ec96553_3747_1_1563 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_291 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1563 g T) (ec96553_3747_1_4110 g T a)

theorem ec96553_3747_1_4154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1220 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_291 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1563 g T) (ec96553_3747_1_4110 g T a)

theorem ec96553_3747_1_4155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_1220 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_291 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1563 g T) (ec96553_3747_1_4110 g T a)

theorem ec96553_3747_1_4163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1058 ec96553_3747_1_1519) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3981 g T a (ec96553_3747_1_2682 g T a ec96553_3747_1_788 (ec96553_3747_1_762 g T) (ec96553_3747_1_2632 g T a) (ec96553_3747_1_2816 g T a))

theorem ec96553_3747_1_4171 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_1975) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1975 Bool.false (nat_lit 262143) (ec96553_3747_1_4136 g T a)

theorem ec96553_3747_1_4178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_390 (ec96553_3747_1_2143 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_390 ec96553_3747_1_98 (ec96553_3747_1_2143 g T a) (ec96553_3747_1_4142 g T a)

theorem ec96553_3747_1_4186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_233) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_233 ec96553_3747_1_638 (ec96553_3747_1_1003 g T) (ec96553_3747_1_4153 g T a)

theorem ec96553_3747_1_4187 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_233 (ec96553_3747_1_1003 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_233 ec96553_3747_1_638 (ec96553_3747_1_1003 g T) (ec96553_3747_1_4153 g T a)

theorem ec96553_3747_1_4188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_233) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_233 ec96553_3747_1_638 (ec96553_3747_1_1003 g T) (ec96553_3747_1_4153 g T a)

theorem ec96553_3747_1_4189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_1220 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_1059) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a (ec96553_3747_1_1220 g T a) ec96553_3747_1_1059 (nat_lit 65536) (ec96553_3747_1_4154 g T a)

theorem ec96553_3747_1_4200 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1266 ec96553_3747_1_1518) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3856 g T a (ec96553_3747_1_2978 g T a)

theorem ec96553_3747_1_4213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_1220 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_354) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_354 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1762 g T a) (ec96553_3747_1_4178 g T a)

theorem ec96553_3747_1_4214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_354 (ec96553_3747_1_1762 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_354 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1762 g T a) (ec96553_3747_1_4178 g T a)

theorem ec96553_3747_1_4215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_178 ec96553_3747_1_779 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_178 (ec96553_3747_1_159 g T) ec96553_3747_1_779 (ec96553_3747_1_4187 g T a)

theorem ec96553_3747_1_4216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (ec96553_3747_1_159 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_178) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_178 (ec96553_3747_1_159 g T) ec96553_3747_1_779 (ec96553_3747_1_4187 g T a)

theorem ec96553_3747_1_4217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_159 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_178) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_178 (ec96553_3747_1_159 g T) ec96553_3747_1_779 (ec96553_3747_1_4187 g T a)

theorem ec96553_3747_1_4220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1266 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1021 ec96553_3747_1_1266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2743 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_1021 ec96553_3747_1_1266 (ec96553_3747_1_4186 g T a)

theorem ec96553_3747_1_4222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) ec96553_3747_1_217) ec96553_3747_1_1683 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_1220 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) ec96553_3747_1_217) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1106 ec96553_3747_1_1683) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2739 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_1220 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) ec96553_3747_1_217) ec96553_3747_1_1106 ec96553_3747_1_1683 (ec96553_3747_1_4189 g T a)

theorem ec96553_3747_1_4240 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_114) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_114 ec96553_3747_1_468 ec96553_3747_1_500 (ec96553_3747_1_4215 g T a)

theorem ec96553_3747_1_4241 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_114) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_114 ec96553_3747_1_468 ec96553_3747_1_500 (ec96553_3747_1_4215 g T a)

theorem ec96553_3747_1_4242 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_114 ec96553_3747_1_500 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_114 ec96553_3747_1_468 ec96553_3747_1_500 (ec96553_3747_1_4215 g T a)

theorem ec96553_3747_1_4243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_159 g T))) (Nat.mul (nat_lit 8) ec96553_3747_1_984) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a (ec96553_3747_1_159 g T) ec96553_3747_1_984 (nat_lit 8) (ec96553_3747_1_4217 g T a)

theorem ec96553_3747_1_4245 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_306 (ec96553_3747_1_1496 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_306 ec96553_3747_1_638 (ec96553_3747_1_1496 g T a) (ec96553_3747_1_4214 g T a)

theorem ec96553_3747_1_4264 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a) ec96553_3747_1_39 ec96553_3747_1_285 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2732 g T a ec96553_3747_1_39 ec96553_3747_1_226 ec96553_3747_1_285 (ec96553_3747_1_4242 g T a)

theorem ec96553_3747_1_4265 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 ec96553_3747_1_39) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a ec96553_3747_1_39 ec96553_3747_1_226 ec96553_3747_1_285 (ec96553_3747_1_4242 g T a)

theorem ec96553_3747_1_4266 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 ec96553_3747_1_39) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a ec96553_3747_1_39 ec96553_3747_1_226 ec96553_3747_1_285 (ec96553_3747_1_4242 g T a)

theorem ec96553_3747_1_4267 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_966) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2735 g T a ec96553_3747_1_468 ec96553_3747_1_966 (nat_lit 594) (ec96553_3747_1_4241 g T a)

theorem ec96553_3747_1_4269 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_89 ec96553_3747_1_1404 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_966 ec96553_3747_1_1404) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_966 ec96553_3747_1_1404 (ec96553_3747_1_4241 g T a)

theorem ec96553_3747_1_4272 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_159 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_248 (ec96553_3747_1_159 g T) (ec96553_3747_1_1334 g T a) (ec96553_3747_1_4245 g T a)

theorem ec96553_3747_1_4273 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_762 g T) ec96553_3747_1_1574 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1044 ec96553_3747_1_1574) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2739 g T a (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) ec96553_3747_1_1044 ec96553_3747_1_1574 (ec96553_3747_1_4243 g T a)

theorem ec96553_3747_1_4277 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1530 ec96553_3747_1_1197) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2956 g T a (ec96553_3747_1_3993 g T a)

theorem ec96553_3747_1_4296 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_858 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2734 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9393373408)) (ec96553_3747_1_4264 g T a)

theorem ec96553_3747_1_4297 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_858 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2733 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9393373408)) (ec96553_3747_1_4264 g T a)

theorem ec96553_3747_1_4298 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1230 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_935 ec96553_3747_1_1230) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2743 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_935 ec96553_3747_1_1230 (ec96553_3747_1_4265 g T a)

theorem ec96553_3747_1_4300 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_148 ec96553_3747_1_1171 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_990 ec96553_3747_1_1171) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2743 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_990 ec96553_3747_1_1171 (ec96553_3747_1_4267 g T a)

theorem ec96553_3747_1_4301 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_159 g T))) (Nat.mul (nat_lit 8) ec96553_3747_1_1072) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a (ec96553_3747_1_159 g T) ec96553_3747_1_1072 (nat_lit 8) (ec96553_3747_1_4272 g T a)

theorem ec96553_3747_1_4319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_922) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_922 (ec96553_3747_1_2746 g T a) (ec96553_3747_1_4266 g T a)

theorem ec96553_3747_1_4320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_922) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4319 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_4321 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_911) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2745 g T a ec96553_3747_1_164 ec96553_3747_1_911 (nat_lit 1048576) (ec96553_3747_1_4296 g T a)

theorem ec96553_3747_1_4322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_468 ec96553_3747_1_967 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_914 ec96553_3747_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_914 ec96553_3747_1_967 (ec96553_3747_1_4297 g T a)

theorem ec96553_3747_1_4339 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_762 g T) ec96553_3747_1_1590 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1104 ec96553_3747_1_1590) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2757 g T a (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) ec96553_3747_1_1104 ec96553_3747_1_1590 (ec96553_3747_1_4301 g T a)

theorem ec96553_3747_1_4349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_911) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2739 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_911 (ec96553_3747_1_2746 g T a) (ec96553_3747_1_4296 g T a)

theorem ec96553_3747_1_4350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_911) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4349 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_4351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_961) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_961 Bool.false (nat_lit 262143) (ec96553_3747_1_4320 g T a)

theorem ec96553_3747_1_4352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1044 ec96553_3747_1_1574) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4273 g T a (ec96553_3747_1_2824 g T a)

theorem ec96553_3747_1_4379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 856715255)) ec96553_3747_1_939) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_939 Bool.true (nat_lit 856715255) (ec96553_3747_1_4350 g T a)

theorem ec96553_3747_1_4408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1018 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_975 ec96553_3747_1_1018) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_975 ec96553_3747_1_1018 Bool.true Bool.false (ec96553_3747_1_4379 g T a)

theorem ec96553_3747_1_4414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1104 ec96553_3747_1_1590) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4339 g T a (ec96553_3747_1_2825 g T a)

theorem ec96553_3747_1_4421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g))) (Nat.add ec96553_3747_1_1428 ec96553_3747_1_1292) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3447 g T a (ec96553_3747_1_3766 g T a)

theorem ec96553_3747_1_4436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1221 g) ec96553_3747_1_1348 → @Eq.{1} Real (ec96553_3747_1_1221 g) (ec96553_3747_1_1170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1926 ec96553_3747_1_1348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_1170 g) (ec96553_3747_1_1221 g) ec96553_3747_1_1926 ec96553_3747_1_1348 (ec96553_3747_1_4421 g T a)

theorem ec96553_3747_1_4451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1217 ec96553_3747_1_1243) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3694 g T a (ec96553_3747_1_3594 g T a)

theorem ec96553_3747_1_4471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1506 ec96553_3747_1_1953) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3080 g T a (ec96553_3747_1_4200 g T a)

theorem ec96553_3747_1_4480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1113 g) (ec96553_3747_1_766 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2006 ec96553_3747_1_1426) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3940 g T a (ec96553_3747_1_3408 g T a)

theorem ec96553_3747_1_4518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1113 g) (ec96553_3747_1_766 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2039 ec96553_3747_1_1452) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3992 g T a (ec96553_3747_1_3438 g T a)

theorem ec96553_3747_1_4537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1358 ec96553_3747_1_1231) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3623 g T a (ec96553_3747_1_3873 g T a)

theorem ec96553_3747_1_4547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1305 ec96553_3747_1_1299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3752 g T a (ec96553_3747_1_3764 g T a)

theorem ec96553_3747_1_4560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (ec96553_3747_1_1365 g T) ec96553_3747_1_1332 → @Eq.{1} Real (ec96553_3747_1_1365 g T) (ec96553_3747_1_1322 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1878 ec96553_3747_1_1332) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a (ec96553_3747_1_1322 g T) (ec96553_3747_1_1365 g T) ec96553_3747_1_1878 ec96553_3747_1_1332 (ec96553_3747_1_4537 g T a)

theorem ec96553_3747_1_4572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1286 ec96553_3747_1_1304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3899 g T a (ec96553_3747_1_3709 g T a)

theorem ec96553_3747_1_4573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1286 ec96553_3747_1_1304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4572 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_4581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1415 ec96553_3747_1_1134) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3555 g T a (ec96553_3747_1_4060 g T a)

theorem ec96553_3747_1_4596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_1877) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1877 Bool.false (nat_lit 262143) (ec96553_3747_1_4573 g T a)

theorem ec96553_3747_1_4603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) ec96553_3747_1_98 ec96553_3747_1_1097 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1865 ec96553_3747_1_1097) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2738 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1865 ec96553_3747_1_1097 (ec96553_3747_1_4581 g T a)

theorem ec96553_3747_1_4612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2053 ec96553_3747_1_2032) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3757 g T a (ec96553_3747_1_3949 g T a)

theorem ec96553_3747_1_4626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1439 ec96553_3747_1_911) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3376 g T a (ec96553_3747_1_4296 g T a)

theorem ec96553_3747_1_4627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2324 ec96553_3747_1_2309) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2324 ec96553_3747_1_2309 Bool.false Bool.false (ec96553_3747_1_4612 g T a)

theorem ec96553_3747_1_4637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_966 ec96553_3747_1_1404) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4269 g T a (ec96553_3747_1_3465 g T a)

theorem ec96553_3747_1_4638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_966 ec96553_3747_1_1404) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4637 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1378 ec96553_3747_1_983) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3571 g T a (ec96553_3747_1_4216 g T a)

theorem ec96553_3747_1_4642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 258736127)) ec96553_3747_1_1793) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1793 Bool.false (nat_lit 258736127) (ec96553_3747_1_4638 g T a)

theorem ec96553_3747_1_4643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1339 ec96553_3747_1_1061) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3697 g T a (ec96553_3747_1_4155 g T a)

theorem ec96553_3747_1_4647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1820 ec96553_3747_1_2308) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_1820 ec96553_3747_1_2308 Bool.false Bool.false (ec96553_3747_1_4642 g T a)

theorem ec96553_3747_1_4652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1167 ec96553_3747_1_1196) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4001 g T a (ec96553_3747_1_3914 g T a)

theorem ec96553_3747_1_4665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1381 ec96553_3747_1_1135) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3753 g T a (ec96553_3747_1_4213 g T a)

theorem ec96553_3747_1_4682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1021 ec96553_3747_1_1266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4220 g T a (ec96553_3747_1_3815 g T a)

theorem ec96553_3747_1_4703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1178 ec96553_3747_1_1131) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4106 g T a (ec96553_3747_1_4059 g T a)

theorem ec96553_3747_1_4704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1178 ec96553_3747_1_1131) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4703 g T a ec96553_3747_1_221

theorem ec96553_3747_1_4710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 25952255)) ec96553_3747_1_1744) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1744 Bool.false (nat_lit 25952255) (ec96553_3747_1_4704 g T a)

theorem ec96553_3747_1_4713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1221 g) (ec96553_3747_1_1170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1926 ec96553_3747_1_1348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4436 g T a (ec96553_3747_1_3587 g T a)

theorem ec96553_3747_1_4714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_935 ec96553_3747_1_1230) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4298 g T a (ec96553_3747_1_3872 g T a)

theorem ec96553_3747_1_4717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_935 ec96553_3747_1_1230) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4714 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_4719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1706 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1757 ec96553_3747_1_1706) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_1757 ec96553_3747_1_1706 Bool.false Bool.false (ec96553_3747_1_4710 g T a)

theorem ec96553_3747_1_4727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_1690) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1690 Bool.false (nat_lit 262143) (ec96553_3747_1_4717 g T hT a)

theorem ec96553_3747_1_4752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1087 ec96553_3747_1_1027) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4152 g T a (ec96553_3747_1_4188 g T a)

theorem ec96553_3747_1_4753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1087 ec96553_3747_1_1027) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4752 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_4760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2731 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1196 ec96553_3747_1_941) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3950 g T a (ec96553_3747_1_4321 g T a)

theorem ec96553_3747_1_4763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 25952255)) ec96553_3747_1_1675) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1675 Bool.false (nat_lit 25952255) (ec96553_3747_1_4753 g T a)

theorem ec96553_3747_1_4768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_990 ec96553_3747_1_1171) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4300 g T a (ec96553_3747_1_4057 g T a)

theorem ec96553_3747_1_4769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_990 ec96553_3747_1_1171) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4768 g T a ec96553_3747_1_344

theorem ec96553_3747_1_4779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1684 ec96553_3747_1_2127) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_1684 ec96553_3747_1_2127 Bool.false Bool.false (ec96553_3747_1_4763 g T a)

theorem ec96553_3747_1_4782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 1013759)) ec96553_3747_1_1693) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1693 Bool.false (nat_lit 1013759) (ec96553_3747_1_4769 g T a)

theorem ec96553_3747_1_4804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1365 g T) (ec96553_3747_1_1322 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1878 ec96553_3747_1_1332) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4560 g T a (ec96553_3747_1_3653 g T a)

theorem ec96553_3747_1_4821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_914 ec96553_3747_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4322 g T a (ec96553_3747_1_4240 g T a)

theorem ec96553_3747_1_4822 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_914 ec96553_3747_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4821 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1385 ec96553_3747_1_1796) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3574 g T a (ec96553_3747_1_4626 g T a)

theorem ec96553_3747_1_4825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1385 ec96553_3747_1_1796) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4824 g T a (ec96553_3747_1_910 g T a)

theorem ec96553_3747_1_4826 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 860909567)) ec96553_3747_1_1602) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1602 Bool.false (nat_lit 860909567) (ec96553_3747_1_4822 g T a)

theorem ec96553_3747_1_4828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2149) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2149 Bool.false (nat_lit 7) (ec96553_3747_1_4825 g T a)

theorem ec96553_3747_1_4829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1889 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1616 ec96553_3747_1_1889) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_1616 ec96553_3747_1_1889 Bool.false Bool.false (ec96553_3747_1_4826 g T a)

theorem ec96553_3747_1_4850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_975 ec96553_3747_1_1018) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4408 g T a (ec96553_3747_1_4351 g T a)

theorem ec96553_3747_1_4859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1865 ec96553_3747_1_1097) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4603 g T a (ec96553_3747_1_4112 g T a)

theorem ec96553_3747_1_4860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1865 ec96553_3747_1_1097) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4859 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1207 ec96553_3747_1_1794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3957 g T a (ec96553_3747_1_4640 g T a)

theorem ec96553_3747_1_4862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1207 ec96553_3747_1_1794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4861 g T a (ec96553_3747_1_1119 g T a)

theorem ec96553_3747_1_4865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 25952255)) ec96553_3747_1_2116) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2116 Bool.false (nat_lit 25952255) (ec96553_3747_1_4860 g T a)

theorem ec96553_3747_1_4866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2107) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2107 Bool.false (nat_lit 7) (ec96553_3747_1_4862 g T a)

theorem ec96553_3747_1_4869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2156 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2115 ec96553_3747_1_2156) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2115 ec96553_3747_1_2156 Bool.false Bool.false (ec96553_3747_1_4866 g T a)

theorem ec96553_3747_1_4938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_1220 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) ec96553_3747_1_217) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1106 ec96553_3747_1_1683) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4222 g T a (ec96553_3747_1_4760 g T a)

theorem ec96553_3747_1_4989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1616 ec96553_3747_1_1889) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4829 g T a (ec96553_3747_1_4596 g T a)

theorem ec96553_3747_1_4991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2225 ec96553_3747_1_2367) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2225 ec96553_3747_1_2367 Bool.false Bool.false (ec96553_3747_1_4989 g T a)

theorem ec96553_3747_1_4998 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1757 ec96553_3747_1_1706) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4719 g T a (ec96553_3747_1_4782 g T a)

theorem ec96553_3747_1_4999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2221 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2222 ec96553_3747_1_2221) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2222 ec96553_3747_1_2221 Bool.false Bool.false (ec96553_3747_1_4998 g T a)

theorem ec96553_3747_1_5024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1684 ec96553_3747_1_2127) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4779 g T a (ec96553_3747_1_4865 g T a)

theorem ec96553_3747_1_5031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2115 ec96553_3747_1_2156) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4869 g T a (ec96553_3747_1_4828 g T a)

theorem ec96553_3747_1_5072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2225 ec96553_3747_1_2367) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4991 g T a (ec96553_3747_1_5031 g T a)

theorem ec96553_3747_1_5093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) ec96553_3747_1_118 (ec96553_3747_1_988 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1120 g T

theorem ec96553_3747_1_5096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_118 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1117 g T

theorem ec96553_3747_1_5098 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_118 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1116 g T

theorem ec96553_3747_1_5100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) ec96553_3747_1_50 (ec96553_3747_1_322 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2028 g T

theorem ec96553_3747_1_5119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), And (@LE.le.{0} Real Real.instLE (ec96553_3747_1_585 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_3747_1_384 g a) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec96553_3747_1_585 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec96553_3747_1_384 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_3747_1_585 g T) → @LE.le.{0} Real Real.instLE (ec96553_3747_1_585 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_3747_1_384 g a) → @LE.le.{0} Real Real.instLE (ec96553_3747_1_384 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_585 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_384 g a)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_585 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_384 g a)))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_777 g T a

theorem ec96553_3747_1_5120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a

theorem ec96553_3747_1_5121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a

theorem ec96553_3747_1_5126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_5106 g T) (ec96553_3747_1_5116 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec96553_3747_1_5116 g T a) (ec96553_3747_1_5106 g T) h

theorem ec96553_3747_1_5135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5121 g T a

theorem ec96553_3747_1_5138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), And (@LE.le.{0} Real Real.instLE (ec96553_3747_1_585 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_3747_1_384 g a) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec96553_3747_1_585 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec96553_3747_1_384 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_3747_1_585 g T) → @LE.le.{0} Real Real.instLE (ec96553_3747_1_585 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_3747_1_384 g a) → @LE.le.{0} Real Real.instLE (ec96553_3747_1_384 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_585 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_384 g a)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_585 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_384 g a)))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5119 g T a

theorem ec96553_3747_1_5144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5120 g T a

theorem ec96553_3747_1_5148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_5106 g T) (ec96553_3747_1_5116 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) ↦ ec96553_3747_1_5126 g T a h

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


