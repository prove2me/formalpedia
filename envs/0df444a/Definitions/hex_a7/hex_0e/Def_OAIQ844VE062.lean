-- Prove2me | Definitions.hex_a7.hex_0e.Def_OAIQ844VE062
-- name    : OAIQ844VE062
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:12:06.876946+00:00
-- url     : https://prove2.me/theorems/a70ecc51-396c-5085-a34d-642ace195592
-- title:
--   Definitions bundle OAIQ844VE062 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 196 declarations of OpenAI's Lean: 153 definitions and 43 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_159` and 113 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Transcendence_Shared_PolyAction_Coords`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Coords.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE038` and `OAIQ844VE039` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE092`, `OAIQ844VE093`, `OAIQ844VE094`, `OAIQ844VE095` and `OAIQ844VE096`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
import Definitions.hex_f9.hex_10.Def_OAIQ844VE033
import Definitions.hex_72.hex_a2.Def_OAIQ844VE034
import Definitions.hex_4c.hex_bc.Def_OAIQ844VE038
import Definitions.hex_1d.hex_8d.Def_OAIQ844VE039

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

variable [Finite σ]

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ}

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
@[reducible] noncomputable def ec27162_3608_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_38

omit g in
@[reducible] noncomputable def ec27162_3608_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99

omit g in
@[reducible] noncomputable def ec27162_3608_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99

omit g in
@[reducible] noncomputable def ec27162_3608_1_104 :
    Nat :=
  ec27162_3608_1_100 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_105 :
    Nat :=
  ec27162_3608_1_102 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_106 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_3608_1_104

omit g in
@[reducible] noncomputable def ec27162_3608_1_107 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_7

omit g in
@[reducible] noncomputable def ec27162_3608_1_108 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_3608_1_105

omit g in
@[reducible] noncomputable def ec27162_3608_1_109 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_7

omit g in
@[reducible] noncomputable def ec27162_3608_1_110 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_3608_1_104

omit g in
@[reducible] noncomputable def ec27162_3608_1_111 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_3608_1_104

omit g in
@[reducible] noncomputable def ec27162_3608_1_112 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_3608_1_107

omit g in
@[reducible] noncomputable def ec27162_3608_1_113 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_23

omit g in
@[reducible] noncomputable def ec27162_3608_1_114 :
    Nat :=
  Nat.mul (nat_lit 595) ec27162_3608_1_109

omit g in
@[reducible] noncomputable def ec27162_3608_1_115 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_23

omit g in
@[reducible] noncomputable def ec27162_3608_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741821781953027814)) ec27162_3608_1_110

omit g in
@[reducible] noncomputable def ec27162_3608_1_117 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_33

omit g in
@[reducible] noncomputable def ec27162_3608_1_118 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_33

omit g in
@[reducible] noncomputable def ec27162_3608_1_123 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_46

omit g in
@[reducible] noncomputable def ec27162_3608_1_124 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_46

omit g in
@[reducible] noncomputable def ec27162_3608_1_133 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_57

omit g in
@[reducible] noncomputable def ec27162_3608_1_134 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_57

omit g in
@[reducible] noncomputable def ec27162_3608_1_137 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_67

omit g in
@[reducible] noncomputable def ec27162_3608_1_138 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_67

omit g in
@[reducible] noncomputable def ec27162_3608_1_139 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_69

omit g in
@[reducible] noncomputable def ec27162_3608_1_140 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_69

omit g in
@[reducible] noncomputable def ec27162_3608_1_141 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_70

omit g in
@[reducible] noncomputable def ec27162_3608_1_142 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_70

omit g in
@[reducible] noncomputable def ec27162_3608_1_144 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_77

omit g in
@[reducible] noncomputable def ec27162_3608_1_146 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_77

omit g in
@[reducible] noncomputable def ec27162_3608_1_149 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_80

omit g in
@[reducible] noncomputable def ec27162_3608_1_150 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_3608_1_144

omit g in
@[reducible] noncomputable def ec27162_3608_1_151 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_80

omit g in
@[reducible] noncomputable def ec27162_3608_1_152 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_83

omit g in
@[reducible] noncomputable def ec27162_3608_1_153 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_3608_1_151

omit g in
@[reducible] noncomputable def ec27162_3608_1_154 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_83

omit g in
@[reducible] noncomputable def ec27162_3608_1_155 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_3608_1_152

omit g in
@[reducible] noncomputable def ec27162_3608_1_156 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_86

omit g in
@[reducible] noncomputable def ec27162_3608_1_157 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_86

omit g in
@[reducible] noncomputable def ec27162_3608_1_158 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_87

omit g in
@[reducible] noncomputable def ec27162_3608_1_159 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_87

omit g in
@[reducible] noncomputable def ec27162_3608_1_160 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_88

omit g in
@[reducible] noncomputable def ec27162_3608_1_161 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_88

omit g in
@[reducible] noncomputable def ec27162_3608_1_162 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_91

omit g in
@[reducible] noncomputable def ec27162_3608_1_163 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_91

omit g in
@[reducible] noncomputable def ec27162_3608_1_164 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_3608_1_163

omit g in
@[reducible] noncomputable def ec27162_3608_1_165 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_93

omit g in
@[reducible] noncomputable def ec27162_3608_1_166 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_93

omit g in
@[reducible] noncomputable def ec27162_3608_1_167 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_94

omit g in
@[reducible] noncomputable def ec27162_3608_1_169 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_94

omit g in
@[reducible] noncomputable def ec27162_3608_1_170 :
    Nat :=
  ec27162_3608_1_100 ec27162_3608_1_97

omit g in
@[reducible] noncomputable def ec27162_3608_1_171 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_3608_1_167

omit g in
@[reducible] noncomputable def ec27162_3608_1_172 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_3608_1_169

omit g in
@[reducible] noncomputable def ec27162_3608_1_173 :
    Nat :=
  ec27162_3608_1_102 ec27162_3608_1_97

omit g in
@[reducible] noncomputable def ec27162_3608_1_175 :
    Nat :=
  Nat.add ec27162_3608_1_108 ec27162_3608_1_115

omit g in
@[reducible] noncomputable def ec27162_3608_1_176 :
    Nat :=
  Nat.add ec27162_3608_1_112 ec27162_3608_1_106

omit g in
@[reducible] noncomputable def ec27162_3608_1_178 :
    Nat :=
  Nat.add ec27162_3608_1_104 ec27162_3608_1_123

omit g in
@[reducible] noncomputable def ec27162_3608_1_179 :
    Nat :=
  Nat.add ec27162_3608_1_117 ec27162_3608_1_111

omit g in
@[reducible] noncomputable def ec27162_3608_1_180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 108927)) ec27162_3608_1_176

omit g in
@[reducible] noncomputable def ec27162_3608_1_181 :
    Nat :=
  ec27162_3608_1_9 ec27162_3608_1_175

omit g in
@[reducible] noncomputable def ec27162_3608_1_182 :
    Nat :=
  Nat.add ec27162_3608_1_113 ec27162_3608_1_117

omit g in
@[reducible] noncomputable def ec27162_3608_1_183 :
    Nat :=
  ec27162_3608_1_9 ec27162_3608_1_182

omit g in
@[reducible] noncomputable def ec27162_3608_1_184 :
    Nat :=
  Nat.add ec27162_3608_1_118 ec27162_3608_1_123

omit g in
@[reducible] noncomputable def ec27162_3608_1_185 :
    Nat :=
  Nat.add ec27162_3608_1_138 ec27162_3608_1_111

omit g in
@[reducible] noncomputable def ec27162_3608_1_186 :
    Nat :=
  Nat.add ec27162_3608_1_139 ec27162_3608_1_111

omit g in
@[reducible] noncomputable def ec27162_3608_1_187 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182374)) ec27162_3608_1_184

omit g in
@[reducible] noncomputable def ec27162_3608_1_189 :
    Nat :=
  Nat.add ec27162_3608_1_137 ec27162_3608_1_134

omit g in
@[reducible] noncomputable def ec27162_3608_1_190 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_189

omit g in
@[reducible] noncomputable def ec27162_3608_1_191 :
    Nat :=
  Nat.add ec27162_3608_1_124 ec27162_3608_1_154

omit g in
@[reducible] noncomputable def ec27162_3608_1_192 :
    Nat :=
  Nat.add ec27162_3608_1_162 ec27162_3608_1_109

omit g in
@[reducible] noncomputable def ec27162_3608_1_193 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399)) ec27162_3608_1_191

omit g in
@[reducible] noncomputable def ec27162_3608_1_194 :
    Nat :=
  Nat.add ec27162_3608_1_133 ec27162_3608_1_157

omit g in
@[reducible] noncomputable def ec27162_3608_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799)) ec27162_3608_1_192

omit g in
@[reducible] noncomputable def ec27162_3608_1_196 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_194

omit g in
@[reducible] noncomputable def ec27162_3608_1_197 :
    Nat :=
  Nat.add ec27162_3608_1_146 ec27162_3608_1_149

omit g in
@[reducible] noncomputable def ec27162_3608_1_199 :
    Nat :=
  Nat.add ec27162_3608_1_172 ec27162_3608_1_114

omit g in
@[reducible] noncomputable def ec27162_3608_1_200 :
    Nat :=
  Nat.add ec27162_3608_1_159 ec27162_3608_1_141

omit g in
@[reducible] noncomputable def ec27162_3608_1_201 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec27162_3608_1_199

omit g in
@[reducible] noncomputable def ec27162_3608_1_202 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_200

omit g in
@[reducible] noncomputable def ec27162_3608_1_204 :
    Nat :=
  Nat.add ec27162_3608_1_156 ec27162_3608_1_160

omit g in
@[reducible] noncomputable def ec27162_3608_1_207 :
    Nat :=
  Nat.add ec27162_3608_1_166 ec27162_3608_1_161

omit g in
@[reducible] noncomputable def ec27162_3608_1_208 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_207

omit g in
@[reducible] noncomputable def ec27162_3608_1_209 :
    Nat :=
  Nat.add ec27162_3608_1_140 ec27162_3608_1_178

omit g in
@[reducible] noncomputable def ec27162_3608_1_210 :
    Nat :=
  ec27162_3608_1_5 ec27162_3608_1_209

omit g in
@[reducible] noncomputable def ec27162_3608_1_211 :
    Nat :=
  Nat.add ec27162_3608_1_164 ec27162_3608_1_170

omit g in
@[reducible] noncomputable def ec27162_3608_1_212 :
    Nat :=
  Nat.add ec27162_3608_1_153 ec27162_3608_1_179

omit g in
@[reducible] noncomputable def ec27162_3608_1_213 :
    Nat :=
  Nat.add ec27162_3608_1_173 ec27162_3608_1_171

omit g in
@[reducible] noncomputable def ec27162_3608_1_214 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_213

omit g in
@[reducible] noncomputable def ec27162_3608_1_215 :
    Nat :=
  ec27162_3608_1_5 ec27162_3608_1_212

omit g in
@[reducible] noncomputable def ec27162_3608_1_216 :
    Nat :=
  Nat.add ec27162_3608_1_150 ec27162_3608_1_186

omit g in
@[reducible] noncomputable def ec27162_3608_1_217 :
    Nat :=
  Nat.add ec27162_3608_1_155 ec27162_3608_1_185

omit g in
@[reducible] noncomputable def ec27162_3608_1_218 :
    Nat :=
  ec27162_3608_1_5 ec27162_3608_1_216

omit g in
@[reducible] noncomputable def ec27162_3608_1_219 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_217

omit g in
@[reducible] noncomputable def ec27162_3608_1_222 :
    Nat :=
  Nat.add ec27162_3608_1_142 ec27162_3608_1_197

omit g in
@[reducible] noncomputable def ec27162_3608_1_223 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_222

omit g in
@[reducible] noncomputable def ec27162_3608_1_224 :
    Nat :=
  Nat.add ec27162_3608_1_183 ec27162_3608_1_187

omit g in
@[reducible] noncomputable def ec27162_3608_1_225 :
    Nat :=
  Nat.add ec27162_3608_1_181 ec27162_3608_1_190

omit g in
@[reducible] noncomputable def ec27162_3608_1_227 :
    Nat :=
  Nat.add ec27162_3608_1_204 ec27162_3608_1_158

omit g in
@[reducible] noncomputable def ec27162_3608_1_228 :
    Nat :=
  Nat.add ec27162_3608_1_215 ec27162_3608_1_116

omit g in
@[reducible] noncomputable def ec27162_3608_1_229 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_227

omit g in
@[reducible] noncomputable def ec27162_3608_1_231 :
    Nat :=
  Nat.add ec27162_3608_1_165 ec27162_3608_1_211

omit g in
@[reducible] noncomputable def ec27162_3608_1_232 :
    Nat :=
  ec27162_3608_1_2 ec27162_3608_1_231

omit g in
@[reducible] noncomputable def ec27162_3608_1_234 :
    Nat :=
  Nat.add ec27162_3608_1_214 ec27162_3608_1_196

omit g in
@[reducible] noncomputable def ec27162_3608_1_236 :
    Nat :=
  Nat.add ec27162_3608_1_180 ec27162_3608_1_224

omit g in
@[reducible] noncomputable def ec27162_3608_1_237 :
    Nat :=
  Nat.add ec27162_3608_1_210 ec27162_3608_1_208

omit g in
@[reducible] noncomputable def ec27162_3608_1_240 :
    Nat :=
  Nat.add ec27162_3608_1_195 ec27162_3608_1_232

omit g in
@[reducible] noncomputable def ec27162_3608_1_241 :
    Nat :=
  Nat.add ec27162_3608_1_223 ec27162_3608_1_218

omit g in
@[reducible] noncomputable def ec27162_3608_1_242 :
    Nat :=
  Nat.add ec27162_3608_1_219 ec27162_3608_1_229

omit g in
@[reducible] noncomputable def ec27162_3608_1_244 :
    Nat :=
  Nat.add ec27162_3608_1_201 ec27162_3608_1_234

omit g in
@[reducible] noncomputable def ec27162_3608_1_245 :
    Nat :=
  Nat.add ec27162_3608_1_193 ec27162_3608_1_237

omit g in
@[reducible] noncomputable def ec27162_3608_1_248 :
    Nat :=
  Nat.add ec27162_3608_1_202 ec27162_3608_1_241

omit g in
@[reducible] noncomputable def ec27162_3608_1_249 :
    Nat :=
  Nat.add ec27162_3608_1_228 ec27162_3608_1_236

omit g in
@[reducible] noncomputable def ec27162_3608_1_253 :
    Nat :=
  Nat.add ec27162_3608_1_225 ec27162_3608_1_245

omit g in
theorem ec27162_3608_1_254 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_99 (ec27162_3608_1_252 A B) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)

omit g in
theorem ec27162_3608_1_256 :
    ∀ (A B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 d) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)

omit g in
theorem ec27162_3608_1_257 :
    ∀ (A B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) d t :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)

omit g in
theorem ec27162_3608_1_258 :
    ∀ (A B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 d) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)

omit g in
theorem ec27162_3608_1_264 :
    ∀ (A B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add k l) Bool.true :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_3608_1_255 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_269 :
    Nat :=
  Nat.add ec27162_3608_1_240 ec27162_3608_1_244

omit g in
@[reducible] noncomputable def ec27162_3608_1_270 :
    Nat :=
  Nat.add ec27162_3608_1_242 ec27162_3608_1_248

omit g in
@[reducible] noncomputable def ec27162_3608_1_271 :
    Nat :=
  Nat.add ec27162_3608_1_249 ec27162_3608_1_253

omit g in
@[reducible] noncomputable def ec27162_3608_1_273 :
    Nat :=
  Nat.add ec27162_3608_1_269 ec27162_3608_1_270

omit g in
theorem ec27162_3608_1_275 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_97 (ec27162_3608_1_251 A B) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_97 ec27162_3608_1_13 (ec27162_3608_1_251 A B) (ec27162_3608_1_254 A B)

omit g in
theorem ec27162_3608_1_276 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_94 (ec27162_3608_1_250 A B) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_94 ec27162_3608_1_11 (ec27162_3608_1_250 A B) (ec27162_3608_1_275 A B)

omit g in
theorem ec27162_3608_1_277 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_93 (ec27162_3608_1_247 A B) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_93 ec27162_3608_1_15 (ec27162_3608_1_247 A B) (ec27162_3608_1_276 A B)

omit g in
theorem ec27162_3608_1_278 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_91 (ec27162_3608_1_246 A B) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_91 ec27162_3608_1_14 (ec27162_3608_1_246 A B) (ec27162_3608_1_277 A B)

omit g in
theorem ec27162_3608_1_279 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_88 (ec27162_3608_1_243 A B) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_88 ec27162_3608_1_16 (ec27162_3608_1_243 A B) (ec27162_3608_1_278 A B)

omit g in
theorem ec27162_3608_1_280 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_87 (ec27162_3608_1_239 A B) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_87 (ec27162_3608_1_92 B) (ec27162_3608_1_239 A B) (ec27162_3608_1_279 A B)

omit g in
theorem ec27162_3608_1_281 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_86 (ec27162_3608_1_238 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_86 (ec27162_3608_1_4 B) (ec27162_3608_1_238 A) (ec27162_3608_1_280 A B)

omit g in
theorem ec27162_3608_1_282 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_83 (ec27162_3608_1_235 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_83 (ec27162_3608_1_20 A) (ec27162_3608_1_235 A) (ec27162_3608_1_281 A B)

omit g in
theorem ec27162_3608_1_286 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_80 (ec27162_3608_1_233 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_80 (ec27162_3608_1_6 A) (ec27162_3608_1_233 A) (ec27162_3608_1_282 A B)

omit g in
theorem ec27162_3608_1_289 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_77 (ec27162_3608_1_230 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_77 (ec27162_3608_1_71 A) (ec27162_3608_1_230 A) (ec27162_3608_1_286 A B)

omit g in
theorem ec27162_3608_1_295 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (ec27162_3608_1_85 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_70) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_70 (ec27162_3608_1_85 A) (ec27162_3608_1_221 A) (ec27162_3608_1_289 A B)

omit g in
theorem ec27162_3608_1_351 :
    ∀ (A B : Real), @LT.lt.{0} Real Real.instLT (ec27162_3608_1_92 B) (ec27162_3608_1_85 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_159 ec27162_3608_1_141) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_264 A B (ec27162_3608_1_92 B) (ec27162_3608_1_85 A) ec27162_3608_1_159 ec27162_3608_1_141 (ec27162_3608_1_256 A B ec27162_3608_1_87 (ec27162_3608_1_92 B) (ec27162_3608_1_239 A B) (ec27162_3608_1_279 A B)) (ec27162_3608_1_295 A B)

omit g in
theorem ec27162_4222_1_21 :
    ∀ (A : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

omit g in
theorem ec27162_4222_1_53 :
    ∀ (A : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) :=
  fun (A : Real) ↦ (ec27162_4222_1_21 A).2

omit g in
theorem ec27162_4222_1_54 :
    ∀ (A : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) :=
  fun (A : Real) ↦ (ec27162_4222_1_21 A).1

omit g in
theorem ec27162_4222_1_60 :
    ∀ (A : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_4222_1_11 A))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_4222_1_11 A))) (ec27162_4222_1_11 A)) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27162_4222_1_11 A)

omit g in
theorem ec27162_4222_1_62 :
    ∀ (A : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_4222_1_11 A))) (ec27162_4222_1_11 A) :=
  fun (A : Real) ↦ (ec27162_4222_1_60 A).2

omit g in
theorem ec27162_4222_1_63 :
    ∀ (A : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_4222_1_11 A)) :=
  fun (A : Real) ↦ (ec27162_4222_1_60 A).1

omit g in
theorem ec27162_4222_1_94 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_4222_1_95 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27162_4222_1_35 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_4222_1_58

omit g in
@[reducible] noncomputable def ec27162_4222_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec27162_4222_1_61

omit g in
theorem ec27162_4222_1_117 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec27162_4222_1_94 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_118 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27162_4222_1_55 A)

omit g in
theorem ec27162_4222_1_119 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec27162_4222_1_94 (nat_lit 2)

omit g in
theorem ec27162_4222_1_120 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) y) :=
  ec27162_4222_1_94 (nat_lit 3)

omit g in
@[reducible] noncomputable def ec27162_4222_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_127

omit g in
@[reducible] noncomputable def ec27162_4222_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_127

omit g in
theorem ec27162_4222_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_127), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 s ec27162_4222_1_127 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec27162_4222_1_127

omit g in
@[reducible] noncomputable def ec27162_4222_1_204 :
    Nat :=
  ec27162_4222_1_186 (nat_lit 1)

omit g in
theorem ec27162_4222_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec27162_4222_1_127

omit g in
theorem ec27162_4222_1_216 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) A :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.hA A D κ H c B K g

omit g in
theorem ec27162_4222_1_218 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_127) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec27162_4222_1_127 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec27162_4222_1_127

omit g in
theorem ec27162_4222_1_226 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (Real.exp (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.sep A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_4222_1_230 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_4222_1_164

omit g in
theorem ec27162_4222_1_236 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec27162_4222_1_127

omit g in
theorem ec27162_4222_1_246 :
    ∀ (A : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102

omit g in
@[reducible] noncomputable def ec27162_4222_1_248 :
    Nat :=
  ec27162_4222_1_189 (nat_lit 1)

omit g in
theorem ec27162_4222_1_250 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec27162_4222_1_127

omit g in
@[reducible] noncomputable def ec27162_4222_1_280 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_4222_1_204

omit g in
@[reducible] noncomputable def ec27162_4222_1_286 :
    Nat :=
  ec27162_4222_1_189 ec27162_4222_1_8

omit g in
@[reducible] noncomputable def ec27162_4222_1_308 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_4222_1_248

omit g in
@[reducible] noncomputable def ec27162_4222_1_321 :
    Nat :=
  ec27162_4222_1_186 ec27162_4222_1_8

omit g in
@[reducible] noncomputable def ec27162_4222_1_342 :
    Nat → Nat :=
  Nat.add ec27162_4222_1_280

omit g in
@[reducible] noncomputable def ec27162_4222_1_363 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_4222_1_321

omit g in
@[reducible] noncomputable def ec27162_4222_1_380 :
    Nat :=
  ec27162_4222_1_189 ec27162_4222_1_68

omit g in
@[reducible] noncomputable def ec27162_4222_1_383 :
    Nat :=
  ec27162_4222_1_186 ec27162_4222_1_68

omit g in
@[reducible] noncomputable def ec27162_4222_1_388 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_4222_1_286

omit g in
@[reducible] noncomputable def ec27162_4222_1_390 :
    Nat → Nat :=
  Nat.add ec27162_4222_1_383

omit g in
@[reducible] noncomputable def ec27162_4222_1_400 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_4222_1_383

omit g in
@[reducible] noncomputable def ec27162_4222_1_405 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_4222_1_380

omit g in
theorem ec27162_4222_1_469 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_56 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_4222_1_56 A) B (ec27162_4222_1_226 A D κ H c B K g) (ec27162_4222_1_63 A)

omit g in
theorem ec27162_4222_1_470 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_56 A) B (ec27162_4222_1_63 A) (ec27162_4222_1_226 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_4222_1_495 :
    Nat :=
  ec27162_4222_1_390 ec27162_4222_1_248

omit g in
@[reducible] noncomputable def ec27162_4222_1_527 :
    Nat :=
  Nat.add ec27162_4222_1_321 ec27162_4222_1_380

omit g in
@[reducible] noncomputable def ec27162_4222_1_528 :
    Nat :=
  ec27162_4222_1_390 ec27162_4222_1_286

omit g in
@[reducible] noncomputable def ec27162_4222_1_534 :
    Nat :=
  ec27162_4222_1_342 ec27162_4222_1_388

omit g in
@[reducible] noncomputable def ec27162_4222_1_537 :
    Nat :=
  ec27162_4222_1_20 ec27162_4222_1_495

omit g in
@[reducible] noncomputable def ec27162_4222_1_560 :
    Nat :=
  ec27162_4222_1_342 ec27162_4222_1_405

omit g in
@[reducible] noncomputable def ec27162_4222_1_569 :
    Nat :=
  ec27162_4222_1_20 ec27162_4222_1_527

omit g in
@[reducible] noncomputable def ec27162_4222_1_572 :
    Nat :=
  ec27162_4222_1_20 ec27162_4222_1_528

omit g in
@[reducible] noncomputable def ec27162_4222_1_578 :
    Nat :=
  Nat.add ec27162_4222_1_363 ec27162_4222_1_405

omit g in
theorem ec27162_4222_1_587 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec27162_4222_1_459 ec27162_4222_1_74) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec27162_4222_1_74) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec27162_4222_1_74) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec27162_4222_1_459 ec27162_4222_1_74 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
@[reducible] noncomputable def ec27162_4222_1_898 :
    Nat :=
  Nat.add ec27162_4222_1_534 ec27162_4222_1_569

omit g in
theorem ec27162_4222_1_1052 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec27162_4222_1_672) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec27162_4222_1_102)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27162_4222_1_672 ec27162_4222_1_102 Bool.false (nat_lit 10000000000) (nat_lit 0) ec27162_4222_1_587

omit g in
theorem ec27162_4222_1_2227 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_470 A D κ H c B K g

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_262 :
    Nat :=
  ec99356_1262_1_170 ec99356_1262_1_54

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec74239_1364_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec74239_1451_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec74239_1451_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec74239_1451_1_127

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

@[reducible] noncomputable def ec98142_758_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec98142_758_1_19

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


