-- Prove2me | Definitions.hex_0d.hex_cc.Def_OAIQ844VE491
-- name    : OAIQ844VE491
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:44:54.802596+00:00
-- url     : https://prove2.me/theorems/0dcc6e8d-0f7b-591e-8ad9-8f9cdbbc0087
-- title:
--   Definitions bundle OAIQ844VE491 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 210 declarations of OpenAI's Lean: 152 definitions and 58 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1044`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1080`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1086`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1088`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1137` and 112 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE486` and `OAIQ844VE487` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE497`, `OAIQ844VE498` and `OAIQ844VE499`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_64.hex_30.Def_OAIQ844VE486
import Definitions.hex_75.hex_13.Def_OAIQ844VE487

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_816 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_819 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_823 :
    Nat :=
  ec85815_4452_1_816 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_836 :
    Nat :=
  ec85815_4452_1_819 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_847 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_24

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_850 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_823

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_856 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4452_1_836

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_857 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_24

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_866 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_847

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_868 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_4452_1_857

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_869 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_872 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_877 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11660)) ec85815_4452_1_850

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_882 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_174

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_886 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_174

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_890 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_896 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_904 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_908 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_914 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_364

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_916 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_364

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_919 :
    Nat → Nat :=
  Nat.add ec85815_4452_1_914

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_923 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_387

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_925 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_387

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_933 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_404

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_936 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_404

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_941 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_434

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_944 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_434

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_950 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_449

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_951 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_449

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_955 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_467

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_962 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_467

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_968 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_970 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_978 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_980 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_988 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_554

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_991 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_554

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_992 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_586

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_993 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_586

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_996 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_605

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_997 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_605

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1001 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_4452_1_996

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1002 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_625

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1003 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_4452_1_997

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1005 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_625

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1011 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1012 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1023 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1027 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1030 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_688

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1031 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_688

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1033 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_720

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1035 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_720

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1038 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_741

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1039 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_741

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1042 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_754

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1044 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_754

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1046 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_774

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1049 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_774

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1053 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_785

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1054 :
    Nat :=
  Nat.mul (nat_lit 1) ec85815_4452_1_1046

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1055 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4452_1_1049

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1056 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_1046

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1057 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_785

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1063 :
    Nat :=
  ec85815_4452_1_819 ec85815_4452_1_796

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1065 :
    Nat :=
  ec85815_4452_1_816 ec85815_4452_1_796

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1079 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4452_1_1065

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1080 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4452_1_1063

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1086 :
    Nat :=
  Nat.add ec85815_4452_1_856 ec85815_4452_1_866

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1088 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 168)) ec85815_4452_1_1086

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1108 :
    Nat :=
  ec85815_4452_1_919 ec85815_4452_1_923

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1116 :
    Nat :=
  Nat.add ec85815_4452_1_978 ec85815_4452_1_886

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1117 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1116

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1121 :
    Nat :=
  Nat.add ec85815_4452_1_991 ec85815_4452_1_896

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1123 :
    Nat :=
  Nat.add ec85815_4452_1_944 ec85815_4452_1_950

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1124 :
    Nat :=
  Nat.add ec85815_4452_1_933 ec85815_4452_1_962

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1126 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1124

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1133 :
    Nat :=
  Nat.add ec85815_4452_1_916 ec85815_4452_1_1003

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1135 :
    Nat :=
  Nat.add ec85815_4452_1_1002 ec85815_4452_1_925

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1136 :
    Nat :=
  Nat.add ec85815_4452_1_1023 ec85815_4452_1_908

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1137 :
    Nat :=
  Nat.add ec85815_4452_1_1039 ec85815_4452_1_869

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1138 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4452_1_1133

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1139 :
    Nat :=
  Nat.add ec85815_4452_1_970 ec85815_4452_1_980

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1140 :
    Nat :=
  Nat.add ec85815_4452_1_1049 ec85815_4452_1_847

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1141 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1137

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1143 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1136

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1146 :
    Nat :=
  ec85815_4452_1_919 ec85815_4452_1_1031

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1148 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1140

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1149 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1146

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1152 :
    Nat :=
  Nat.add ec85815_4452_1_868 ec85815_4452_1_1079

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1153 :
    Nat :=
  Nat.add ec85815_4452_1_988 ec85815_4452_1_993

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1154 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_1152

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1155 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1153

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1160 :
    Nat :=
  Nat.add ec85815_4452_1_1001 ec85815_4452_1_992

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1162 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1160

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1164 :
    Nat :=
  Nat.add ec85815_4452_1_951 ec85815_4452_1_1046

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1168 :
    Nat :=
  Nat.add ec85815_4452_1_877 ec85815_4452_1_1088

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1169 :
    Nat :=
  Nat.add ec85815_4452_1_1011 ec85815_4452_1_1027

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1174 :
    Nat :=
  Nat.add ec85815_4452_1_1030 ec85815_4452_1_1033

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1178 :
    Nat :=
  Nat.add ec85815_4452_1_1038 ec85815_4452_1_1042

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1180 :
    Nat :=
  Nat.add ec85815_4452_1_904 ec85815_4452_1_1108

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1183 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1180

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1185 :
    Nat :=
  Nat.add ec85815_4452_1_872 ec85815_4452_1_1121

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1186 :
    Nat :=
  Nat.add ec85815_4452_1_1055 ec85815_4452_1_1057

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1188 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1185

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1189 :
    Nat :=
  Nat.add ec85815_4452_1_1056 ec85815_4452_1_1065

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1190 :
    Nat :=
  Nat.add ec85815_4452_1_1054 ec85815_4452_1_1065

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1192 :
    Nat :=
  Nat.add ec85815_4452_1_1080 ec85815_4452_1_1053

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1193 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1192

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1196 :
    Nat :=
  Nat.add ec85815_4452_1_1123 ec85815_4452_1_936

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1198 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1196

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1203 :
    Nat :=
  Nat.add ec85815_4452_1_1135 ec85815_4452_1_941

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1205 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1203

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1208 :
    Nat :=
  Nat.add ec85815_4452_1_955 ec85815_4452_1_1139

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1211 :
    Nat :=
  Nat.add ec85815_4452_1_882 ec85815_4452_1_1164

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1212 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1208

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1213 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1211

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1225 :
    Nat :=
  Nat.add ec85815_4452_1_968 ec85815_4452_1_1169

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1226 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1225

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1228 :
    Nat :=
  Nat.add ec85815_4452_1_890 ec85815_4452_1_1189

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1230 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1228

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1232 :
    Nat :=
  Nat.add ec85815_4452_1_1174 ec85815_4452_1_1005

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1233 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1232

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1234 :
    Nat :=
  Nat.add ec85815_4452_1_1012 ec85815_4452_1_1178

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1235 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1234

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1255 :
    Nat :=
  Nat.add ec85815_4452_1_1186 ec85815_4452_1_1035

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1258 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1255

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1259 :
    Nat :=
  Nat.add ec85815_4452_1_1044 ec85815_4452_1_1190

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1261 :
    Nat :=
  Nat.add ec85815_4452_1_1143 ec85815_4452_1_1126

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1262 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_1259

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1266 :
    Nat :=
  Nat.add ec85815_4452_1_1138 ec85815_4452_1_1162

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1267 :
    Nat :=
  Nat.add ec85815_4452_1_1141 ec85815_4452_1_1168

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1300 :
    Nat :=
  Nat.add ec85815_4452_1_1193 ec85815_4452_1_1154

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1304 :
    Nat :=
  Nat.add ec85815_4452_1_1117 ec85815_4452_1_1226

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1309 :
    Nat :=
  Nat.add ec85815_4452_1_1213 ec85815_4452_1_1183

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1313 :
    Nat :=
  Nat.add ec85815_4452_1_1233 ec85815_4452_1_1198

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1314 :
    Nat :=
  Nat.add ec85815_4452_1_1155 ec85815_4452_1_1266

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1331 :
    Nat :=
  Nat.add ec85815_4452_1_1212 ec85815_4452_1_1235

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1333 :
    Nat :=
  Nat.add ec85815_4452_1_1205 ec85815_4452_1_1261

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1334 :
    Nat :=
  Nat.add ec85815_4452_1_1148 ec85815_4452_1_1300

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1340 :
    Nat :=
  Nat.add ec85815_4452_1_1258 ec85815_4452_1_1262

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1342 :
    Nat :=
  Nat.add ec85815_4452_1_1188 ec85815_4452_1_1313

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1343 :
    Nat :=
  Nat.add ec85815_4452_1_1230 ec85815_4452_1_1309

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1345 :
    Nat :=
  Nat.add ec85815_4452_1_1149 ec85815_4452_1_1340

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1349 :
    Nat :=
  Nat.add ec85815_4452_1_1267 ec85815_4452_1_1314

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1353 :
    Nat :=
  Nat.add ec85815_4452_1_1331 ec85815_4452_1_1304

omit hf hc in
theorem ec85815_4452_1_1362 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_507 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702 (Nat.add ec85815_4452_1_330 ec85815_4452_1_417) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_507 (nat_lit 0) (ec85815_4452_1_102 ec85815_4452_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_4452_1_773) (ec85815_4452_1_771 ec85815_4452_1_23 ec85815_4452_1_507 ec85815_4452_1_321 ec85815_4452_1_767) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_773 ec85815_4452_1_330 ec85815_4452_1_417 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_773 ec85815_4452_1_225 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_773 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_4452_1_773) (ec85815_4452_1_764 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4452_1_1103) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4452_1_773 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_4452_1_111) ec85815_4452_1_507 ec85815_4452_1_248 ec85815_4452_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_773 ec85815_4452_1_111 ec85815_4452_1_151 (nat_lit 1000000) (ec85815_4452_1_771 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4452_1_1103)) (ec85815_4452_1_764 ec85815_4452_1_23 ec85815_4452_1_507 ec85815_4452_1_321 ec85815_4452_1_767) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_4452_1_507 ec85815_4452_1_111 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_4452_1_483)))

omit hf hc in
theorem ec85815_4452_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_66 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_507 (ec85815_4452_1_66 P) ec85815_4452_1_1362 (ec85815_4452_1_537 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1365 :
    Nat :=
  Nat.add ec85815_4452_1_1345 ec85815_4452_1_1334

omit hf hc in
theorem ec85815_4452_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4452_1_26 P) ec85815_4452_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4452_1_373 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_66 P) (ec85815_4452_1_26 P) (ec85815_4452_1_1364 P) (ec85815_4452_1_34 P))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1370 :
    Nat :=
  Nat.add ec85815_4452_1_1343 ec85815_4452_1_1342

omit hf hc in
theorem ec85815_4452_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1386 :
    Nat :=
  Nat.add ec85815_4452_1_1333 ec85815_4452_1_1353

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1393 :
    Nat :=
  Nat.add ec85815_4452_1_1349 ec85815_4452_1_1365

omit hf hc in
theorem ec85815_4452_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_57 m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_759 f) (ec85815_4452_1_57 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f) ec85815_4452_1_591 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_759 f) (nat_lit 0) ec85815_4452_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_990 f)) (ec85815_4452_1_989 f ec85815_4452_1_37 (ec85815_4452_1_759 f) (ec85815_4452_1_516 f) (ec85815_4452_1_984 f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_990 f) ec85815_4452_1_333 ec85815_4452_1_422 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_990 f) ec85815_4452_1_275 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_990 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_454 f) (nat_lit 0) ec85815_4452_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_990 f)) (ec85815_4452_1_986 f (nat_lit 1) (ec85815_4452_1_454 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_4452_1_1210 f)) (ec85815_4452_1_1159 P f hf))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_990 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4452_1_454 f)) (ec85815_4452_1_759 f) ec85815_4452_1_274 ec85815_4452_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_990 f) (ec85815_4452_1_454 f) ec85815_4452_1_165 (nat_lit 10) (ec85815_4452_1_989 f (nat_lit 1) (ec85815_4452_1_454 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_4452_1_1210 f))) (ec85815_4452_1_986 f ec85815_4452_1_37 (ec85815_4452_1_759 f) (ec85815_4452_1_516 f) (ec85815_4452_1_984 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_759 f) (ec85815_4452_1_454 f) Bool.false (nat_lit 10) (nat_lit 0) (ec85815_4452_1_444 (ec85815_4452_1_454 f) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))) hc.1

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1401 :
    Nat :=
  Nat.add ec85815_4452_1_1370 ec85815_4452_1_1386

omit hf hc in
theorem ec85815_4452_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LT.lt.{0} Real Real.instLT ec85815_4452_1_105 D :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ @Classical.byContradiction (@LT.lt.{0} Real Real.instLT ec85815_4452_1_105 D) fun (h_1 : Not (@LT.lt.{0} Real Real.instLT ec85815_4452_1_105 D)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P) (Nat.add ec85815_4452_1_300 ec85815_4452_1_525) (ec85815_4452_1_686 P ec85815_4452_1_300 ec85815_4452_1_525 Bool.false Bool.true (ec85815_4452_1_684 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_268 (nat_lit 0) (ec85815_4452_1_676 P ec85815_4452_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_492 P) (ec85815_4452_1_670 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_667 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) (Nat.add ec85815_4452_1_314 ec85815_4452_1_419) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_144 (nat_lit 0) (ec85815_4452_1_1165 P) (ec85815_4452_1_772 P) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec85815_4452_1_770 P ec85815_4452_1_314 ec85815_4452_1_419 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_758 P) (ec85815_4452_1_539 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_259 (nat_lit 0) (ec85815_4452_1_1098 P) (ec85815_4452_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec85815_4452_1_539 P) D OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero h (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec85815_4452_1_105 D h_1))) (ec85815_4452_1_1316 P)))) (ec85815_4452_1_686 P ec85815_4452_1_266 ec85815_4452_1_410 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_667 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_443 P) (nat_lit 0) ec85815_4452_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_667 P)) (ec85815_4452_1_678 P (nat_lit 1) (ec85815_4452_1_443 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec85815_4452_1_1059 P)) (ec85815_4452_1_1366 P)) (ec85815_4452_1_684 P (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_155 ec85815_4452_1_271 (ec85815_4452_1_676 P (nat_lit 1) (ec85815_4452_1_443 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec85815_4452_1_1059 P)) (ec85815_4452_1_678 P ec85815_4452_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_492 P) (ec85815_4452_1_670 P)) (ec85815_4452_1_48 P)))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4452_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_796 (ec85815_4452_1_1367 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_796 ec85815_4452_1_61 (ec85815_4452_1_1367 P C f m ν t D) (ec85815_4452_1_1372 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_854 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f) (Nat.add ec85815_4452_1_334 ec85815_4452_1_421) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_854 P C f) (nat_lit 0) ec85815_4452_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_1075 P C f)) (ec85815_4452_1_1072 P C f ec85815_4452_1_43 (ec85815_4452_1_854 P C f) (ec85815_4452_1_674 P C f) (ec85815_4452_1_1073 P C f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1075 P C f) ec85815_4452_1_334 ec85815_4452_1_421 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1075 P C f) ec85815_4452_1_221 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1075 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_621 P C f) (nat_lit 0) ec85815_4452_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1075 P C f)) (ec85815_4452_1_1074 P C f (nat_lit 1) (ec85815_4452_1_621 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec85815_4452_1_1260 P C f)) ((ec85815_4452_1_184 P C (ec85815_4452_1_453 f)).1 (ec85815_4452_1_874 P C) (ec85815_4452_1_1158 P f hf)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1075 P C f) (ec85815_4452_1_639 P C f) (ec85815_4452_1_854 P C f) ec85815_4452_1_249 ec85815_4452_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1075 P C f) (ec85815_4452_1_621 P C f) ec85815_4452_1_138 (nat_lit 1000) (ec85815_4452_1_1072 P C f (nat_lit 1) (ec85815_4452_1_621 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec85815_4452_1_1260 P C f))) (ec85815_4452_1_1074 P C f ec85815_4452_1_43 (ec85815_4452_1_854 P C f) (ec85815_4452_1_674 P C f) (ec85815_4452_1_1073 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec85815_4452_1_119 P C) (ec85815_4452_1_755 f) (ec85815_4452_1_468 f) (ec85815_4452_1_854 P C f) (ec85815_4452_1_639 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec85815_4452_1_345 P C (ec85815_4452_1_755 f)) (ec85815_4452_1_854 P C f) (ec85815_4452_1_935 P C f) (ec85815_4452_1_135 P C (ec85815_4452_1_755 f) (ec85815_4452_1_427 P C) (ec85815_4452_1_863 f) (ec85815_4452_1_935 P C f) (ec85815_4452_1_163 P C) (ec85815_4452_1_768 f) (ec85815_4452_1_346 P C (ec85815_4452_1_863 f) (ec85815_4452_1_863 f) (ec85815_4452_1_867 f))) (ec85815_4452_1_1306 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec85815_4452_1_119 P C) (nat_lit 1000) (ec85815_4452_1_453 f) (ec85815_4452_1_621 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec85815_4452_1_621 P C f))) (ec85815_4452_1_1083 f))))

omit hf hc in
theorem ec85815_4452_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_785 (ec85815_4452_1_1363 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_785 ec85815_4452_1_56 (ec85815_4452_1_1363 P C f m ν t D) (ec85815_4452_1_1417 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ (ec85815_4452_1_876 P C f D).1 (ec85815_4452_1_1419 P C f hf) (ec85815_4452_1_1409 P D h)

omit hf hc in
theorem ec85815_4452_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_774 (ec85815_4452_1_1361 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_774 ec85815_4452_1_51 (ec85815_4452_1_1361 P C f m ν t D) (ec85815_4452_1_1434 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_754 (ec85815_4452_1_1360 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_754 ec85815_4452_1_54 (ec85815_4452_1_1360 P C f m ν t D) (ec85815_4452_1_1450 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_754) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_754 ec85815_4452_1_54 (ec85815_4452_1_1360 P C f m ν t D) (ec85815_4452_1_1450 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_97 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_741) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_741 (ec85815_4452_1_97 m) (ec85815_4452_1_1359 P C f m ν t D) (ec85815_4452_1_1500 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_741 (ec85815_4452_1_1359 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_741 (ec85815_4452_1_97 m) (ec85815_4452_1_1359 P C f m ν t D) (ec85815_4452_1_1500 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_54 ec85815_4452_1_1042 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_97 m) ec85815_4452_1_54) (Nat.add ec85815_4452_1_1038 ec85815_4452_1_1042) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D (ec85815_4452_1_97 m) ec85815_4452_1_54 ec85815_4452_1_1038 ec85815_4452_1_1042 (ec85815_4452_1_1526 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_720 (ec85815_4452_1_1357 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_720 ec85815_4452_1_62 (ec85815_4452_1_1357 P C f m ν t D) (ec85815_4452_1_1527 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_688 (ec85815_4452_1_1356 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_688 (ec85815_4452_1_476 f) (ec85815_4452_1_1356 P C f m ν t D) (ec85815_4452_1_1547 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_675 (ec85815_4452_1_1354 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_675 (ec85815_4452_1_108 ν) (ec85815_4452_1_1354 P C f m ν t D) (ec85815_4452_1_1564 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_108 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_675) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_675 (ec85815_4452_1_108 ν) (ec85815_4452_1_1354 P C f m ν t D) (ec85815_4452_1_1564 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_600 P C f) ec85815_4452_1_908 → @LE.le.{0} Real Real.instLE (ec85815_4452_1_108 ν) (ec85815_4452_1_600 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1023 ec85815_4452_1_908) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1384 P C f m ν t D (ec85815_4452_1_108 ν) (ec85815_4452_1_600 P C f) ec85815_4452_1_1023 ec85815_4452_1_908 (ec85815_4452_1_1583 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_646 (ec85815_4452_1_1352 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_646 (ec85815_4452_1_593 m) (ec85815_4452_1_1352 P C f m ν t D) (ec85815_4452_1_1582 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_593 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_646) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_646 (ec85815_4452_1_593 m) (ec85815_4452_1_1352 P C f m ν t D) (ec85815_4452_1_1582 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_154 m ec85815_4452_1_54) ec85815_4452_1_1178 → @Eq.{1} Real (ec85815_4452_1_593 m) (ec85815_4452_1_154 m ec85815_4452_1_54) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1012 ec85815_4452_1_1178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_593 m) (ec85815_4452_1_154 m ec85815_4452_1_54) ec85815_4452_1_1012 ec85815_4452_1_1178 (ec85815_4452_1_1597 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_625 (ec85815_4452_1_1347 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_625 (ec85815_4452_1_780 f) (ec85815_4452_1_1347 P C f m ν t D) (ec85815_4452_1_1596 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_97 m) ec85815_4452_1_54) (Nat.add ec85815_4452_1_1038 ec85815_4452_1_1042) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1537 P C f m ν t D (ec85815_4452_1_1501 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_605 (ec85815_4452_1_1346 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_605 (ec85815_4452_1_0 f) (ec85815_4452_1_1346 P C f m ν t D) (ec85815_4452_1_1606 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_586 (ec85815_4452_1_1344 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_586 (ec85815_4452_1_440 f) (ec85815_4452_1_1344 P C f m ν t D) (ec85815_4452_1_1613 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_554 (ec85815_4452_1_1341 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_554 (ec85815_4452_1_482 f) (ec85815_4452_1_1341 P C f m ν t D) (ec85815_4452_1_1624 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_519 (ec85815_4452_1_1339 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_519 (ec85815_4452_1_778 m t) (ec85815_4452_1_1339 P C f m ν t D) (ec85815_4452_1_1630 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_709 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_502) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_502 (ec85815_4452_1_709 m ν) (ec85815_4452_1_1335 P C f m ν t D) (ec85815_4452_1_1636 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_502 (ec85815_4452_1_1335 P C f m ν t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_502 (ec85815_4452_1_709 m ν) (ec85815_4452_1_1335 P C f m ν t D) (ec85815_4452_1_1636 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_467 (ec85815_4452_1_1305 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_467 (ec85815_4452_1_1028 m ν t) (ec85815_4452_1_1305 P C f D) (ec85815_4452_1_1641 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_1028 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_467) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_467 (ec85815_4452_1_1028 m ν t) (ec85815_4452_1_1305 P C f D) (ec85815_4452_1_1641 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_449 (ec85815_4452_1_1303 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_449 (ec85815_4452_1_44 D) (ec85815_4452_1_1303 P C f D) (ec85815_4452_1_1649 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_434 (ec85815_4452_1_1265 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_434 (ec85815_4452_1_873 P C f) (ec85815_4452_1_1265 P C f D) (ec85815_4452_1_1660 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_404 (ec85815_4452_1_1216 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_404 (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1216 P C f D) (ec85815_4452_1_1671 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_917 P C f D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_404) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_404 (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1216 P C f D) (ec85815_4452_1_1671 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_387 (ec85815_4452_1_1197 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_387 (ec85815_4452_1_189 P C) (ec85815_4452_1_1197 P C f D) (ec85815_4452_1_1674 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_364 (ec85815_4452_1_1171 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_364 (ec85815_4452_1_442 f) (ec85815_4452_1_1171 P C f D) (ec85815_4452_1_1679 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_600 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_291 (ec85815_4452_1_600 P C f) (ec85815_4452_1_1113 f D) (ec85815_4452_1_1685 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_593 m) (ec85815_4452_1_154 m ec85815_4452_1_54) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1012 ec85815_4452_1_1178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1602 P C f m ν t D (ec85815_4452_1_1610 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1012 ec85815_4452_1_1178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1711 P C f m ν t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4452_1_567 m) (ec85815_4452_1_57 m) Bool.false (nat_lit 10) (nat_lit 1) (ec85815_4452_1_560 m) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_4452_1_1396 P C f m ν hf hc))

omit hf hc in
theorem ec85815_4452_1_1724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1234 Bool.false (nat_lit 12799) (ec85815_4452_1_1721 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_108 ν) (ec85815_4452_1_600 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1023 ec85815_4452_1_908) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1593 P C f m ν t D (ec85815_4452_1_1692 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1023 ec85815_4452_1_908) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1756 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4452_1_53 ν) (ec85815_4452_1_580 P C f) hc.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_860 P C f) (ec85815_4452_1_53 ν) (ec85815_4452_1_149 (ec85815_4452_1_1040 P C f) (Nat.add ec85815_4452_1_302 ec85815_4452_1_436) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_860 P C f) (nat_lit 0) ec85815_4452_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_1062 P C f)) (ec85815_4452_1_1058 P C f (nat_lit 1) (ec85815_4452_1_860 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4452_1_1254 P C f)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1062 P C f) ec85815_4452_1_302 ec85815_4452_1_436 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1062 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_580 P C f) (nat_lit 0) ec85815_4452_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1062 P C f)) (ec85815_4452_1_1061 P C f ec85815_4452_1_17 (ec85815_4452_1_580 P C f) (ec85815_4452_1_895 P C f) (ec85815_4452_1_1060 P C f)) (ec85815_4452_1_1209 P C f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1062 P C f) (ec85815_4452_1_580 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4452_1_860 P C f)) ec85815_4452_1_232 ec85815_4452_1_270 (ec85815_4452_1_1058 P C f ec85815_4452_1_17 (ec85815_4452_1_580 P C f) (ec85815_4452_1_895 P C f) (ec85815_4452_1_1060 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1062 P C f) (ec85815_4452_1_860 P C f) ec85815_4452_1_142 (nat_lit 2) (ec85815_4452_1_1061 P C f (nat_lit 1) (ec85815_4452_1_860 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4452_1_1254 P C f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_860 P C f) (ec85815_4452_1_580 P C f) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_4452_1_580 P C f) ec85815_4452_1_458 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_4452_1_415 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))) hc.2.2.1))

omit hf hc in
theorem ec85815_4452_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1136 Bool.false (nat_lit 12799) (ec85815_4452_1_1764 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1126 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1143 ec85815_4452_1_1126) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1143 ec85815_4452_1_1126 Bool.false Bool.true (ec85815_4452_1_1766 P C f m ν hf hc t D)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
theorem ec27420_3653_1_6 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


