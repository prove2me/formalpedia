-- Prove2me | Definitions.hex_d6.hex_3d.Def_OAIQ842AE005
-- name    : OAIQ842AE005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:18:47.582453+00:00
-- url     : https://prove2.me/theorems/d63ded43-4c78-5306-8d1c-127e6bdbb906
-- title:
--   Definitions bundle OAIQ842AE005 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3882 declarations of OpenAI's Lean: 3882 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_101`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_102`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_103`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_104`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_105`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_106`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_107`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_108`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_109`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_110`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_111`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_112`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_113`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_114`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_117`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_119`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_120`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_122`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_124`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_125`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_126`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_127`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_128`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_129`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_130`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_131`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_132`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_133`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_134`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_135`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_136`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_137`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_138`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_139`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_140`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_141`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_143`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_144`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_146`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_147` and 3842 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean), [`ABC_Effective_Fold_ElementaryMove`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/ElementaryMove.lean), [`ABC_Effective_Fold_NetworkConstruction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean), [`ABC_Effective_Fold_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ842AE000`, `OAIQ842AE001` and `OAIQ842AE002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE009`, `OAIQ842AE010` and `OAIQ842AE019`; the statements `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_1767`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_1767_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2464`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2464_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2467`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2467_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2478`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2478_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2490`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2490_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2492`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2492_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2494`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2494_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_6765_1_392` and `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_6765_1_392_q842`; the proofs of `OAI_NumberTheory_ABC_Effective_Fold_Pad_affordable`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.affordable_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_canMove`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.canMove_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1642_1_505`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_505_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_1767`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_1767_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2464`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2464_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2467`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2467_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2478`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2478_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2490`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2490_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2492`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2492_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1790_1_2494`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2494_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_6765_1_392`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_6765_1_392_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_fits_node`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.fits_node_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_move` and `OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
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
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Definitions.hex_f1.hex_24.Def_OAIQ842AE001
import Definitions.hex_ec.hex_19.Def_OAIQ842AE002

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec83087_3808_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3808_1_15

@[reducible] noncomputable def ec83087_3808_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_3808_1_35

@[reducible] noncomputable def ec83087_3808_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3808_1_112

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_0 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_92 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_46 ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_4450_1_47

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_48

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_4450_1_45

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_4450_1_47

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_42

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_108 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_54 m)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_4450_1_48

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_47

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_4450_1_48

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_4450_1_106

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_276 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_100 ec83087_4450_1_45

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_383 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_362 m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_556 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_4450_1_537

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_566 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_556

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_29 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_9 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5475_1_11

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_32 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Fin m :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @Prod.fst (Fin m) (Fin ν) j

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5475_1_11

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_42 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Nat :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @Fin.val m (ec83087_5475_1_32 m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5475_1_28

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_51 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_5 (ec83087_5475_1_42 m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_57 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_51 m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_58 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @Int.cast Real Real.instIntCast (@Nat.cast Int instNatCastInt (ec83087_5475_1_42 m ν j))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_62 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_58 m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_66 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @abs Real Real.lattice Real.instAddGroup (ec83087_5475_1_58 m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_75 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_66 m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5475_1_108

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5746_1_22

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_39 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_13 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5746_1_22

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5746_1_36

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5746_1_108

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_221 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5791_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5791_1_156

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_5791_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_259 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5791_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_262 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_266 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5791_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5791_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_276 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5791_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_5791_1_155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_279 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5791_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_289 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_310 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec83087_5791_1_144 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_311 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_411 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_262 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_430 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_437 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7839465020631392678532539744256) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_443 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18133887847621759831877615615979) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_445 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594211236990869826170965708499156992) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_448 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594211236990869826170965708499615744) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_451 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_453 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_458 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_460 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 294507920751591424) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_461 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_465 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_469 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3626777569524351966375523123193) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_472 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1813388729421943762059106713600) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_473 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1813388784762175983187761561600) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_475 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 38942227627433644927940408672230812155904) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_476 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 294507920751591424000) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_477 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 883523762254774272000) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_478 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3650535373311207014400) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_479 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1959866255157848169633134149632) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_480 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 38942227627433644927940408672200747384827) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_482 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 38942227627433644927940408672230812155899) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7839465020631392678532539744255) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_490 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12089258196146291747060711424) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_494 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4493834240000) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_495 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 119620743112661631447334912) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_502 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 239241486225323262894669824) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_503 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 29905185778165407861833728) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_504 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_511 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_513 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18133887847621759831877615615993) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_514 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 449383424) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_516 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1959866255157848169633134149631) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_518 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_523 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 184467440737095516160000) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_525 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 55340232221128654848000) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_528 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616000) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_531 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2767011611056432742400) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_532 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 38942227627433644927940408672200747384832) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_534 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_563 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_465

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_724 :
    Int → Real :=
  fun (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_457 t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_729 :
    Int → Real :=
  fun (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_457 t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_837 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_886 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_279 ec83087_5791_1_155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1578 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1525 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1693 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1749 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5791_1_1693

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1826 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1772 m ν)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5850_1_17

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5850_1_17

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5850_1_37

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5850_1_124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6347_1_44

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_6347_1_42

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6347_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_6347_1_44

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6347_1_45

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6347_1_45

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6347_1_44

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_6347_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_6347_1_91 ec83087_6347_1_42

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_587 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6347_1_557

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_605 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6347_1_587

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6711_1_29

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_6711_1_25

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_6711_1_28

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6711_1_27

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6711_1_27

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_6711_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_354 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6711_1_344

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_368 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6711_1_354

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_38

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6711_1g1_40

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_6711_1g1_36

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6711_1g1_42

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_6711_1g1_38

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6711_1g1_40

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6711_1g1_38

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_6711_1g1_76

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_525 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6711_1g1_509

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_533 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6711_1g1_525

end

@[reducible] noncomputable def ec83087_7351_1g2_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec83087_7351_1g2_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g2_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g2_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g2_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g2_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g2_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g2_23

@[reducible] noncomputable def ec83087_7351_1g2_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g2_24

@[reducible] noncomputable def ec83087_7351_1g2_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g2_23

@[reducible] noncomputable def ec83087_7351_1g2_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_7351_1g2_25

@[reducible] noncomputable def ec83087_7351_1g2_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_7351_1g2_21

@[reducible] noncomputable def ec83087_7351_1g2_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec83087_7351_1g2_20

@[reducible] noncomputable def ec83087_7351_1g2_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec83087_7351_1g2_22

@[reducible] noncomputable def ec83087_7351_1g2_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_7351_1g2_46

@[reducible] noncomputable def ec83087_7351_1g2_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_7351_1g2_46

@[reducible] noncomputable def ec83087_7351_1g2_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g2_46

@[reducible] noncomputable def ec83087_7351_1g2_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_7351_1g2_46

@[reducible] noncomputable def ec83087_7351_1g2_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g2_96

@[reducible] noncomputable def ec83087_7351_1g2_325 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_7351_1g2_314

@[reducible] noncomputable def ec83087_7351_1g2_328 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_7351_1g2_319

@[reducible] noncomputable def ec83087_7351_1g2_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec83087_7351_1g2_325

@[reducible] noncomputable def ec83087_7351_1g2_339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g2_328

@[reducible] noncomputable def ec83087_7351_1g4_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g4_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g4_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g4_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g4_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g4_11

@[reducible] noncomputable def ec83087_7351_1g4_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_7351_1g4_31

@[reducible] noncomputable def ec83087_7351_1g4_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_7351_1g4_109

@[reducible] noncomputable def ec83087_7351_1g5_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g5_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g5_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g5_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_7351_1g5_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g5_15

@[reducible] noncomputable def ec83087_7351_1g5_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_7351_1g5_31

@[reducible] noncomputable def ec83087_7351_1g5_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_7351_1g5_98

@[reducible] noncomputable def ec83087_7667_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_7667_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_7667_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_7667_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_7667_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7667_1_8

@[reducible] noncomputable def ec83087_7667_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_7667_1_23

@[reducible] noncomputable def ec83087_7667_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_7667_1_87

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec70722_1642_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_21

@[reducible] noncomputable def ec70722_1642_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_13

@[reducible] noncomputable def ec70722_1642_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_21

@[reducible] noncomputable def ec70722_1642_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1642_1_13

@[reducible] noncomputable def ec70722_1642_1_29 :
    Nat :=
  ec70722_1642_1_27 (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_32 :
    Nat :=
  ec70722_1642_1_23 (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70722_1642_1_25

@[reducible] noncomputable def ec70722_1642_1_37 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_1642_1_29

@[reducible] noncomputable def ec70722_1642_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1642_1_32

@[reducible] noncomputable def ec70722_1642_1_39 :
    Nat :=
  ec70722_1642_1_23 ec70722_1642_1_2

@[reducible] noncomputable def ec70722_1642_1_43 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_1642_1_38

@[reducible] noncomputable def ec70722_1642_1_51 :
    Nat :=
  Nat.add ec70722_1642_1_37 ec70722_1642_1_39

@[reducible] noncomputable def ec70722_1642_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94

@[reducible] noncomputable def ec70722_1642_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94

@[reducible] noncomputable def ec70722_1642_1_98 :
    Nat :=
  ec70722_1642_1_95 (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_99 :
    Nat :=
  ec70722_1642_1_97 (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_101 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1642_1_98

@[reducible] noncomputable def ec70722_1642_1_102 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1642_1_99

@[reducible] noncomputable def ec70722_1642_1_103 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_5

@[reducible] noncomputable def ec70722_1642_1_104 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_5

@[reducible] noncomputable def ec70722_1642_1_105 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1642_1_103

@[reducible] noncomputable def ec70722_1642_1_106 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70722_1642_1_104

@[reducible] noncomputable def ec70722_1642_1_107 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_19

@[reducible] noncomputable def ec70722_1642_1_108 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_19

@[reducible] noncomputable def ec70722_1642_1_109 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1642_1_104

@[reducible] noncomputable def ec70722_1642_1_110 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_30

@[reducible] noncomputable def ec70722_1642_1_111 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1642_1_107

@[reducible] noncomputable def ec70722_1642_1_112 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_30

@[reducible] noncomputable def ec70722_1642_1_113 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24715358028)) ec70722_1642_1_109

@[reducible] noncomputable def ec70722_1642_1_114 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_36

@[reducible] noncomputable def ec70722_1642_1_117 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_1642_1_112

@[reducible] noncomputable def ec70722_1642_1_119 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1642_1_110

@[reducible] noncomputable def ec70722_1642_1_120 :
    Nat :=
  Nat.mul (nat_lit 406) ec70722_1642_1_110

@[reducible] noncomputable def ec70722_1642_1_122 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_36

@[reducible] noncomputable def ec70722_1642_1_124 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_40

@[reducible] noncomputable def ec70722_1642_1_125 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_40

@[reducible] noncomputable def ec70722_1642_1_126 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_45

@[reducible] noncomputable def ec70722_1642_1_127 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_45

@[reducible] noncomputable def ec70722_1642_1_128 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_47

@[reducible] noncomputable def ec70722_1642_1_129 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_47

@[reducible] noncomputable def ec70722_1642_1_130 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_49

@[reducible] noncomputable def ec70722_1642_1_131 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_49

@[reducible] noncomputable def ec70722_1642_1_132 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_54

@[reducible] noncomputable def ec70722_1642_1_133 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_54

@[reducible] noncomputable def ec70722_1642_1_134 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1642_1_132

@[reducible] noncomputable def ec70722_1642_1_135 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1642_1_133

@[reducible] noncomputable def ec70722_1642_1_136 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_66

@[reducible] noncomputable def ec70722_1642_1_137 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_66

@[reducible] noncomputable def ec70722_1642_1_138 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_72

@[reducible] noncomputable def ec70722_1642_1_139 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_72

@[reducible] noncomputable def ec70722_1642_1_140 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_75

@[reducible] noncomputable def ec70722_1642_1_141 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_75

@[reducible] noncomputable def ec70722_1642_1_143 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_76

@[reducible] noncomputable def ec70722_1642_1_144 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_76

@[reducible] noncomputable def ec70722_1642_1_146 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_77

@[reducible] noncomputable def ec70722_1642_1_147 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_77

@[reducible] noncomputable def ec70722_1642_1_148 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_80

@[reducible] noncomputable def ec70722_1642_1_149 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_80

@[reducible] noncomputable def ec70722_1642_1_150 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_81

@[reducible] noncomputable def ec70722_1642_1_151 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_81

@[reducible] noncomputable def ec70722_1642_1_152 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_82

@[reducible] noncomputable def ec70722_1642_1_153 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_82

@[reducible] noncomputable def ec70722_1642_1_154 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_86

@[reducible] noncomputable def ec70722_1642_1_155 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_86

@[reducible] noncomputable def ec70722_1642_1_156 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_88

@[reducible] noncomputable def ec70722_1642_1_157 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_88

@[reducible] noncomputable def ec70722_1642_1_158 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_89

@[reducible] noncomputable def ec70722_1642_1_159 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_89

@[reducible] noncomputable def ec70722_1642_1_160 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_90

@[reducible] noncomputable def ec70722_1642_1_161 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_90

@[reducible] noncomputable def ec70722_1642_1_162 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70722_1642_1_158

@[reducible] noncomputable def ec70722_1642_1_164 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1642_1_161

@[reducible] noncomputable def ec70722_1642_1_165 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_91

@[reducible] noncomputable def ec70722_1642_1_166 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_91

@[reducible] noncomputable def ec70722_1642_1_167 :
    Nat :=
  Nat.mul (nat_lit 510) ec70722_1642_1_160

@[reducible] noncomputable def ec70722_1642_1_168 :
    Nat :=
  ec70722_1642_1_97 ec70722_1642_1_92

@[reducible] noncomputable def ec70722_1642_1_169 :
    Nat :=
  ec70722_1642_1_95 ec70722_1642_1_92

@[reducible] noncomputable def ec70722_1642_1_170 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1642_1_166

@[reducible] noncomputable def ec70722_1642_1_171 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1642_1_168

@[reducible] noncomputable def ec70722_1642_1_172 :
    Nat :=
  Nat.add ec70722_1642_1_101 ec70722_1642_1_108

@[reducible] noncomputable def ec70722_1642_1_173 :
    Nat :=
  Nat.add ec70722_1642_1_112 ec70722_1642_1_98

@[reducible] noncomputable def ec70722_1642_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16646374399)) ec70722_1642_1_173

@[reducible] noncomputable def ec70722_1642_1_176 :
    Nat :=
  Nat.add ec70722_1642_1_105 ec70722_1642_1_119

@[reducible] noncomputable def ec70722_1642_1_177 :
    Nat :=
  Nat.add ec70722_1642_1_111 ec70722_1642_1_120

@[reducible] noncomputable def ec70722_1642_1_178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 552712040)) ec70722_1642_1_176

@[reducible] noncomputable def ec70722_1642_1_179 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec70722_1642_1_177

@[reducible] noncomputable def ec70722_1642_1_180 :
    Nat :=
  Nat.add ec70722_1642_1_102 ec70722_1642_1_131

@[reducible] noncomputable def ec70722_1642_1_181 :
    Nat :=
  Nat.add ec70722_1642_1_128 ec70722_1642_1_114

@[reducible] noncomputable def ec70722_1642_1_182 :
    Nat :=
  ec70722_1642_1_1 ec70722_1642_1_181

@[reducible] noncomputable def ec70722_1642_1_183 :
    Nat :=
  Nat.add ec70722_1642_1_117 ec70722_1642_1_135

@[reducible] noncomputable def ec70722_1642_1_184 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65024999)) ec70722_1642_1_183

@[reducible] noncomputable def ec70722_1642_1_185 :
    Nat :=
  Nat.add ec70722_1642_1_127 ec70722_1642_1_136

@[reducible] noncomputable def ec70722_1642_1_186 :
    Nat :=
  Nat.add ec70722_1642_1_146 ec70722_1642_1_106

@[reducible] noncomputable def ec70722_1642_1_187 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_185

@[reducible] noncomputable def ec70722_1642_1_188 :
    Nat :=
  Nat.add ec70722_1642_1_134 ec70722_1642_1_130

@[reducible] noncomputable def ec70722_1642_1_189 :
    Nat :=
  Nat.add ec70722_1642_1_143 ec70722_1642_1_126

@[reducible] noncomputable def ec70722_1642_1_190 :
    Nat :=
  ec70722_1642_1_1 ec70722_1642_1_188

@[reducible] noncomputable def ec70722_1642_1_191 :
    Nat :=
  Nat.add ec70722_1642_1_149 ec70722_1642_1_124

@[reducible] noncomputable def ec70722_1642_1_192 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_189

@[reducible] noncomputable def ec70722_1642_1_193 :
    Nat :=
  ec70722_1642_1_7 ec70722_1642_1_191

@[reducible] noncomputable def ec70722_1642_1_194 :
    Nat :=
  Nat.add ec70722_1642_1_139 ec70722_1642_1_141

@[reducible] noncomputable def ec70722_1642_1_195 :
    Nat :=
  Nat.add ec70722_1642_1_122 ec70722_1642_1_166

@[reducible] noncomputable def ec70722_1642_1_196 :
    Nat :=
  Nat.add ec70722_1642_1_147 ec70722_1642_1_144

@[reducible] noncomputable def ec70722_1642_1_197 :
    Nat :=
  ec70722_1642_1_1 ec70722_1642_1_195

@[reducible] noncomputable def ec70722_1642_1_198 :
    Nat :=
  Nat.add ec70722_1642_1_125 ec70722_1642_1_169

@[reducible] noncomputable def ec70722_1642_1_200 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_196

@[reducible] noncomputable def ec70722_1642_1_201 :
    Nat :=
  Nat.add ec70722_1642_1_140 ec70722_1642_1_153

@[reducible] noncomputable def ec70722_1642_1_202 :
    Nat :=
  ec70722_1642_1_7 ec70722_1642_1_198

@[reducible] noncomputable def ec70722_1642_1_203 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_201

@[reducible] noncomputable def ec70722_1642_1_204 :
    Nat :=
  Nat.add ec70722_1642_1_150 ec70722_1642_1_148

@[reducible] noncomputable def ec70722_1642_1_206 :
    Nat :=
  ec70722_1642_1_7 ec70722_1642_1_204

@[reducible] noncomputable def ec70722_1642_1_207 :
    Nat :=
  Nat.add ec70722_1642_1_154 ec70722_1642_1_156

@[reducible] noncomputable def ec70722_1642_1_208 :
    Nat :=
  Nat.add ec70722_1642_1_113 ec70722_1642_1_178

@[reducible] noncomputable def ec70722_1642_1_209 :
    Nat :=
  Nat.add ec70722_1642_1_151 ec70722_1642_1_167

@[reducible] noncomputable def ec70722_1642_1_211 :
    Nat :=
  ec70722_1642_1_7 ec70722_1642_1_209

@[reducible] noncomputable def ec70722_1642_1_212 :
    Nat :=
  Nat.add ec70722_1642_1_155 ec70722_1642_1_170

@[reducible] noncomputable def ec70722_1642_1_213 :
    Nat :=
  Nat.add ec70722_1642_1_171 ec70722_1642_1_152

@[reducible] noncomputable def ec70722_1642_1_214 :
    Nat :=
  Nat.add ec70722_1642_1_164 ec70722_1642_1_159

@[reducible] noncomputable def ec70722_1642_1_215 :
    Nat :=
  Nat.add ec70722_1642_1_180 ec70722_1642_1_129

@[reducible] noncomputable def ec70722_1642_1_216 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_212

@[reducible] noncomputable def ec70722_1642_1_217 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_213

@[reducible] noncomputable def ec70722_1642_1_218 :
    Nat :=
  Nat.add ec70722_1642_1_165 ec70722_1642_1_160

@[reducible] noncomputable def ec70722_1642_1_219 :
    Nat :=
  ec70722_1642_1_1 ec70722_1642_1_215

@[reducible] noncomputable def ec70722_1642_1_220 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec70722_1642_1_214

@[reducible] noncomputable def ec70722_1642_1_221 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1664665599)) ec70722_1642_1_218

@[reducible] noncomputable def ec70722_1642_1_222 :
    Nat :=
  Nat.add ec70722_1642_1_157 ec70722_1642_1_172

@[reducible] noncomputable def ec70722_1642_1_224 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_222

@[reducible] noncomputable def ec70722_1642_1_225 :
    Nat :=
  Nat.add ec70722_1642_1_137 ec70722_1642_1_194

@[reducible] noncomputable def ec70722_1642_1_226 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_225

@[reducible] noncomputable def ec70722_1642_1_228 :
    Nat :=
  Nat.add ec70722_1642_1_162 ec70722_1642_1_186

@[reducible] noncomputable def ec70722_1642_1_229 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_228

@[reducible] noncomputable def ec70722_1642_1_230 :
    Nat :=
  Nat.add ec70722_1642_1_179 ec70722_1642_1_182

@[reducible] noncomputable def ec70722_1642_1_232 :
    Nat :=
  Nat.add ec70722_1642_1_138 ec70722_1642_1_207

@[reducible] noncomputable def ec70722_1642_1_233 :
    Nat :=
  ec70722_1642_1_0 ec70722_1642_1_232

@[reducible] noncomputable def ec70722_1642_1_234 :
    Nat :=
  Nat.add ec70722_1642_1_190 ec70722_1642_1_184

@[reducible] noncomputable def ec70722_1642_1_235 :
    Nat :=
  Nat.add ec70722_1642_1_200 ec70722_1642_1_206

@[reducible] noncomputable def ec70722_1642_1_236 :
    Nat :=
  Nat.add ec70722_1642_1_221 ec70722_1642_1_187

@[reducible] noncomputable def ec70722_1642_1_237 :
    Nat :=
  Nat.add ec70722_1642_1_202 ec70722_1642_1_208

@[reducible] noncomputable def ec70722_1642_1_239 :
    Nat :=
  Nat.add ec70722_1642_1_175 ec70722_1642_1_230

@[reducible] noncomputable def ec70722_1642_1_240 :
    Nat :=
  Nat.add ec70722_1642_1_220 ec70722_1642_1_211

@[reducible] noncomputable def ec70722_1642_1_241 :
    Nat :=
  Nat.add ec70722_1642_1_192 ec70722_1642_1_229

@[reducible] noncomputable def ec70722_1642_1_242 :
    Nat :=
  Nat.add ec70722_1642_1_217 ec70722_1642_1_224

@[reducible] noncomputable def ec70722_1642_1_244 :
    Nat :=
  Nat.add ec70722_1642_1_219 ec70722_1642_1_234

@[reducible] noncomputable def ec70722_1642_1_245 :
    Nat :=
  Nat.add ec70722_1642_1_193 ec70722_1642_1_235

@[reducible] noncomputable def ec70722_1642_1_247 :
    Nat :=
  Nat.add ec70722_1642_1_226 ec70722_1642_1_233

@[reducible] noncomputable def ec70722_1642_1_249 :
    Nat :=
  Nat.add ec70722_1642_1_197 ec70722_1642_1_241

@[reducible] noncomputable def ec70722_1642_1_250 :
    Nat :=
  Nat.add ec70722_1642_1_203 ec70722_1642_1_240

@[reducible] noncomputable def ec70722_1642_1_252 :
    Nat :=
  Nat.add ec70722_1642_1_216 ec70722_1642_1_242

@[reducible] noncomputable def ec70722_1642_1_257 :
    Nat :=
  Nat.add ec70722_1642_1_236 ec70722_1642_1_247

@[reducible] noncomputable def ec70722_1642_1_258 :
    Nat :=
  Nat.add ec70722_1642_1_237 ec70722_1642_1_245

@[reducible] noncomputable def ec70722_1642_1_259 :
    Nat :=
  Nat.add ec70722_1642_1_239 ec70722_1642_1_244

@[reducible] noncomputable def ec70722_1642_1_265 :
    Nat :=
  Nat.add ec70722_1642_1_250 ec70722_1642_1_252

@[reducible] noncomputable def ec70722_1642_1_281 :
    Nat :=
  Nat.add ec70722_1642_1_249 ec70722_1642_1_257

@[reducible] noncomputable def ec70722_1642_1_284 :
    Nat :=
  Nat.add ec70722_1642_1_258 ec70722_1642_1_265

@[reducible] noncomputable def ec70722_1642_1_285 :
    Nat :=
  Nat.add ec70722_1642_1_259 ec70722_1642_1_281

@[reducible] noncomputable def ec70722_1790_1_60 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_1790_1_27 σ)

@[reducible] noncomputable def ec70722_1790_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1790_1_39

@[reducible] noncomputable def ec70722_1790_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec70722_1790_1_44

@[reducible] noncomputable def ec70722_1790_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_73

@[reducible] noncomputable def ec70722_1790_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec70722_1790_1_48

@[reducible] noncomputable def ec70722_1790_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_73

@[reducible] noncomputable def ec70722_1790_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_77

@[reducible] noncomputable def ec70722_1790_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1790_1_48

@[reducible] noncomputable def ec70722_1790_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_1790_1_40

@[reducible] noncomputable def ec70722_1790_1_89 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70722_1790_1_42 m)

@[reducible] noncomputable def ec70722_1790_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70722_1790_1_40

@[reducible] noncomputable def ec70722_1790_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1790_1_40

@[reducible] noncomputable def ec70722_1790_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_77

@[reducible] noncomputable def ec70722_1790_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_63

@[reducible] noncomputable def ec70722_1790_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1790_1_45

@[reducible] noncomputable def ec70722_1790_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1790_1_48

@[reducible] noncomputable def ec70722_1790_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_78

@[reducible] noncomputable def ec70722_1790_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_78

@[reducible] noncomputable def ec70722_1790_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_63

@[reducible] noncomputable def ec70722_1790_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1790_1_40

@[reducible] noncomputable def ec70722_1790_1_111 :
    Nat :=
  ec70722_1790_1_95 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_112 :
    Nat :=
  ec70722_1790_1_102 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_117 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_98 m)

@[reducible] noncomputable def ec70722_1790_1_122 :
    Nat :=
  ec70722_1790_1_85 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_123 :
    Nat :=
  ec70722_1790_1_104 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_124 :
    Nat :=
  ec70722_1790_1_92 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_126 :
    Nat :=
  ec70722_1790_1_81 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_130 :
    Nat :=
  ec70722_1790_1_84 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_138 :
    Nat :=
  ec70722_1790_1_103 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_129

@[reducible] noncomputable def ec70722_1790_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_121

@[reducible] noncomputable def ec70722_1790_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_125

@[reducible] noncomputable def ec70722_1790_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_129

@[reducible] noncomputable def ec70722_1790_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_133

@[reducible] noncomputable def ec70722_1790_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_109

@[reducible] noncomputable def ec70722_1790_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_107

@[reducible] noncomputable def ec70722_1790_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_125

@[reducible] noncomputable def ec70722_1790_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_127

@[reducible] noncomputable def ec70722_1790_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_127

@[reducible] noncomputable def ec70722_1790_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_133

@[reducible] noncomputable def ec70722_1790_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_107

@[reducible] noncomputable def ec70722_1790_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_109

@[reducible] noncomputable def ec70722_1790_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_121

@[reducible] noncomputable def ec70722_1790_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_163 :
    Nat :=
  ec70722_1790_1_84 ec70722_1790_1_37

@[reducible] noncomputable def ec70722_1790_1_165 :
    Nat :=
  ec70722_1790_1_158 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_168 :
    Nat :=
  ec70722_1790_1_161 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_169 :
    Nat :=
  ec70722_1790_1_157 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_170 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_112

@[reducible] noncomputable def ec70722_1790_1_172 :
    Nat :=
  ec70722_1790_1_149 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_173 :
    Nat :=
  ec70722_1790_1_147 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_174 :
    Nat :=
  Nat.mul (nat_lit 70) ec70722_1790_1_130

@[reducible] noncomputable def ec70722_1790_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_111

@[reducible] noncomputable def ec70722_1790_1_176 :
    Nat :=
  ec70722_1790_1_102 ec70722_1790_1_19

@[reducible] noncomputable def ec70722_1790_1_177 :
    Nat :=
  ec70722_1790_1_104 ec70722_1790_1_30

@[reducible] noncomputable def ec70722_1790_1_179 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_124

@[reducible] noncomputable def ec70722_1790_1_186 :
    Nat :=
  ec70722_1790_1_144 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_189 :
    Nat :=
  ec70722_1790_1_95 ec70722_1790_1_30

@[reducible] noncomputable def ec70722_1790_1_190 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_1790_1_122

@[reducible] noncomputable def ec70722_1790_1_194 :
    Nat :=
  ec70722_1790_1_151 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_195 :
    Nat :=
  ec70722_1790_1_159 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_197 :
    Nat :=
  ec70722_1790_1_81 ec70722_1790_1_37

@[reducible] noncomputable def ec70722_1790_1_198 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_138

@[reducible] noncomputable def ec70722_1790_1_199 :
    Nat :=
  ec70722_1790_1_92 ec70722_1790_1_22

@[reducible] noncomputable def ec70722_1790_1_201 :
    Nat :=
  ec70722_1790_1_143 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_202 :
    Nat :=
  ec70722_1790_1_142 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_203 :
    Nat :=
  ec70722_1790_1_146 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_204 :
    Nat :=
  ec70722_1790_1_148 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_206 :
    Nat :=
  ec70722_1790_1_160 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_207 :
    Nat :=
  ec70722_1790_1_140 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_193

@[reducible] noncomputable def ec70722_1790_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_187

@[reducible] noncomputable def ec70722_1790_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_193

@[reducible] noncomputable def ec70722_1790_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_187

@[reducible] noncomputable def ec70722_1790_1_214 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_189

@[reducible] noncomputable def ec70722_1790_1_216 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_186

@[reducible] noncomputable def ec70722_1790_1_218 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70722_1790_1_194

@[reducible] noncomputable def ec70722_1790_1_219 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_88 ec70722_1790_1_48

@[reducible] noncomputable def ec70722_1790_1_220 :
    Nat :=
  ec70722_1790_1_209 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_221 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_177

@[reducible] noncomputable def ec70722_1790_1_223 :
    Nat :=
  ec70722_1790_1_146 ec70722_1790_1_7

@[reducible] noncomputable def ec70722_1790_1_224 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_1790_1_165

@[reducible] noncomputable def ec70722_1790_1_225 :
    Nat :=
  ec70722_1790_1_210 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_226 :
    Nat :=
  ec70722_1790_1_144 ec70722_1790_1_19

@[reducible] noncomputable def ec70722_1790_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44

@[reducible] noncomputable def ec70722_1790_1_232 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_189

@[reducible] noncomputable def ec70722_1790_1_233 :
    Nat :=
  ec70722_1790_1_147 ec70722_1790_1_18

@[reducible] noncomputable def ec70722_1790_1_236 :
    Nat :=
  ec70722_1790_1_161 ec70722_1790_1_29

@[reducible] noncomputable def ec70722_1790_1_237 :
    Nat :=
  ec70722_1790_1_142 ec70722_1790_1_29

@[reducible] noncomputable def ec70722_1790_1_239 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70722_1790_1_117 m ec70722_1790_1_41

@[reducible] noncomputable def ec70722_1790_1_240 :
    Nat :=
  ec70722_1790_1_211 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_243 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_105 ec70722_1790_1_39

@[reducible] noncomputable def ec70722_1790_1_245 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1790_1_202

@[reducible] noncomputable def ec70722_1790_1_247 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_1790_1_203

@[reducible] noncomputable def ec70722_1790_1_248 :
    Nat :=
  ec70722_1790_1_157 ec70722_1790_1_33

@[reducible] noncomputable def ec70722_1790_1_249 :
    Nat :=
  ec70722_1790_1_143 ec70722_1790_1_2

@[reducible] noncomputable def ec70722_1790_1_250 :
    Nat :=
  ec70722_1790_1_159 ec70722_1790_1_12

@[reducible] noncomputable def ec70722_1790_1_251 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_197

@[reducible] noncomputable def ec70722_1790_1_252 :
    Nat :=
  ec70722_1790_1_212 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_256 :
    Nat :=
  ec70722_1790_1_160 ec70722_1790_1_18

@[reducible] noncomputable def ec70722_1790_1_258 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1790_1_173

@[reducible] noncomputable def ec70722_1790_1_259 :
    Nat :=
  ec70722_1790_1_149 ec70722_1790_1_2

@[reducible] noncomputable def ec70722_1790_1_260 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_1790_1_201

@[reducible] noncomputable def ec70722_1790_1_263 :
    Nat :=
  ec70722_1790_1_140 ec70722_1790_1_19

@[reducible] noncomputable def ec70722_1790_1_264 :
    Nat :=
  ec70722_1790_1_158 ec70722_1790_1_7

@[reducible] noncomputable def ec70722_1790_1_265 :
    Nat :=
  ec70722_1790_1_151 ec70722_1790_1_33

@[reducible] noncomputable def ec70722_1790_1_266 :
    Nat :=
  ec70722_1790_1_148 ec70722_1790_1_12

@[reducible] noncomputable def ec70722_1790_1_267 :
    Nat → Nat :=
  Nat.add ec70722_1790_1_224

@[reducible] noncomputable def ec70722_1790_1_268 :
    Nat :=
  ec70722_1790_1_28 ec70722_1790_1_170

@[reducible] noncomputable def ec70722_1790_1_271 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_1790_1_179

@[reducible] noncomputable def ec70722_1790_1_280 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_256

@[reducible] noncomputable def ec70722_1790_1_281 :
    Nat :=
  ec70722_1790_1_157 ec70722_1790_1_72

@[reducible] noncomputable def ec70722_1790_1_283 :
    Nat :=
  ec70722_1790_1_151 ec70722_1790_1_72

@[reducible] noncomputable def ec70722_1790_1_284 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_220

@[reducible] noncomputable def ec70722_1790_1_285 :
    Nat :=
  ec70722_1790_1_142 ec70722_1790_1_66

@[reducible] noncomputable def ec70722_1790_1_286 :
    Nat :=
  ec70722_1790_1_147 ec70722_1790_1_55

@[reducible] noncomputable def ec70722_1790_1_287 :
    Nat :=
  ec70722_1790_1_148 ec70722_1790_1_52

@[reducible] noncomputable def ec70722_1790_1_288 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_236

@[reducible] noncomputable def ec70722_1790_1_289 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_1790_1_240

@[reducible] noncomputable def ec70722_1790_1_290 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70722_1790_1_225

@[reducible] noncomputable def ec70722_1790_1_292 :
    Nat :=
  ec70722_1790_1_159 ec70722_1790_1_52

@[reducible] noncomputable def ec70722_1790_1_294 :
    Nat :=
  ec70722_1790_1_160 ec70722_1790_1_55

@[reducible] noncomputable def ec70722_1790_1_295 :
    Nat :=
  ec70722_1790_1_146 ec70722_1790_1_76

@[reducible] noncomputable def ec70722_1790_1_296 :
    Nat :=
  ec70722_1790_1_209 ec70722_1790_1_13

@[reducible] noncomputable def ec70722_1790_1_297 :
    Nat :=
  ec70722_1790_1_161 ec70722_1790_1_66

@[reducible] noncomputable def ec70722_1790_1_298 :
    Nat :=
  ec70722_1790_1_212 ec70722_1790_1_24

@[reducible] noncomputable def ec70722_1790_1_299 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_1790_1_233

@[reducible] noncomputable def ec70722_1790_1_301 :
    Nat :=
  ec70722_1790_1_158 ec70722_1790_1_76

@[reducible] noncomputable def ec70722_1790_1_302 :
    Nat :=
  ec70722_1790_1_144 ec70722_1790_1_78

@[reducible] noncomputable def ec70722_1790_1_303 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_265

@[reducible] noncomputable def ec70722_1790_1_304 :
    Nat :=
  ec70722_1790_1_143 ec70722_1790_1_64

@[reducible] noncomputable def ec70722_1790_1_305 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1790_1_225

@[reducible] noncomputable def ec70722_1790_1_306 :
    Nat :=
  Nat.mul (nat_lit 12800) ec70722_1790_1_248

@[reducible] noncomputable def ec70722_1790_1_308 :
    Nat :=
  ec70722_1790_1_140 ec70722_1790_1_78

@[reducible] noncomputable def ec70722_1790_1_309 :
    Nat :=
  ec70722_1790_1_149 ec70722_1790_1_64

@[reducible] noncomputable def ec70722_1790_1_310 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_223

@[reducible] noncomputable def ec70722_1790_1_311 :
    Nat :=
  ec70722_1790_1_210 ec70722_1790_1_24

@[reducible] noncomputable def ec70722_1790_1_312 :
    Nat :=
  Nat.mul (nat_lit 7) ec70722_1790_1_220

@[reducible] noncomputable def ec70722_1790_1_313 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_226

@[reducible] noncomputable def ec70722_1790_1_314 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_264

@[reducible] noncomputable def ec70722_1790_1_320 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_300

@[reducible] noncomputable def ec70722_1790_1_321 :
    Nat :=
  ec70722_1790_1_9 ec70722_1790_1_214

@[reducible] noncomputable def ec70722_1790_1_322 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_300

@[reducible] noncomputable def ec70722_1790_1_323 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_295

@[reducible] noncomputable def ec70722_1790_1_324 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_311

@[reducible] noncomputable def ec70722_1790_1_325 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_309

@[reducible] noncomputable def ec70722_1790_1_328 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_287

@[reducible] noncomputable def ec70722_1790_1_329 :
    Nat :=
  ec70722_1790_1_212 ec70722_1790_1_57

@[reducible] noncomputable def ec70722_1790_1_330 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_304

@[reducible] noncomputable def ec70722_1790_1_331 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_302

@[reducible] noncomputable def ec70722_1790_1_332 :
    Nat :=
  ec70722_1790_1_209 ec70722_1790_1_69

@[reducible] noncomputable def ec70722_1790_1_335 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_298

@[reducible] noncomputable def ec70722_1790_1_336 :
    Nat :=
  Nat.mul (nat_lit 128) ec70722_1790_1_296

@[reducible] noncomputable def ec70722_1790_1_337 :
    Nat :=
  ec70722_1790_1_320 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_338 :
    Nat :=
  ec70722_1790_1_211 ec70722_1790_1_69

@[reducible] noncomputable def ec70722_1790_1_339 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_294

@[reducible] noncomputable def ec70722_1790_1_340 :
    Nat :=
  ec70722_1790_1_322 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_341 :
    Nat :=
  ec70722_1790_1_210 ec70722_1790_1_57

@[reducible] noncomputable def ec70722_1790_1_343 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1305)) ec70722_1790_1_284

@[reducible] noncomputable def ec70722_1790_1_344 :
    Nat → Nat :=
  Nat.add ec70722_1790_1_331

@[reducible] noncomputable def ec70722_1790_1_349 :
    Nat :=
  ec70722_1790_1_211 ec70722_1790_1_114

@[reducible] noncomputable def ec70722_1790_1_350 :
    Nat :=
  Nat.add ec70722_1790_1_338 (nat_lit 0)

@[reducible] noncomputable def ec70722_1790_1_351 :
    Nat :=
  ec70722_1790_1_320 ec70722_1790_1_10

@[reducible] noncomputable def ec70722_1790_1_352 :
    Nat :=
  ec70722_1790_1_322 ec70722_1790_1_10

@[reducible] noncomputable def ec70722_1790_1_353 :
    Nat → Real :=
  fun (ν : Nat) ↦ ec70722_1790_1_262 ν ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_354 :
    Nat :=
  ec70722_1790_1_210 ec70722_1790_1_131

@[reducible] noncomputable def ec70722_1790_1_355 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_337

@[reducible] noncomputable def ec70722_1790_1_356 :
    Nat :=
  ec70722_1790_1_209 ec70722_1790_1_114

@[reducible] noncomputable def ec70722_1790_1_357 :
    Nat :=
  ec70722_1790_1_212 ec70722_1790_1_131

@[reducible] noncomputable def ec70722_1790_1_358 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70722_1790_1_340

@[reducible] noncomputable def ec70722_1790_1_359 :
    Nat :=
  Nat.mul (nat_lit 70) ec70722_1790_1_337

@[reducible] noncomputable def ec70722_1790_1_363 :
    Nat :=
  Nat.add ec70722_1790_1_221 ec70722_1790_1_111

@[reducible] noncomputable def ec70722_1790_1_366 :
    Nat :=
  Nat.add ec70722_1790_1_123 ec70722_1790_1_232

@[reducible] noncomputable def ec70722_1790_1_367 :
    Nat :=
  Nat.add ec70722_1790_1_190 ec70722_1790_1_199

@[reducible] noncomputable def ec70722_1790_1_368 :
    Nat :=
  ec70722_1790_1_322 ec70722_1790_1_53

@[reducible] noncomputable def ec70722_1790_1_370 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_352

@[reducible] noncomputable def ec70722_1790_1_371 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_349

@[reducible] noncomputable def ec70722_1790_1_373 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_1790_1_356

@[reducible] noncomputable def ec70722_1790_1_376 :
    Nat :=
  Nat.mul (nat_lit 1280) ec70722_1790_1_357

@[reducible] noncomputable def ec70722_1790_1_377 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_1790_1_351

@[reducible] noncomputable def ec70722_1790_1_379 :
    Nat :=
  Nat.add ec70722_1790_1_198 ec70722_1790_1_176

@[reducible] noncomputable def ec70722_1790_1_382 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec70722_1790_1_350

@[reducible] noncomputable def ec70722_1790_1_384 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1844674407370955161529)) ec70722_1790_1_355

@[reducible] noncomputable def ec70722_1790_1_390 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_380 σ)

@[reducible] noncomputable def ec70722_1790_1_391 :
    Nat :=
  ec70722_1790_1_322 ec70722_1790_1_136

@[reducible] noncomputable def ec70722_1790_1_394 :
    Nat :=
  ec70722_1790_1_320 ec70722_1790_1_136

@[reducible] noncomputable def ec70722_1790_1_407 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_408 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_409 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_410 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_411 :
    Nat :=
  Nat.add ec70722_1790_1_207 ec70722_1790_1_308

@[reducible] noncomputable def ec70722_1790_1_414 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_415 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70722_1790_1_389

@[reducible] noncomputable def ec70722_1790_1_417 :
    Nat :=
  ec70722_1790_1_320 ec70722_1790_1_191

@[reducible] noncomputable def ec70722_1790_1_421 :
    Nat :=
  ec70722_1790_1_322 ec70722_1790_1_191

@[reducible] noncomputable def ec70722_1790_1_423 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_374 (ec70722_1790_1_42 m)

@[reducible] noncomputable def ec70722_1790_1_429 :
    Nat :=
  Nat.add ec70722_1790_1_328 ec70722_1790_1_195

@[reducible] noncomputable def ec70722_1790_1_430 :
    Nat :=
  Nat.add ec70722_1790_1_245 ec70722_1790_1_288

@[reducible] noncomputable def ec70722_1790_1_431 :
    Nat :=
  Nat.add ec70722_1790_1_258 ec70722_1790_1_280

@[reducible] noncomputable def ec70722_1790_1_432 :
    Nat :=
  Nat.add ec70722_1790_1_264 ec70722_1790_1_295

@[reducible] noncomputable def ec70722_1790_1_433 :
    Nat :=
  Nat.add ec70722_1790_1_301 ec70722_1790_1_223

@[reducible] noncomputable def ec70722_1790_1_434 :
    Nat :=
  ec70722_1790_1_322 ec70722_1790_1_254

@[reducible] noncomputable def ec70722_1790_1_435 :
    Nat :=
  ec70722_1790_1_267 ec70722_1790_1_310

@[reducible] noncomputable def ec70722_1790_1_436 :
    Nat :=
  Nat.add ec70722_1790_1_237 ec70722_1790_1_297

@[reducible] noncomputable def ec70722_1790_1_437 :
    Nat :=
  Nat.add ec70722_1790_1_250 ec70722_1790_1_292

@[reducible] noncomputable def ec70722_1790_1_438 :
    Nat :=
  ec70722_1790_1_320 ec70722_1790_1_254

@[reducible] noncomputable def ec70722_1790_1_439 :
    Nat :=
  Nat.add ec70722_1790_1_218 ec70722_1790_1_306

@[reducible] noncomputable def ec70722_1790_1_441 :
    Nat :=
  Nat.add ec70722_1790_1_263 ec70722_1790_1_308

@[reducible] noncomputable def ec70722_1790_1_446 :
    Nat :=
  Nat.add ec70722_1790_1_260 ec70722_1790_1_325

@[reducible] noncomputable def ec70722_1790_1_448 :
    Nat :=
  Nat.add ec70722_1790_1_330 ec70722_1790_1_259

@[reducible] noncomputable def ec70722_1790_1_449 :
    Nat :=
  Nat.add ec70722_1790_1_303 ec70722_1790_1_281

@[reducible] noncomputable def ec70722_1790_1_451 :
    Nat :=
  ec70722_1790_1_267 ec70722_1790_1_323

@[reducible] noncomputable def ec70722_1790_1_452 :
    Nat :=
  ec70722_1790_1_1 ec70722_1790_1_432

@[reducible] noncomputable def ec70722_1790_1_453 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_436

@[reducible] noncomputable def ec70722_1790_1_454 :
    Nat :=
  ec70722_1790_1_9 ec70722_1790_1_439

@[reducible] noncomputable def ec70722_1790_1_456 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec70722_1790_1_431

@[reducible] noncomputable def ec70722_1790_1_458 :
    Nat :=
  ec70722_1790_1_1 ec70722_1790_1_433

@[reducible] noncomputable def ec70722_1790_1_461 :
    Nat :=
  Nat.add ec70722_1790_1_299 ec70722_1790_1_339

@[reducible] noncomputable def ec70722_1790_1_465 :
    Nat :=
  Nat.add ec70722_1790_1_305 ec70722_1790_1_335

@[reducible] noncomputable def ec70722_1790_1_467 :
    Nat :=
  Nat.add ec70722_1790_1_289 ec70722_1790_1_336

@[reducible] noncomputable def ec70722_1790_1_471 :
    Nat :=
  ec70722_1790_1_28 ec70722_1790_1_446

@[reducible] noncomputable def ec70722_1790_1_473 :
    Nat :=
  ec70722_1790_1_1 ec70722_1790_1_448

@[reducible] noncomputable def ec70722_1790_1_474 :
    Nat :=
  ec70722_1790_1_25 ec70722_1790_1_449

@[reducible] noncomputable def ec70722_1790_1_485 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_461

@[reducible] noncomputable def ec70722_1790_1_486 :
    Nat :=
  ec70722_1790_1_25 ec70722_1790_1_465

@[reducible] noncomputable def ec70722_1790_1_487 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_150 ec70722_1790_1_416

@[reducible] noncomputable def ec70722_1790_1_488 :
    Nat :=
  ec70722_1790_1_9 ec70722_1790_1_467

@[reducible] noncomputable def ec70722_1790_1_493 :
    Nat :=
  Nat.add ec70722_1790_1_324 ec70722_1790_1_354

@[reducible] noncomputable def ec70722_1790_1_496 :
    Nat :=
  Nat.add ec70722_1790_1_290 ec70722_1790_1_376

@[reducible] noncomputable def ec70722_1790_1_497 :
    Nat :=
  Nat.add ec70722_1790_1_371 ec70722_1790_1_312

@[reducible] noncomputable def ec70722_1790_1_502 :
    Nat :=
  Nat.add ec70722_1790_1_204 ec70722_1790_1_437

@[reducible] noncomputable def ec70722_1790_1_505 :
    Nat :=
  Nat.add ec70722_1790_1_441 ec70722_1790_1_186

@[reducible] noncomputable def ec70722_1790_1_508 :
    Nat :=
  Nat.add ec70722_1790_1_411 ec70722_1790_1_226

@[reducible] noncomputable def ec70722_1790_1_510 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_496

@[reducible] noncomputable def ec70722_1790_1_511 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec70722_1790_1_497

@[reducible] noncomputable def ec70722_1790_1_519 :
    Nat :=
  Nat.add ec70722_1790_1_370 ec70722_1790_1_359

@[reducible] noncomputable def ec70722_1790_1_528 :
    Nat :=
  ec70722_1790_1_28 ec70722_1790_1_502

@[reducible] noncomputable def ec70722_1790_1_533 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_489 m) (ec70722_1790_1_100 ν)

@[reducible] noncomputable def ec70722_1790_1_539 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1790_1_527

@[reducible] noncomputable def ec70722_1790_1_547 :
    Nat :=
  Nat.add ec70722_1790_1_394 ec70722_1790_1_377

@[reducible] noncomputable def ec70722_1790_1_557 :
    Nat :=
  Nat.add ec70722_1790_1_358 ec70722_1790_1_438

@[reducible] noncomputable def ec70722_1790_1_573 :
    Nat :=
  Nat.add ec70722_1790_1_391 ec70722_1790_1_417

@[reducible] noncomputable def ec70722_1790_1_579 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_557

@[reducible] noncomputable def ec70722_1790_1_585 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_573

@[reducible] noncomputable def ec70722_1790_1_589 :
    Nat :=
  Nat.add ec70722_1790_1_421 ec70722_1790_1_438

@[reducible] noncomputable def ec70722_1790_1_590 :
    Nat :=
  Nat.add ec70722_1790_1_488 ec70722_1790_1_343

@[reducible] noncomputable def ec70722_1790_1_591 :
    Nat :=
  Nat.add ec70722_1790_1_493 ec70722_1790_1_329

@[reducible] noncomputable def ec70722_1790_1_598 :
    Nat :=
  ec70722_1790_1_344 ec70722_1790_1_508

@[reducible] noncomputable def ec70722_1790_1_602 :
    Nat :=
  ec70722_1790_1_344 ec70722_1790_1_505

@[reducible] noncomputable def ec70722_1790_1_604 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec70722_1790_1_591

@[reducible] noncomputable def ec70722_1790_1_606 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_589

@[reducible] noncomputable def ec70722_1790_1_611 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec70722_1790_1_262 ν (ec70722_1790_1_562 m)

@[reducible] noncomputable def ec70722_1790_1_623 :
    Nat :=
  Nat.add ec70722_1790_1_451 ec70722_1790_1_458

@[reducible] noncomputable def ec70722_1790_1_631 :
    Nat :=
  Nat.add ec70722_1790_1_382 ec70722_1790_1_511

@[reducible] noncomputable def ec70722_1790_1_667 :
    Nat :=
  Nat.add ec70722_1790_1_368 ec70722_1790_1_547

@[reducible] noncomputable def ec70722_1790_1_672 :
    Nat :=
  ec70722_1790_1_5 ec70722_1790_1_667

@[reducible] noncomputable def ec70722_1790_1_678 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_675

@[reducible] noncomputable def ec70722_1790_1_679 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_675

@[reducible] noncomputable def ec70722_1790_1_680 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_673

@[reducible] noncomputable def ec70722_1790_1_682 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_673

@[reducible] noncomputable def ec70722_1790_1_683 :
    Nat :=
  ec70722_1790_1_682 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_685 :
    Nat :=
  ec70722_1790_1_678 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_686 :
    Nat :=
  ec70722_1790_1_679 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_687 :
    Nat :=
  ec70722_1790_1_680 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_693 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1790_1_687

@[reducible] noncomputable def ec70722_1790_1_694 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70722_1790_1_683

@[reducible] noncomputable def ec70722_1790_1_695 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_686

@[reducible] noncomputable def ec70722_1790_1_696 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_32

@[reducible] noncomputable def ec70722_1790_1_697 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_36

@[reducible] noncomputable def ec70722_1790_1_698 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_32

@[reducible] noncomputable def ec70722_1790_1_699 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_36

@[reducible] noncomputable def ec70722_1790_1_700 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1790_1_685

@[reducible] noncomputable def ec70722_1790_1_701 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_683

@[reducible] noncomputable def ec70722_1790_1_708 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_54

@[reducible] noncomputable def ec70722_1790_1_709 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_696

@[reducible] noncomputable def ec70722_1790_1_710 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_1790_1_697

@[reducible] noncomputable def ec70722_1790_1_711 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_62

@[reducible] noncomputable def ec70722_1790_1_712 :
    Nat :=
  Nat.mul (nat_lit 406) ec70722_1790_1_696

@[reducible] noncomputable def ec70722_1790_1_714 :
    Nat :=
  Nat.mul (nat_lit 406) ec70722_1790_1_697

@[reducible] noncomputable def ec70722_1790_1_715 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_54

@[reducible] noncomputable def ec70722_1790_1_717 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_696

@[reducible] noncomputable def ec70722_1790_1_718 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_697

@[reducible] noncomputable def ec70722_1790_1_719 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_1790_1_698

@[reducible] noncomputable def ec70722_1790_1_720 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_1790_1_699

@[reducible] noncomputable def ec70722_1790_1_721 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_62

@[reducible] noncomputable def ec70722_1790_1_722 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8176085)) ec70722_1790_1_695

@[reducible] noncomputable def ec70722_1790_1_723 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1096950098508)) ec70722_1790_1_701

@[reducible] noncomputable def ec70722_1790_1_724 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_118

@[reducible] noncomputable def ec70722_1790_1_726 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_128

@[reducible] noncomputable def ec70722_1790_1_727 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_128

@[reducible] noncomputable def ec70722_1790_1_728 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_118

@[reducible] noncomputable def ec70722_1790_1_729 :
    Nat :=
  Nat.add ec70722_1790_1_384 ec70722_1790_1_606

@[reducible] noncomputable def ec70722_1790_1_733 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730

@[reducible] noncomputable def ec70722_1790_1_736 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730

@[reducible] noncomputable def ec70722_1790_1_740 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_164

@[reducible] noncomputable def ec70722_1790_1_743 :
    Nat :=
  ec70722_1790_1_736 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_744 :
    Nat :=
  ec70722_1790_1_733 (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_745 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_208

@[reducible] noncomputable def ec70722_1790_1_746 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_164

@[reducible] noncomputable def ec70722_1790_1_747 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_208

@[reducible] noncomputable def ec70722_1790_1_750 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_31

@[reducible] noncomputable def ec70722_1790_1_751 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_743

@[reducible] noncomputable def ec70722_1790_1_753 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_1790_1_743

@[reducible] noncomputable def ec70722_1790_1_754 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_31

@[reducible] noncomputable def ec70722_1790_1_755 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70722_1790_1_743

@[reducible] noncomputable def ec70722_1790_1_758 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_255

@[reducible] noncomputable def ec70722_1790_1_761 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_215

@[reducible] noncomputable def ec70722_1790_1_762 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_1790_1_744

@[reducible] noncomputable def ec70722_1790_1_763 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_255

@[reducible] noncomputable def ec70722_1790_1_764 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_215

@[reducible] noncomputable def ec70722_1790_1_769 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_282

@[reducible] noncomputable def ec70722_1790_1_772 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_282

@[reducible] noncomputable def ec70722_1790_1_773 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_291

@[reducible] noncomputable def ec70722_1790_1_774 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_51

@[reducible] noncomputable def ec70722_1790_1_776 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_51

@[reducible] noncomputable def ec70722_1790_1_779 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_291

@[reducible] noncomputable def ec70722_1790_1_780 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 558753591820247)) ec70722_1790_1_753

@[reducible] noncomputable def ec70722_1790_1_784 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_134

@[reducible] noncomputable def ec70722_1790_1_785 :
    Nat :=
  Nat.mul (nat_lit 406) ec70722_1790_1_776

@[reducible] noncomputable def ec70722_1790_1_786 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_333

@[reducible] noncomputable def ec70722_1790_1_787 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_334

@[reducible] noncomputable def ec70722_1790_1_788 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_334

@[reducible] noncomputable def ec70722_1790_1_789 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_1790_1_776

@[reducible] noncomputable def ec70722_1790_1_790 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_1790_1_774

@[reducible] noncomputable def ec70722_1790_1_791 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_134

@[reducible] noncomputable def ec70722_1790_1_792 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_1790_1_776

@[reducible] noncomputable def ec70722_1790_1_793 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_333

@[reducible] noncomputable def ec70722_1790_1_797 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_348

@[reducible] noncomputable def ec70722_1790_1_798 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_346

@[reducible] noncomputable def ec70722_1790_1_799 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_346

@[reducible] noncomputable def ec70722_1790_1_800 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_181

@[reducible] noncomputable def ec70722_1790_1_801 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_181

@[reducible] noncomputable def ec70722_1790_1_802 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_348

@[reducible] noncomputable def ec70722_1790_1_803 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_238

@[reducible] noncomputable def ec70722_1790_1_804 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70722_1790_1_800

@[reducible] noncomputable def ec70722_1790_1_806 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_365

@[reducible] noncomputable def ec70722_1790_1_807 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_364

@[reducible] noncomputable def ec70722_1790_1_808 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_364

@[reducible] noncomputable def ec70722_1790_1_809 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_238

@[reducible] noncomputable def ec70722_1790_1_810 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_365

@[reducible] noncomputable def ec70722_1790_1_811 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_809

@[reducible] noncomputable def ec70722_1790_1_812 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_396

@[reducible] noncomputable def ec70722_1790_1_813 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_307

@[reducible] noncomputable def ec70722_1790_1_814 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_397

@[reducible] noncomputable def ec70722_1790_1_815 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_397

@[reducible] noncomputable def ec70722_1790_1_816 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_307

@[reducible] noncomputable def ec70722_1790_1_817 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_396

@[reducible] noncomputable def ec70722_1790_1_818 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_412

@[reducible] noncomputable def ec70722_1790_1_819 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_419

@[reducible] noncomputable def ec70722_1790_1_820 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_817

@[reducible] noncomputable def ec70722_1790_1_822 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_412

@[reducible] noncomputable def ec70722_1790_1_823 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_327

@[reducible] noncomputable def ec70722_1790_1_824 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_327

@[reducible] noncomputable def ec70722_1790_1_825 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_814

@[reducible] noncomputable def ec70722_1790_1_826 :
    Nat :=
  Nat.add ec70722_1790_1_510 ec70722_1790_1_604

@[reducible] noncomputable def ec70722_1790_1_827 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_419

@[reducible] noncomputable def ec70722_1790_1_828 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_428

@[reducible] noncomputable def ec70722_1790_1_829 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_347

@[reducible] noncomputable def ec70722_1790_1_830 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_347

@[reducible] noncomputable def ec70722_1790_1_831 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_824

@[reducible] noncomputable def ec70722_1790_1_833 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_440

@[reducible] noncomputable def ec70722_1790_1_834 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_440

@[reducible] noncomputable def ec70722_1790_1_835 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_428

@[reducible] noncomputable def ec70722_1790_1_837 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_445

@[reducible] noncomputable def ec70722_1790_1_838 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_447

@[reducible] noncomputable def ec70722_1790_1_841 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_361

@[reducible] noncomputable def ec70722_1790_1_842 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_447

@[reducible] noncomputable def ec70722_1790_1_844 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_361

@[reducible] noncomputable def ec70722_1790_1_847 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_445

@[reducible] noncomputable def ec70722_1790_1_854 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_463

@[reducible] noncomputable def ec70722_1790_1_855 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_468

@[reducible] noncomputable def ec70722_1790_1_856 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_468

@[reducible] noncomputable def ec70722_1790_1_857 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_399

@[reducible] noncomputable def ec70722_1790_1_858 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_463

@[reducible] noncomputable def ec70722_1790_1_859 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_399

@[reducible] noncomputable def ec70722_1790_1_860 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_418

@[reducible] noncomputable def ec70722_1790_1_861 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_481

@[reducible] noncomputable def ec70722_1790_1_862 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_481

@[reducible] noncomputable def ec70722_1790_1_863 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_479

@[reducible] noncomputable def ec70722_1790_1_864 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_418

@[reducible] noncomputable def ec70722_1790_1_865 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_479

@[reducible] noncomputable def ec70722_1790_1_866 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_495

@[reducible] noncomputable def ec70722_1790_1_867 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_492

@[reducible] noncomputable def ec70722_1790_1_868 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_442

@[reducible] noncomputable def ec70722_1790_1_869 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_442

@[reducible] noncomputable def ec70722_1790_1_870 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_492

@[reducible] noncomputable def ec70722_1790_1_871 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_495

@[reducible] noncomputable def ec70722_1790_1_872 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_504

@[reducible] noncomputable def ec70722_1790_1_873 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_506

@[reducible] noncomputable def ec70722_1790_1_874 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_504

@[reducible] noncomputable def ec70722_1790_1_875 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_506

@[reducible] noncomputable def ec70722_1790_1_876 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_450

@[reducible] noncomputable def ec70722_1790_1_877 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_450

@[reducible] noncomputable def ec70722_1790_1_878 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_459

@[reducible] noncomputable def ec70722_1790_1_879 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70722_1790_1_873

@[reducible] noncomputable def ec70722_1790_1_880 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_517

@[reducible] noncomputable def ec70722_1790_1_881 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_877

@[reducible] noncomputable def ec70722_1790_1_882 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_514

@[reducible] noncomputable def ec70722_1790_1_883 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_514

@[reducible] noncomputable def ec70722_1790_1_884 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_517

@[reducible] noncomputable def ec70722_1790_1_885 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_459

@[reducible] noncomputable def ec70722_1790_1_887 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_477

@[reducible] noncomputable def ec70722_1790_1_888 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_532

@[reducible] noncomputable def ec70722_1790_1_890 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_531

@[reducible] noncomputable def ec70722_1790_1_891 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_532

@[reducible] noncomputable def ec70722_1790_1_892 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_531

@[reducible] noncomputable def ec70722_1790_1_893 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_477

@[reducible] noncomputable def ec70722_1790_1_894 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_494

@[reducible] noncomputable def ec70722_1790_1_895 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_545

@[reducible] noncomputable def ec70722_1790_1_896 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_494

@[reducible] noncomputable def ec70722_1790_1_897 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_542

@[reducible] noncomputable def ec70722_1790_1_898 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_545

@[reducible] noncomputable def ec70722_1790_1_899 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_542

@[reducible] noncomputable def ec70722_1790_1_900 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_507

@[reducible] noncomputable def ec70722_1790_1_901 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_560

@[reducible] noncomputable def ec70722_1790_1_902 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_554

@[reducible] noncomputable def ec70722_1790_1_904 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_554

@[reducible] noncomputable def ec70722_1790_1_905 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_507

@[reducible] noncomputable def ec70722_1790_1_906 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_560

@[reducible] noncomputable def ec70722_1790_1_908 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_575

@[reducible] noncomputable def ec70722_1790_1_909 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_524

@[reducible] noncomputable def ec70722_1790_1_910 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_524

@[reducible] noncomputable def ec70722_1790_1_912 :
    Nat :=
  Nat.add ec70722_1790_1_519 ec70722_1790_1_729

@[reducible] noncomputable def ec70722_1790_1_913 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_575

@[reducible] noncomputable def ec70722_1790_1_914 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_576

@[reducible] noncomputable def ec70722_1790_1_915 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_576

@[reducible] noncomputable def ec70722_1790_1_918 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_580

@[reducible] noncomputable def ec70722_1790_1_919 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_534

@[reducible] noncomputable def ec70722_1790_1_920 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_582

@[reducible] noncomputable def ec70722_1790_1_921 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_582

@[reducible] noncomputable def ec70722_1790_1_922 :
    Nat :=
  Nat.add ec70722_1790_1_585 ec70722_1790_1_672

@[reducible] noncomputable def ec70722_1790_1_924 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_580

@[reducible] noncomputable def ec70722_1790_1_925 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_534

@[reducible] noncomputable def ec70722_1790_1_927 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_588

@[reducible] noncomputable def ec70722_1790_1_928 :
    Nat :=
  Nat.mul (nat_lit 570) ec70722_1790_1_921

@[reducible] noncomputable def ec70722_1790_1_929 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_918

@[reducible] noncomputable def ec70722_1790_1_930 :
    Nat :=
  Nat.mul (nat_lit 570) ec70722_1790_1_924

@[reducible] noncomputable def ec70722_1790_1_931 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_593

@[reducible] noncomputable def ec70722_1790_1_932 :
    Nat :=
  Nat.mul (nat_lit 510) ec70722_1790_1_920

@[reducible] noncomputable def ec70722_1790_1_933 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_541

@[reducible] noncomputable def ec70722_1790_1_934 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_593

@[reducible] noncomputable def ec70722_1790_1_935 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_541

@[reducible] noncomputable def ec70722_1790_1_936 :
    Nat :=
  Nat.mul (nat_lit 510) ec70722_1790_1_918

@[reducible] noncomputable def ec70722_1790_1_937 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_588

@[reducible] noncomputable def ec70722_1790_1_939 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_595

@[reducible] noncomputable def ec70722_1790_1_940 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_556

@[reducible] noncomputable def ec70722_1790_1_942 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_600

@[reducible] noncomputable def ec70722_1790_1_943 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_556

@[reducible] noncomputable def ec70722_1790_1_944 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_600

@[reducible] noncomputable def ec70722_1790_1_945 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_595

@[reducible] noncomputable def ec70722_1790_1_949 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70722_1790_1_943

@[reducible] noncomputable def ec70722_1790_1_950 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_608

@[reducible] noncomputable def ec70722_1790_1_951 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_608

@[reducible] noncomputable def ec70722_1790_1_952 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_577

@[reducible] noncomputable def ec70722_1790_1_953 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_610

@[reducible] noncomputable def ec70722_1790_1_954 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_577

@[reducible] noncomputable def ec70722_1790_1_955 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_610

@[reducible] noncomputable def ec70722_1790_1_956 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_620

@[reducible] noncomputable def ec70722_1790_1_957 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_581

@[reducible] noncomputable def ec70722_1790_1_958 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_950

@[reducible] noncomputable def ec70722_1790_1_959 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_620

@[reducible] noncomputable def ec70722_1790_1_960 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_614

@[reducible] noncomputable def ec70722_1790_1_961 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_581

@[reducible] noncomputable def ec70722_1790_1_962 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_955

@[reducible] noncomputable def ec70722_1790_1_963 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_614

@[reducible] noncomputable def ec70722_1790_1_964 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_640

@[reducible] noncomputable def ec70722_1790_1_965 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_963

@[reducible] noncomputable def ec70722_1790_1_966 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_635

@[reducible] noncomputable def ec70722_1790_1_968 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_1790_1_960

@[reducible] noncomputable def ec70722_1790_1_969 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_640

@[reducible] noncomputable def ec70722_1790_1_970 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_960

@[reducible] noncomputable def ec70722_1790_1_971 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_635

@[reducible] noncomputable def ec70722_1790_1_972 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_592

@[reducible] noncomputable def ec70722_1790_1_973 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_956

@[reducible] noncomputable def ec70722_1790_1_974 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_959

@[reducible] noncomputable def ec70722_1790_1_975 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_592

@[reducible] noncomputable def ec70722_1790_1_976 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_1790_1_959

@[reducible] noncomputable def ec70722_1790_1_977 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_658

@[reducible] noncomputable def ec70722_1790_1_978 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_658

@[reducible] noncomputable def ec70722_1790_1_979 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_599

@[reducible] noncomputable def ec70722_1790_1_980 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_663

@[reducible] noncomputable def ec70722_1790_1_981 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_964

@[reducible] noncomputable def ec70722_1790_1_982 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_966

@[reducible] noncomputable def ec70722_1790_1_983 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_663

@[reducible] noncomputable def ec70722_1790_1_984 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_599

@[reducible] noncomputable def ec70722_1790_1_985 :
    Nat → Nat :=
  Nat.add ec70722_1790_1_980

@[reducible] noncomputable def ec70722_1790_1_986 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_665

@[reducible] noncomputable def ec70722_1790_1_987 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_609

@[reducible] noncomputable def ec70722_1790_1_988 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_609

@[reducible] noncomputable def ec70722_1790_1_989 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_664

@[reducible] noncomputable def ec70722_1790_1_990 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_664

@[reducible] noncomputable def ec70722_1790_1_991 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_665

@[reducible] noncomputable def ec70722_1790_1_992 :
    Nat :=
  Nat.mul (nat_lit 570) ec70722_1790_1_984

@[reducible] noncomputable def ec70722_1790_1_996 :
    Nat :=
  ec70722_1790_1_678 ec70722_1790_1_669

@[reducible] noncomputable def ec70722_1790_1_997 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_619

@[reducible] noncomputable def ec70722_1790_1_998 :
    Nat :=
  ec70722_1790_1_682 ec70722_1790_1_670

@[reducible] noncomputable def ec70722_1790_1_999 :
    Nat :=
  ec70722_1790_1_679 ec70722_1790_1_669

@[reducible] noncomputable def ec70722_1790_1_1000 :
    Nat :=
  ec70722_1790_1_680 ec70722_1790_1_670

@[reducible] noncomputable def ec70722_1790_1_1001 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_619

@[reducible] noncomputable def ec70722_1790_1_1002 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_628

@[reducible] noncomputable def ec70722_1790_1_1003 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70722_1790_1_1001

@[reducible] noncomputable def ec70722_1790_1_1004 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_1000

@[reducible] noncomputable def ec70722_1790_1_1005 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_999

@[reducible] noncomputable def ec70722_1790_1_1006 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_628

@[reducible] noncomputable def ec70722_1790_1_1007 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_998

@[reducible] noncomputable def ec70722_1790_1_1008 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_996

@[reducible] noncomputable def ec70722_1790_1_1009 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_655

@[reducible] noncomputable def ec70722_1790_1_1010 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_655

@[reducible] noncomputable def ec70722_1790_1_1011 :
    Nat → Nat :=
  Nat.add ec70722_1790_1_1009

@[reducible] noncomputable def ec70722_1790_1_1012 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_666

@[reducible] noncomputable def ec70722_1790_1_1013 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_666

@[reducible] noncomputable def ec70722_1790_1_1014 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_668

@[reducible] noncomputable def ec70722_1790_1_1015 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_668

@[reducible] noncomputable def ec70722_1790_1_1016 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_1013

@[reducible] noncomputable def ec70722_1790_1_1017 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_677

@[reducible] noncomputable def ec70722_1790_1_1018 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_1790_1_1015

@[reducible] noncomputable def ec70722_1790_1_1019 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_1014

@[reducible] noncomputable def ec70722_1790_1_1020 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_677

@[reducible] noncomputable def ec70722_1790_1_1021 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_1790_1_1015

@[reducible] noncomputable def ec70722_1790_1_1024 :
    Nat :=
  Nat.add ec70722_1790_1_693 ec70722_1790_1_709

@[reducible] noncomputable def ec70722_1790_1_1025 :
    Nat :=
  Nat.add ec70722_1790_1_700 ec70722_1790_1_718

@[reducible] noncomputable def ec70722_1790_1_1026 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_688

@[reducible] noncomputable def ec70722_1790_1_1027 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_1017

@[reducible] noncomputable def ec70722_1790_1_1028 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_688

@[reducible] noncomputable def ec70722_1790_1_1030 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_702

@[reducible] noncomputable def ec70722_1790_1_1032 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_702

@[reducible] noncomputable def ec70722_1790_1_1034 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16092345960)) ec70722_1790_1_1024

@[reducible] noncomputable def ec70722_1790_1_1035 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 118493)) ec70722_1790_1_1025

@[reducible] noncomputable def ec70722_1790_1_1036 :
    Nat :=
  ec70722_1790_1_736 ec70722_1790_1_707

@[reducible] noncomputable def ec70722_1790_1_1037 :
    Nat :=
  ec70722_1790_1_733 ec70722_1790_1_707

@[reducible] noncomputable def ec70722_1790_1_1038 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_1790_1_1037

@[reducible] noncomputable def ec70722_1790_1_1039 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_1790_1_1036

@[reducible] noncomputable def ec70722_1790_1_1040 :
    Nat :=
  Nat.add ec70722_1790_1_747 ec70722_1790_1_721

@[reducible] noncomputable def ec70722_1790_1_1041 :
    Nat :=
  Nat.add ec70722_1790_1_746 ec70722_1790_1_708

@[reducible] noncomputable def ec70722_1790_1_1054 :
    Nat :=
  ec70722_1790_1_14 ec70722_1790_1_1041

@[reducible] noncomputable def ec70722_1790_1_1056 :
    Nat :=
  ec70722_1790_1_23 ec70722_1790_1_1040

@[reducible] noncomputable def ec70722_1790_1_1062 :
    Nat :=
  Nat.add ec70722_1790_1_754 ec70722_1790_1_751

@[reducible] noncomputable def ec70722_1790_1_1063 :
    Nat :=
  ec70722_1790_1_15 ec70722_1790_1_1062

@[reducible] noncomputable def ec70722_1790_1_1064 :
    Nat :=
  Nat.add ec70722_1790_1_762 ec70722_1790_1_792

@[reducible] noncomputable def ec70722_1790_1_1070 :
    Nat :=
  Nat.add ec70722_1790_1_579 ec70722_1790_1_922

@[reducible] noncomputable def ec70722_1790_1_1071 :
    Nat :=
  Nat.add ec70722_1790_1_727 ec70722_1790_1_812

@[reducible] noncomputable def ec70722_1790_1_1072 :
    Nat :=
  Nat.add ec70722_1790_1_724 ec70722_1790_1_815

@[reducible] noncomputable def ec70722_1790_1_1073 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8112817405951)) ec70722_1790_1_1064

@[reducible] noncomputable def ec70722_1790_1_1074 :
    Nat :=
  Nat.add ec70722_1790_1_750 ec70722_1790_1_809

@[reducible] noncomputable def ec70722_1790_1_1075 :
    Nat :=
  ec70722_1790_1_8 ec70722_1790_1_1072

@[reducible] noncomputable def ec70722_1790_1_1076 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1071

@[reducible] noncomputable def ec70722_1790_1_1077 :
    Nat :=
  Nat.add ec70722_1790_1_854 ec70722_1790_1_694

@[reducible] noncomputable def ec70722_1790_1_1078 :
    Nat :=
  Nat.add ec70722_1790_1_801 ec70722_1790_1_789

@[reducible] noncomputable def ec70722_1790_1_1079 :
    Nat :=
  Nat.add ec70722_1790_1_787 ec70722_1790_1_799

@[reducible] noncomputable def ec70722_1790_1_1080 :
    Nat :=
  Nat.add ec70722_1790_1_793 ec70722_1790_1_802

@[reducible] noncomputable def ec70722_1790_1_1083 :
    Nat :=
  Nat.add ec70722_1790_1_816 ec70722_1790_1_791

@[reducible] noncomputable def ec70722_1790_1_1085 :
    Nat :=
  ec70722_1790_1_35 ec70722_1790_1_1083

@[reducible] noncomputable def ec70722_1790_1_1086 :
    Nat :=
  Nat.add ec70722_1790_1_874 ec70722_1790_1_726

@[reducible] noncomputable def ec70722_1790_1_1087 :
    Nat :=
  Nat.add ec70722_1790_1_812 ec70722_1790_1_822

@[reducible] noncomputable def ec70722_1790_1_1088 :
    Nat :=
  Nat.add ec70722_1790_1_883 ec70722_1790_1_728

@[reducible] noncomputable def ec70722_1790_1_1089 :
    Nat :=
  Nat.add ec70722_1790_1_815 ec70722_1790_1_819

@[reducible] noncomputable def ec70722_1790_1_1090 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1086

@[reducible] noncomputable def ec70722_1790_1_1092 :
    Nat :=
  ec70722_1790_1_8 ec70722_1790_1_1088

@[reducible] noncomputable def ec70722_1790_1_1093 :
    Nat :=
  Nat.add ec70722_1790_1_908 ec70722_1790_1_710

@[reducible] noncomputable def ec70722_1790_1_1094 :
    Nat :=
  Nat.add ec70722_1790_1_818 ec70722_1790_1_847

@[reducible] noncomputable def ec70722_1790_1_1096 :
    Nat :=
  Nat.add ec70722_1790_1_827 ec70722_1790_1_838

@[reducible] noncomputable def ec70722_1790_1_1097 :
    Nat :=
  Nat.add ec70722_1790_1_828 ec70722_1790_1_855

@[reducible] noncomputable def ec70722_1790_1_1099 :
    Nat :=
  Nat.add ec70722_1790_1_910 ec70722_1790_1_755

@[reducible] noncomputable def ec70722_1790_1_1100 :
    Nat :=
  Nat.add ec70722_1790_1_797 ec70722_1790_1_890

@[reducible] noncomputable def ec70722_1790_1_1101 :
    Nat :=
  Nat.add ec70722_1790_1_834 ec70722_1790_1_863

@[reducible] noncomputable def ec70722_1790_1_1102 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1097

@[reducible] noncomputable def ec70722_1790_1_1103 :
    Nat :=
  Nat.add ec70722_1790_1_798 ec70722_1790_1_895

@[reducible] noncomputable def ec70722_1790_1_1104 :
    Nat :=
  Nat.add ec70722_1790_1_699 ec70722_1790_1_960

@[reducible] noncomputable def ec70722_1790_1_1105 :
    Nat :=
  Nat.add ec70722_1790_1_711 ec70722_1790_1_955

@[reducible] noncomputable def ec70722_1790_1_1106 :
    Nat :=
  Nat.add ec70722_1790_1_715 ec70722_1790_1_950

@[reducible] noncomputable def ec70722_1790_1_1107 :
    Nat :=
  Nat.add ec70722_1790_1_698 ec70722_1790_1_959

@[reducible] noncomputable def ec70722_1790_1_1108 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1100

@[reducible] noncomputable def ec70722_1790_1_1109 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1101

@[reducible] noncomputable def ec70722_1790_1_1110 :
    Nat :=
  Nat.add ec70722_1790_1_857 ec70722_1790_1_864

@[reducible] noncomputable def ec70722_1790_1_1111 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1103

@[reducible] noncomputable def ec70722_1790_1_1112 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 483891839999)) ec70722_1790_1_1107

@[reducible] noncomputable def ec70722_1790_1_1113 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3564799)) ec70722_1790_1_1104

@[reducible] noncomputable def ec70722_1790_1_1114 :
    Nat :=
  ec70722_1790_1_14 ec70722_1790_1_1106

@[reducible] noncomputable def ec70722_1790_1_1115 :
    Nat :=
  ec70722_1790_1_23 ec70722_1790_1_1105

@[reducible] noncomputable def ec70722_1790_1_1116 :
    Nat :=
  Nat.add ec70722_1790_1_820 ec70722_1790_1_892

@[reducible] noncomputable def ec70722_1790_1_1117 :
    Nat :=
  Nat.add ec70722_1790_1_825 ec70722_1790_1_898

@[reducible] noncomputable def ec70722_1790_1_1118 :
    Nat :=
  Nat.add ec70722_1790_1_982 ec70722_1790_1_714

@[reducible] noncomputable def ec70722_1790_1_1119 :
    Nat :=
  Nat.add ec70722_1790_1_861 ec70722_1790_1_866

@[reducible] noncomputable def ec70722_1790_1_1120 :
    Nat :=
  Nat.add ec70722_1790_1_981 ec70722_1790_1_712

@[reducible] noncomputable def ec70722_1790_1_1121 :
    Nat :=
  ec70722_1790_1_985 ec70722_1790_1_717

@[reducible] noncomputable def ec70722_1790_1_1122 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1116

@[reducible] noncomputable def ec70722_1790_1_1123 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1117

@[reducible] noncomputable def ec70722_1790_1_1124 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276849)) ec70722_1790_1_1120

@[reducible] noncomputable def ec70722_1790_1_1125 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec70722_1790_1_1118

@[reducible] noncomputable def ec70722_1790_1_1126 :
    Nat :=
  Nat.add ec70722_1790_1_870 ec70722_1790_1_875

@[reducible] noncomputable def ec70722_1790_1_1127 :
    Nat :=
  Nat.add ec70722_1790_1_965 ec70722_1790_1_764

@[reducible] noncomputable def ec70722_1790_1_1128 :
    Nat :=
  Nat.add ec70722_1790_1_973 ec70722_1790_1_763

@[reducible] noncomputable def ec70722_1790_1_1129 :
    Nat :=
  Nat.add ec70722_1790_1_831 ec70722_1790_1_900

@[reducible] noncomputable def ec70722_1790_1_1130 :
    Nat :=
  Nat.add ec70722_1790_1_939 ec70722_1790_1_807

@[reducible] noncomputable def ec70722_1790_1_1131 :
    Nat :=
  Nat.add ec70722_1790_1_720 ec70722_1790_1_1005

@[reducible] noncomputable def ec70722_1790_1_1132 :
    Nat :=
  Nat.add ec70722_1790_1_719 ec70722_1790_1_1007

@[reducible] noncomputable def ec70722_1790_1_1133 :
    Nat :=
  Nat.add ec70722_1790_1_942 ec70722_1790_1_806

@[reducible] noncomputable def ec70722_1790_1_1134 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638404)) ec70722_1790_1_1129

@[reducible] noncomputable def ec70722_1790_1_1135 :
    Nat :=
  Nat.add ec70722_1790_1_876 ec70722_1790_1_878

@[reducible] noncomputable def ec70722_1790_1_1136 :
    Nat :=
  Nat.add ec70722_1790_1_880 ec70722_1790_1_872

@[reducible] noncomputable def ec70722_1790_1_1137 :
    Nat :=
  Nat.add ec70722_1790_1_978 ec70722_1790_1_779

@[reducible] noncomputable def ec70722_1790_1_1138 :
    Nat :=
  Nat.add ec70722_1790_1_988 ec70722_1790_1_755

@[reducible] noncomputable def ec70722_1790_1_1139 :
    Nat :=
  Nat.add ec70722_1790_1_983 ec70722_1790_1_772

@[reducible] noncomputable def ec70722_1790_1_1140 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13974)) ec70722_1790_1_1131

@[reducible] noncomputable def ec70722_1790_1_1141 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1130

@[reducible] noncomputable def ec70722_1790_1_1142 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1133

@[reducible] noncomputable def ec70722_1790_1_1143 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1896756199)) ec70722_1790_1_1132

@[reducible] noncomputable def ec70722_1790_1_1144 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1137

@[reducible] noncomputable def ec70722_1790_1_1145 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1136

@[reducible] noncomputable def ec70722_1790_1_1146 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1139

@[reducible] noncomputable def ec70722_1790_1_1147 :
    Nat :=
  Nat.add ec70722_1790_1_928 ec70722_1790_1_842

@[reducible] noncomputable def ec70722_1790_1_1148 :
    Nat :=
  Nat.add ec70722_1790_1_1008 ec70722_1790_1_761

@[reducible] noncomputable def ec70722_1790_1_1149 :
    Nat :=
  Nat.add ec70722_1790_1_888 ec70722_1790_1_882

@[reducible] noncomputable def ec70722_1790_1_1150 :
    Nat :=
  Nat.add ec70722_1790_1_930 ec70722_1790_1_837

@[reducible] noncomputable def ec70722_1790_1_1151 :
    Nat :=
  Nat.add ec70722_1790_1_1004 ec70722_1790_1_758

@[reducible] noncomputable def ec70722_1790_1_1153 :
    Nat :=
  Nat.add ec70722_1790_1_885 ec70722_1790_1_894

@[reducible] noncomputable def ec70722_1790_1_1154 :
    Nat :=
  ec70722_1790_1_1011 ec70722_1790_1_755

@[reducible] noncomputable def ec70722_1790_1_1155 :
    Nat :=
  ec70722_1790_1_23 ec70722_1790_1_1151

@[reducible] noncomputable def ec70722_1790_1_1156 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1150

@[reducible] noncomputable def ec70722_1790_1_1157 :
    Nat :=
  ec70722_1790_1_14 ec70722_1790_1_1148

@[reducible] noncomputable def ec70722_1790_1_1158 :
    Nat :=
  ec70722_1790_1_8 ec70722_1790_1_1149

@[reducible] noncomputable def ec70722_1790_1_1159 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1147

@[reducible] noncomputable def ec70722_1790_1_1162 :
    Nat :=
  Nat.add ec70722_1790_1_987 ec70722_1790_1_811

@[reducible] noncomputable def ec70722_1790_1_1163 :
    Nat :=
  Nat.add ec70722_1790_1_897 ec70722_1790_1_906

@[reducible] noncomputable def ec70722_1790_1_1164 :
    Nat :=
  Nat.add ec70722_1790_1_860 ec70722_1790_1_952

@[reducible] noncomputable def ec70722_1790_1_1165 :
    Nat :=
  Nat.add ec70722_1790_1_784 ec70722_1790_1_1013

@[reducible] noncomputable def ec70722_1790_1_1166 :
    Nat :=
  Nat.add ec70722_1790_1_774 ec70722_1790_1_1015

@[reducible] noncomputable def ec70722_1790_1_1167 :
    Nat :=
  ec70722_1790_1_26 ec70722_1790_1_1162

@[reducible] noncomputable def ec70722_1790_1_1168 :
    Nat :=
  Nat.add ec70722_1790_1_887 ec70722_1790_1_919

@[reducible] noncomputable def ec70722_1790_1_1169 :
    Nat :=
  Nat.add ec70722_1790_1_884 ec70722_1790_1_936

@[reducible] noncomputable def ec70722_1790_1_1171 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1164

@[reducible] noncomputable def ec70722_1790_1_1173 :
    Nat :=
  ec70722_1790_1_35 ec70722_1790_1_1165

@[reducible] noncomputable def ec70722_1790_1_1175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 244319214632959)) ec70722_1790_1_1166

@[reducible] noncomputable def ec70722_1790_1_1178 :
    Nat :=
  Nat.add ec70722_1790_1_891 ec70722_1790_1_932

@[reducible] noncomputable def ec70722_1790_1_1179 :
    Nat :=
  Nat.add ec70722_1790_1_904 ec70722_1790_1_914

@[reducible] noncomputable def ec70722_1790_1_1180 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1168

@[reducible] noncomputable def ec70722_1790_1_1181 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1169

@[reducible] noncomputable def ec70722_1790_1_1182 :
    Nat :=
  ec70722_1790_1_1011 ec70722_1790_1_823

@[reducible] noncomputable def ec70722_1790_1_1183 :
    Nat :=
  Nat.add ec70722_1790_1_881 ec70722_1790_1_954

@[reducible] noncomputable def ec70722_1790_1_1184 :
    Nat :=
  Nat.add ec70722_1790_1_1027 ec70722_1790_1_785

@[reducible] noncomputable def ec70722_1790_1_1185 :
    Nat :=
  ec70722_1790_1_8 ec70722_1790_1_1178

@[reducible] noncomputable def ec70722_1790_1_1186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 83886079)) ec70722_1790_1_1184

@[reducible] noncomputable def ec70722_1790_1_1187 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1183

@[reducible] noncomputable def ec70722_1790_1_1189 :
    Nat :=
  Nat.add ec70722_1790_1_913 ec70722_1790_1_929

@[reducible] noncomputable def ec70722_1790_1_1190 :
    Nat :=
  Nat.add ec70722_1790_1_899 ec70722_1790_1_958

@[reducible] noncomputable def ec70722_1790_1_1191 :
    Nat :=
  Nat.add ec70722_1790_1_790 ec70722_1790_1_1039

@[reducible] noncomputable def ec70722_1790_1_1195 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1189

@[reducible] noncomputable def ec70722_1790_1_1200 :
    Nat :=
  Nat.add ec70722_1790_1_1019 ec70722_1790_1_830

@[reducible] noncomputable def ec70722_1790_1_1203 :
    Nat :=
  Nat.add ec70722_1790_1_1006 ec70722_1790_1_869

@[reducible] noncomputable def ec70722_1790_1_1206 :
    Nat :=
  Nat.add ec70722_1790_1_902 ec70722_1790_1_962

@[reducible] noncomputable def ec70722_1790_1_1207 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 954539704319)) ec70722_1790_1_1191

@[reducible] noncomputable def ec70722_1790_1_1208 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1190

@[reducible] noncomputable def ec70722_1790_1_1209 :
    Nat :=
  Nat.add ec70722_1790_1_933 ec70722_1790_1_940

@[reducible] noncomputable def ec70722_1790_1_1210 :
    Nat :=
  Nat.add ec70722_1790_1_951 ec70722_1790_1_918

@[reducible] noncomputable def ec70722_1790_1_1211 :
    Nat :=
  Nat.add ec70722_1790_1_927 ec70722_1790_1_945

@[reducible] noncomputable def ec70722_1790_1_1212 :
    Nat :=
  Nat.add ec70722_1790_1_934 ec70722_1790_1_944

@[reducible] noncomputable def ec70722_1790_1_1213 :
    Nat :=
  Nat.add ec70722_1790_1_953 ec70722_1790_1_920

@[reducible] noncomputable def ec70722_1790_1_1214 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1203

@[reducible] noncomputable def ec70722_1790_1_1215 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1206

@[reducible] noncomputable def ec70722_1790_1_1217 :
    Nat :=
  Nat.add ec70722_1790_1_992 ec70722_1790_1_896

@[reducible] noncomputable def ec70722_1790_1_1218 :
    Nat :=
  Nat.add ec70722_1790_1_1026 ec70722_1790_1_841

@[reducible] noncomputable def ec70722_1790_1_1219 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 371199)) ec70722_1790_1_1210

@[reducible] noncomputable def ec70722_1790_1_1221 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 50318591999)) ec70722_1790_1_1213

@[reducible] noncomputable def ec70722_1790_1_1222 :
    Nat :=
  Nat.add ec70722_1790_1_1075 ec70722_1790_1_723

@[reducible] noncomputable def ec70722_1790_1_1223 :
    Nat :=
  Nat.add ec70722_1790_1_1076 ec70722_1790_1_722

@[reducible] noncomputable def ec70722_1790_1_1224 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1218

@[reducible] noncomputable def ec70722_1790_1_1225 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1217

@[reducible] noncomputable def ec70722_1790_1_1226 :
    Nat :=
  Nat.add ec70722_1790_1_1038 ec70722_1790_1_829

@[reducible] noncomputable def ec70722_1790_1_1227 :
    Nat :=
  ec70722_1790_1_35 ec70722_1790_1_1226

@[reducible] noncomputable def ec70722_1790_1_1228 :
    Nat :=
  Nat.add ec70722_1790_1_773 ec70722_1790_1_1080

@[reducible] noncomputable def ec70722_1790_1_1229 :
    Nat :=
  Nat.add ec70722_1790_1_961 ec70722_1790_1_975

@[reducible] noncomputable def ec70722_1790_1_1230 :
    Nat :=
  Nat.add ec70722_1790_1_769 ec70722_1790_1_1079

@[reducible] noncomputable def ec70722_1790_1_1231 :
    Nat :=
  Nat.add ec70722_1790_1_970 ec70722_1790_1_971

@[reducible] noncomputable def ec70722_1790_1_1232 :
    Nat :=
  Nat.add ec70722_1790_1_974 ec70722_1790_1_969

@[reducible] noncomputable def ec70722_1790_1_1233 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1228

@[reducible] noncomputable def ec70722_1790_1_1234 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1230

@[reducible] noncomputable def ec70722_1790_1_1238 :
    Nat :=
  Nat.add ec70722_1790_1_976 ec70722_1790_1_998

@[reducible] noncomputable def ec70722_1790_1_1240 :
    Nat :=
  Nat.add ec70722_1790_1_968 ec70722_1790_1_999

@[reducible] noncomputable def ec70722_1790_1_1241 :
    Nat :=
  ec70722_1790_1_985 ec70722_1790_1_986

@[reducible] noncomputable def ec70722_1790_1_1243 :
    Nat :=
  Nat.add ec70722_1790_1_977 ec70722_1790_1_990

@[reducible] noncomputable def ec70722_1790_1_1245 :
    Nat :=
  Nat.add ec70722_1790_1_957 ec70722_1790_1_1016

@[reducible] noncomputable def ec70722_1790_1_1246 :
    Nat :=
  Nat.add ec70722_1790_1_1012 ec70722_1790_1_979

@[reducible] noncomputable def ec70722_1790_1_1247 :
    Nat :=
  Nat.add ec70722_1790_1_997 ec70722_1790_1_1002

@[reducible] noncomputable def ec70722_1790_1_1248 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1245

@[reducible] noncomputable def ec70722_1790_1_1249 :
    Nat :=
  Nat.add ec70722_1790_1_808 ec70722_1790_1_1089

@[reducible] noncomputable def ec70722_1790_1_1250 :
    Nat :=
  Nat.add ec70722_1790_1_810 ec70722_1790_1_1087

@[reducible] noncomputable def ec70722_1790_1_1251 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24481313587199)) ec70722_1790_1_1246

@[reducible] noncomputable def ec70722_1790_1_1253 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1250

@[reducible] noncomputable def ec70722_1790_1_1254 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1249

@[reducible] noncomputable def ec70722_1790_1_1255 :
    Nat :=
  Nat.add ec70722_1790_1_879 ec70722_1790_1_1077

@[reducible] noncomputable def ec70722_1790_1_1256 :
    Nat :=
  ec70722_1790_1_25 ec70722_1790_1_1255

@[reducible] noncomputable def ec70722_1790_1_1257 :
    Nat :=
  Nat.add ec70722_1790_1_1094 ec70722_1790_1_835

@[reducible] noncomputable def ec70722_1790_1_1258 :
    Nat :=
  Nat.add ec70722_1790_1_1096 ec70722_1790_1_833

@[reducible] noncomputable def ec70722_1790_1_1259 :
    Nat :=
  Nat.add ec70722_1790_1_1128 ec70722_1790_1_745

@[reducible] noncomputable def ec70722_1790_1_1260 :
    Nat :=
  Nat.add ec70722_1790_1_909 ec70722_1790_1_1078

@[reducible] noncomputable def ec70722_1790_1_1261 :
    Nat :=
  Nat.add ec70722_1790_1_1127 ec70722_1790_1_740

@[reducible] noncomputable def ec70722_1790_1_1262 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1258

@[reducible] noncomputable def ec70722_1790_1_1263 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1257

@[reducible] noncomputable def ec70722_1790_1_1264 :
    Nat :=
  Nat.add ec70722_1790_1_1018 ec70722_1790_1_1020

@[reducible] noncomputable def ec70722_1790_1_1265 :
    Nat :=
  ec70722_1790_1_20 ec70722_1790_1_1260

@[reducible] noncomputable def ec70722_1790_1_1266 :
    Nat :=
  ec70722_1790_1_23 ec70722_1790_1_1259

@[reducible] noncomputable def ec70722_1790_1_1267 :
    Nat :=
  ec70722_1790_1_14 ec70722_1790_1_1261

@[reducible] noncomputable def ec70722_1790_1_1268 :
    Nat :=
  Nat.add ec70722_1790_1_871 ec70722_1790_1_1093

@[reducible] noncomputable def ec70722_1790_1_1269 :
    Nat :=
  Nat.add ec70722_1790_1_1021 ec70722_1790_1_1036

@[reducible] noncomputable def ec70722_1790_1_1270 :
    Nat :=
  Nat.add ec70722_1790_1_1028 ec70722_1790_1_1032

@[reducible] noncomputable def ec70722_1790_1_1271 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1268

@[reducible] noncomputable def ec70722_1790_1_1272 :
    Nat :=
  Nat.add ec70722_1790_1_844 ec70722_1790_1_1110

@[reducible] noncomputable def ec70722_1790_1_1273 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1272

@[reducible] noncomputable def ec70722_1790_1_1274 :
    Nat :=
  Nat.add ec70722_1790_1_858 ec70722_1790_1_1121

@[reducible] noncomputable def ec70722_1790_1_1275 :
    Nat :=
  Nat.add ec70722_1790_1_856 ec70722_1790_1_1119

@[reducible] noncomputable def ec70722_1790_1_1276 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1275

@[reducible] noncomputable def ec70722_1790_1_1277 :
    Nat :=
  ec70722_1790_1_25 ec70722_1790_1_1274

@[reducible] noncomputable def ec70722_1790_1_1278 :
    Nat :=
  Nat.add ec70722_1790_1_804 ec70722_1790_1_1154

@[reducible] noncomputable def ec70722_1790_1_1279 :
    Nat :=
  Nat.add ec70722_1790_1_1010 ec70722_1790_1_1074

@[reducible] noncomputable def ec70722_1790_1_1280 :
    Nat :=
  Nat.add ec70722_1790_1_786 ec70722_1790_1_1163

@[reducible] noncomputable def ec70722_1790_1_1281 :
    Nat :=
  Nat.add ec70722_1790_1_865 ec70722_1790_1_1126

@[reducible] noncomputable def ec70722_1790_1_1282 :
    Nat :=
  ec70722_1790_1_9 ec70722_1790_1_1278

@[reducible] noncomputable def ec70722_1790_1_1283 :
    Nat :=
  ec70722_1790_1_15 ec70722_1790_1_1279

@[reducible] noncomputable def ec70722_1790_1_1284 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1280

@[reducible] noncomputable def ec70722_1790_1_1285 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1281

@[reducible] noncomputable def ec70722_1790_1_1286 :
    Nat :=
  Nat.add ec70722_1790_1_788 ec70722_1790_1_1179

@[reducible] noncomputable def ec70722_1790_1_1287 :
    Nat :=
  Nat.add ec70722_1790_1_868 ec70722_1790_1_1135

@[reducible] noncomputable def ec70722_1790_1_1288 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1286

@[reducible] noncomputable def ec70722_1790_1_1289 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1287

@[reducible] noncomputable def ec70722_1790_1_1291 :
    Nat :=
  Nat.add ec70722_1790_1_949 ec70722_1790_1_1099

@[reducible] noncomputable def ec70722_1790_1_1292 :
    Nat :=
  ec70722_1790_1_20 ec70722_1790_1_1291

@[reducible] noncomputable def ec70722_1790_1_1293 :
    Nat :=
  Nat.add ec70722_1790_1_1153 ec70722_1790_1_893

@[reducible] noncomputable def ec70722_1790_1_1294 :
    Nat :=
  Nat.add ec70722_1790_1_1200 ec70722_1790_1_813

@[reducible] noncomputable def ec70722_1790_1_1295 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1293

@[reducible] noncomputable def ec70722_1790_1_1298 :
    Nat :=
  Nat.add ec70722_1790_1_1073 ec70722_1790_1_1063

@[reducible] noncomputable def ec70722_1790_1_1299 :
    Nat :=
  ec70722_1790_1_35 ec70722_1790_1_1294

@[reducible] noncomputable def ec70722_1790_1_1300 :
    Nat :=
  Nat.add ec70722_1790_1_1035 ec70722_1790_1_1090

@[reducible] noncomputable def ec70722_1790_1_1301 :
    Nat :=
  Nat.add ec70722_1790_1_1034 ec70722_1790_1_1092

@[reducible] noncomputable def ec70722_1790_1_1302 :
    Nat :=
  Nat.add ec70722_1790_1_862 ec70722_1790_1_1212

@[reducible] noncomputable def ec70722_1790_1_1303 :
    Nat :=
  Nat.add ec70722_1790_1_867 ec70722_1790_1_1211

@[reducible] noncomputable def ec70722_1790_1_1304 :
    Nat :=
  Nat.add ec70722_1790_1_905 ec70722_1790_1_1182

@[reducible] noncomputable def ec70722_1790_1_1305 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1302

@[reducible] noncomputable def ec70722_1790_1_1306 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276809)) ec70722_1790_1_1304

@[reducible] noncomputable def ec70722_1790_1_1307 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1303

@[reducible] noncomputable def ec70722_1790_1_1308 :
    Nat :=
  Nat.add ec70722_1790_1_1003 ec70722_1790_1_1138

@[reducible] noncomputable def ec70722_1790_1_1310 :
    Nat :=
  ec70722_1790_1_26 ec70722_1790_1_1308

@[reducible] noncomputable def ec70722_1790_1_1311 :
    Nat :=
  Nat.add ec70722_1790_1_859 ec70722_1790_1_1229

@[reducible] noncomputable def ec70722_1790_1_1312 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1311

@[reducible] noncomputable def ec70722_1790_1_1313 :
    Nat :=
  Nat.add ec70722_1790_1_925 ec70722_1790_1_1209

@[reducible] noncomputable def ec70722_1790_1_1315 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1313

@[reducible] noncomputable def ec70722_1790_1_1317 :
    Nat :=
  Nat.add ec70722_1790_1_901 ec70722_1790_1_1231

@[reducible] noncomputable def ec70722_1790_1_1318 :
    Nat :=
  Nat.add ec70722_1790_1_1143 ec70722_1790_1_1056

@[reducible] noncomputable def ec70722_1790_1_1319 :
    Nat :=
  Nat.add ec70722_1790_1_915 ec70722_1790_1_1232

@[reducible] noncomputable def ec70722_1790_1_1320 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1317

@[reducible] noncomputable def ec70722_1790_1_1324 :
    Nat :=
  ec70722_1790_1_11 ec70722_1790_1_1319

@[reducible] noncomputable def ec70722_1790_1_1325 :
    Nat :=
  Nat.add ec70722_1790_1_937 ec70722_1790_1_1241

@[reducible] noncomputable def ec70722_1790_1_1326 :
    Nat :=
  Nat.add ec70722_1790_1_931 ec70722_1790_1_1243

@[reducible] noncomputable def ec70722_1790_1_1327 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1326

@[reducible] noncomputable def ec70722_1790_1_1328 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1325

@[reducible] noncomputable def ec70722_1790_1_1330 :
    Nat :=
  Nat.add ec70722_1790_1_935 ec70722_1790_1_1247

@[reducible] noncomputable def ec70722_1790_1_1331 :
    Nat :=
  ec70722_1790_1_21 ec70722_1790_1_1330

@[reducible] noncomputable def ec70722_1790_1_1332 :
    Nat :=
  Nat.add ec70722_1790_1_989 ec70722_1790_1_1240

@[reducible] noncomputable def ec70722_1790_1_1333 :
    Nat :=
  Nat.add ec70722_1790_1_991 ec70722_1790_1_1238

@[reducible] noncomputable def ec70722_1790_1_1334 :
    Nat :=
  ec70722_1790_1_6 ec70722_1790_1_1333

@[reducible] noncomputable def ec70722_1790_1_1335 :
    Nat :=
  ec70722_1790_1_38 ec70722_1790_1_1332

@[reducible] noncomputable def ec70722_1790_1_1336 :
    Nat :=
  Nat.add ec70722_1790_1_1113 ec70722_1790_1_1125

@[reducible] noncomputable def ec70722_1790_1_1339 :
    Nat :=
  Nat.add ec70722_1790_1_1145 ec70722_1790_1_1108

@[reducible] noncomputable def ec70722_1790_1_1340 :
    Nat :=
  Nat.add ec70722_1790_1_972 ec70722_1790_1_1264

@[reducible] noncomputable def ec70722_1790_1_1341 :
    Nat :=
  Nat.add ec70722_1790_1_1207 ec70722_1790_1_1085

@[reducible] noncomputable def ec70722_1790_1_1342 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1340

@[reducible] noncomputable def ec70722_1790_1_1343 :
    Nat :=
  Nat.add ec70722_1790_1_1158 ec70722_1790_1_1111

@[reducible] noncomputable def ec70722_1790_1_1344 :
    Nat :=
  Nat.add ec70722_1790_1_1157 ec70722_1790_1_1114

@[reducible] noncomputable def ec70722_1790_1_1346 :
    Nat :=
  Nat.add ec70722_1790_1_1144 ec70722_1790_1_1142

@[reducible] noncomputable def ec70722_1790_1_1347 :
    Nat :=
  Nat.add ec70722_1790_1_1146 ec70722_1790_1_1141

@[reducible] noncomputable def ec70722_1790_1_1348 :
    Nat :=
  Nat.add ec70722_1790_1_1001 ec70722_1790_1_1270

@[reducible] noncomputable def ec70722_1790_1_1349 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1348

@[reducible] noncomputable def ec70722_1790_1_1350 :
    Nat :=
  Nat.add ec70722_1790_1_1310 ec70722_1790_1_780

@[reducible] noncomputable def ec70722_1790_1_1354 :
    Nat :=
  Nat.add ec70722_1790_1_1030 ec70722_1790_1_1269

@[reducible] noncomputable def ec70722_1790_1_1355 :
    Nat :=
  Nat.add ec70722_1790_1_1054 ec70722_1790_1_1267

@[reducible] noncomputable def ec70722_1790_1_1356 :
    Nat :=
  Nat.add ec70722_1790_1_1115 ec70722_1790_1_1221

@[reducible] noncomputable def ec70722_1790_1_1357 :
    Nat :=
  ec70722_1790_1_0 ec70722_1790_1_1354

@[reducible] noncomputable def ec70722_1790_1_1358 :
    Nat :=
  Nat.add ec70722_1790_1_1215 ec70722_1790_1_1123

@[reducible] noncomputable def ec70722_1790_1_1361 :
    Nat :=
  Nat.add ec70722_1790_1_1159 ec70722_1790_1_1185

@[reducible] noncomputable def ec70722_1790_1_1362 :
    Nat :=
  Nat.add ec70722_1790_1_1195 ec70722_1790_1_1156

@[reducible] noncomputable def ec70722_1790_1_1363 :
    Nat :=
  Nat.add ec70722_1790_1_1175 ec70722_1790_1_1186

@[reducible] noncomputable def ec70722_1790_1_1364 :
    Nat :=
  Nat.add ec70722_1790_1_1181 ec70722_1790_1_1208

@[reducible] noncomputable def ec70722_1790_1_1367 :
    Nat :=
  Nat.add ec70722_1790_1_1253 ec70722_1790_1_1102

@[reducible] noncomputable def ec70722_1790_1_1368 :
    Nat :=
  Nat.add ec70722_1790_1_1254 ec70722_1790_1_1109

@[reducible] noncomputable def ec70722_1790_1_1369 :
    Nat :=
  Nat.add ec70722_1790_1_1171 ec70722_1790_1_1225

@[reducible] noncomputable def ec70722_1790_1_1370 :
    Nat :=
  Nat.add ec70722_1790_1_1224 ec70722_1790_1_1214

@[reducible] noncomputable def ec70722_1790_1_1372 :
    Nat :=
  Nat.add ec70722_1790_1_1134 ec70722_1790_1_1265

@[reducible] noncomputable def ec70722_1790_1_1373 :
    Nat :=
  Nat.add ec70722_1790_1_1266 ec70722_1790_1_1155

@[reducible] noncomputable def ec70722_1790_1_1377 :
    Nat :=
  Nat.add ec70722_1790_1_1167 ec70722_1790_1_1283

@[reducible] noncomputable def ec70722_1790_1_1378 :
    Nat :=
  Nat.add ec70722_1790_1_1173 ec70722_1790_1_1282

@[reducible] noncomputable def ec70722_1790_1_1379 :
    Nat :=
  Nat.add ec70722_1790_1_1289 ec70722_1790_1_1180

@[reducible] noncomputable def ec70722_1790_1_1380 :
    Nat :=
  Nat.add ec70722_1790_1_1219 ec70722_1790_1_1276

@[reducible] noncomputable def ec70722_1790_1_1383 :
    Nat :=
  Nat.add ec70722_1790_1_1324 ec70722_1790_1_1112

@[reducible] noncomputable def ec70722_1790_1_1384 :
    Nat :=
  Nat.add ec70722_1790_1_1122 ec70722_1790_1_1320

@[reducible] noncomputable def ec70722_1790_1_1385 :
    Nat :=
  Nat.add ec70722_1790_1_1223 ec70722_1790_1_1300

@[reducible] noncomputable def ec70722_1790_1_1386 :
    Nat :=
  Nat.add ec70722_1790_1_1222 ec70722_1790_1_1301

@[reducible] noncomputable def ec70722_1790_1_1387 :
    Nat :=
  Nat.add ec70722_1790_1_1299 ec70722_1790_1_1227

@[reducible] noncomputable def ec70722_1790_1_1388 :
    Nat :=
  Nat.add ec70722_1790_1_1263 ec70722_1790_1_1271

@[reducible] noncomputable def ec70722_1790_1_1391 :
    Nat :=
  Nat.add ec70722_1790_1_1262 ec70722_1790_1_1277

@[reducible] noncomputable def ec70722_1790_1_1392 :
    Nat :=
  Nat.add ec70722_1790_1_1124 ec70722_1790_1_1334

@[reducible] noncomputable def ec70722_1790_1_1394 :
    Nat :=
  Nat.add ec70722_1790_1_1335 ec70722_1790_1_1140

@[reducible] noncomputable def ec70722_1790_1_1395 :
    Nat :=
  Nat.add ec70722_1790_1_1306 ec70722_1790_1_1248

@[reducible] noncomputable def ec70722_1790_1_1396 :
    Nat :=
  Nat.add ec70722_1790_1_1285 ec70722_1790_1_1288

@[reducible] noncomputable def ec70722_1790_1_1397 :
    Nat :=
  Nat.add ec70722_1790_1_1307 ec70722_1790_1_1256

@[reducible] noncomputable def ec70722_1790_1_1398 :
    Nat :=
  Nat.add ec70722_1790_1_1251 ec70722_1790_1_1315

@[reducible] noncomputable def ec70722_1790_1_1399 :
    Nat :=
  Nat.add ec70722_1790_1_1328 ec70722_1790_1_1234

@[reducible] noncomputable def ec70722_1790_1_1400 :
    Nat :=
  Nat.add ec70722_1790_1_1327 ec70722_1790_1_1233

@[reducible] noncomputable def ec70722_1790_1_1401 :
    Nat :=
  Nat.add ec70722_1790_1_1187 ec70722_1790_1_1342

@[reducible] noncomputable def ec70722_1790_1_1402 :
    Nat :=
  Nat.add ec70722_1790_1_1284 ec70722_1790_1_1305

@[reducible] noncomputable def ec70722_1790_1_1411 :
    Nat :=
  Nat.add ec70722_1790_1_1331 ec70722_1790_1_1292

@[reducible] noncomputable def ec70722_1790_1_1412 :
    Nat :=
  Nat.add ec70722_1790_1_1349 ec70722_1790_1_1273

@[reducible] noncomputable def ec70722_1790_1_1415 :
    Nat :=
  Nat.add ec70722_1790_1_1350 ec70722_1790_1_1298

@[reducible] noncomputable def ec70722_1790_1_1417 :
    Nat :=
  Nat.add ec70722_1790_1_1295 ec70722_1790_1_1372

@[reducible] noncomputable def ec70722_1790_1_1420 :
    Nat :=
  Nat.add ec70722_1790_1_1357 ec70722_1790_1_1341

@[reducible] noncomputable def ec70722_1790_1_1421 :
    Nat :=
  Nat.add ec70722_1790_1_1355 ec70722_1790_1_1344

@[reducible] noncomputable def ec70722_1790_1_1422 :
    Nat :=
  Nat.add ec70722_1790_1_1343 ec70722_1790_1_1361

@[reducible] noncomputable def ec70722_1790_1_1423 :
    Nat :=
  Nat.add ec70722_1790_1_1339 ec70722_1790_1_1362

@[reducible] noncomputable def ec70722_1790_1_1428 :
    Nat :=
  Nat.add ec70722_1790_1_1373 ec70722_1790_1_1356

@[reducible] noncomputable def ec70722_1790_1_1429 :
    Nat :=
  Nat.add ec70722_1790_1_1392 ec70722_1790_1_1318

@[reducible] noncomputable def ec70722_1790_1_1431 :
    Nat :=
  Nat.add ec70722_1790_1_1336 ec70722_1790_1_1394

@[reducible] noncomputable def ec70722_1790_1_1432 :
    Nat :=
  Nat.add ec70722_1790_1_1358 ec70722_1790_1_1383

@[reducible] noncomputable def ec70722_1790_1_1435 :
    Nat :=
  Nat.add ec70722_1790_1_1364 ec70722_1790_1_1384

@[reducible] noncomputable def ec70722_1790_1_1436 :
    Nat :=
  Nat.add ec70722_1790_1_1367 ec70722_1790_1_1388

@[reducible] noncomputable def ec70722_1790_1_1437 :
    Nat :=
  Nat.add ec70722_1790_1_1368 ec70722_1790_1_1391

@[reducible] noncomputable def ec70722_1790_1_1438 :
    Nat :=
  Nat.add ec70722_1790_1_1346 ec70722_1790_1_1400

@[reducible] noncomputable def ec70722_1790_1_1439 :
    Nat :=
  Nat.add ec70722_1790_1_1347 ec70722_1790_1_1399

@[reducible] noncomputable def ec70722_1790_1_1440 :
    Nat :=
  Nat.add ec70722_1790_1_1312 ec70722_1790_1_1411

@[reducible] noncomputable def ec70722_1790_1_1441 :
    Nat :=
  Nat.add ec70722_1790_1_1369 ec70722_1790_1_1395

@[reducible] noncomputable def ec70722_1790_1_1446 :
    Nat :=
  Nat.add ec70722_1790_1_1387 ec70722_1790_1_1378

@[reducible] noncomputable def ec70722_1790_1_1449 :
    Nat :=
  Nat.add ec70722_1790_1_1401 ec70722_1790_1_1377

@[reducible] noncomputable def ec70722_1790_1_1451 :
    Nat :=
  Nat.add ec70722_1790_1_1380 ec70722_1790_1_1402

@[reducible] noncomputable def ec70722_1790_1_1452 :
    Nat :=
  Nat.add ec70722_1790_1_1370 ec70722_1790_1_1412

@[reducible] noncomputable def ec70722_1790_1_1455 :
    Nat :=
  Nat.add ec70722_1790_1_1396 ec70722_1790_1_1397

@[reducible] noncomputable def ec70722_1790_1_1459 :
    Nat :=
  Nat.add ec70722_1790_1_1363 ec70722_1790_1_1420

@[reducible] noncomputable def ec70722_1790_1_1462 :
    Nat :=
  Nat.add ec70722_1790_1_1379 ec70722_1790_1_1417

@[reducible] noncomputable def ec70722_1790_1_1466 :
    Nat :=
  Nat.add ec70722_1790_1_1385 ec70722_1790_1_1423

@[reducible] noncomputable def ec70722_1790_1_1467 :
    Nat :=
  Nat.add ec70722_1790_1_1386 ec70722_1790_1_1422

@[reducible] noncomputable def ec70722_1790_1_1487 :
    Nat :=
  Nat.add ec70722_1790_1_1398 ec70722_1790_1_1440

@[reducible] noncomputable def ec70722_1790_1_1496 :
    Nat :=
  Nat.add ec70722_1790_1_1415 ec70722_1790_1_1441

@[reducible] noncomputable def ec70722_1790_1_1518 :
    Nat :=
  Nat.add ec70722_1790_1_1432 ec70722_1790_1_1429

@[reducible] noncomputable def ec70722_1790_1_1537 :
    Nat :=
  Nat.add ec70722_1790_1_1435 ec70722_1790_1_1431

@[reducible] noncomputable def ec70722_1790_1_1538 :
    Nat :=
  Nat.add ec70722_1790_1_1421 ec70722_1790_1_1451

@[reducible] noncomputable def ec70722_1790_1_1542 :
    Nat :=
  Nat.add ec70722_1790_1_1438 ec70722_1790_1_1436

@[reducible] noncomputable def ec70722_1790_1_1545 :
    Nat :=
  Nat.add ec70722_1790_1_1439 ec70722_1790_1_1437

@[reducible] noncomputable def ec70722_1790_1_1548 :
    Nat :=
  Nat.add ec70722_1790_1_1428 ec70722_1790_1_1455

@[reducible] noncomputable def ec70722_1790_1_1568 :
    Nat :=
  Nat.add ec70722_1790_1_1449 ec70722_1790_1_1459

@[reducible] noncomputable def ec70722_1790_1_1572 :
    Nat :=
  Nat.add ec70722_1790_1_1452 ec70722_1790_1_1462

@[reducible] noncomputable def ec70722_1790_1_1573 :
    Nat :=
  Nat.add ec70722_1790_1_1446 ec70722_1790_1_1487

@[reducible] noncomputable def ec70722_1790_1_1574 :
    Nat :=
  Nat.add ec70722_1790_1_1467 ec70722_1790_1_1518

@[reducible] noncomputable def ec70722_1790_1_1575 :
    Nat :=
  Nat.add ec70722_1790_1_1466 ec70722_1790_1_1537

@[reducible] noncomputable def ec70722_1790_1_1576 :
    Nat :=
  Nat.add ec70722_1790_1_1538 ec70722_1790_1_1542

@[reducible] noncomputable def ec70722_1790_1_1577 :
    Nat :=
  Nat.add ec70722_1790_1_1548 ec70722_1790_1_1545

@[reducible] noncomputable def ec70722_1790_1_1578 :
    Nat :=
  Nat.add ec70722_1790_1_1496 ec70722_1790_1_1568

@[reducible] noncomputable def ec70722_1790_1_1580 :
    Nat :=
  Nat.add ec70722_1790_1_1573 ec70722_1790_1_1572

@[reducible] noncomputable def ec70722_1790_1_2495 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec70722_1790_1_543 m ν

@[reducible] noncomputable def ec70722_1790_1_2497 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec70722_1790_1_611 m ν

@[reducible] noncomputable def ec70722_3027_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_25 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_3027_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_31 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec70722_3027_1_12

@[reducible] noncomputable def ec70722_3027_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_3027_1_15

@[reducible] noncomputable def ec70722_3027_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_0

@[reducible] noncomputable def ec70722_3027_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_13

@[reducible] noncomputable def ec70722_3027_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_12

@[reducible] noncomputable def ec70722_3027_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_3027_1_9

@[reducible] noncomputable def ec70722_3027_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_3027_1_1

@[reducible] noncomputable def ec70722_3027_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_5

@[reducible] noncomputable def ec70722_3027_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_3027_1_17

@[reducible] noncomputable def ec70722_3027_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_3027_1_18

@[reducible] noncomputable def ec70722_3027_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_3027_1_14

@[reducible] noncomputable def ec70722_3027_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_3027_1_3

@[reducible] noncomputable def ec70722_3027_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70722_3027_1_20

@[reducible] noncomputable def ec70722_3027_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_7

@[reducible] noncomputable def ec70722_3027_1_48 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_19 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec70722_3027_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_3027_1_27

@[reducible] noncomputable def ec70722_3027_1_50 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec70722_3027_1_25 p)

@[reducible] noncomputable def ec70722_3027_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_46

@[reducible] noncomputable def ec70722_3027_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_3027_1_26

@[reducible] noncomputable def ec70722_3027_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_46

@[reducible] noncomputable def ec70722_3027_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec70722_3027_1_28

@[reducible] noncomputable def ec70722_3027_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_45

@[reducible] noncomputable def ec70722_3027_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70722_3027_1_27

@[reducible] noncomputable def ec70722_3027_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_3027_1_25 p)

@[reducible] noncomputable def ec70722_3027_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_3027_1_26

@[reducible] noncomputable def ec70722_3027_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_3027_1_24

@[reducible] noncomputable def ec70722_3027_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec70722_3027_1_26

@[reducible] noncomputable def ec70722_3027_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_45

@[reducible] noncomputable def ec70722_3027_1_65 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec70722_3027_1_37

@[reducible] noncomputable def ec70722_3027_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_3027_1_43

@[reducible] noncomputable def ec70722_3027_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_40

@[reducible] noncomputable def ec70722_3027_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_47

@[reducible] noncomputable def ec70722_3027_1_69 :
    Nat :=
  ec70722_3027_1_63 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_70 :
    Nat :=
  ec70722_3027_1_51 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_71 :
    Nat :=
  ec70722_3027_1_55 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_3027_1_38

@[reducible] noncomputable def ec70722_3027_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_37

@[reducible] noncomputable def ec70722_3027_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_36

@[reducible] noncomputable def ec70722_3027_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_48 p)

@[reducible] noncomputable def ec70722_3027_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_3027_1_33

@[reducible] noncomputable def ec70722_3027_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_3027_1_39

@[reducible] noncomputable def ec70722_3027_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_3027_1_44

@[reducible] noncomputable def ec70722_3027_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_3027_1_42

@[reducible] noncomputable def ec70722_3027_1_80 :
    Nat :=
  ec70722_3027_1_53 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_35

@[reducible] noncomputable def ec70722_3027_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_73

@[reducible] noncomputable def ec70722_3027_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_66

@[reducible] noncomputable def ec70722_3027_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_66

@[reducible] noncomputable def ec70722_3027_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_88 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Nat :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @Fin.val m (@Prod.fst (Fin m) (Fin ν) j)

@[reducible] noncomputable def ec70722_3027_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_73

@[reducible] noncomputable def ec70722_3027_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_78

@[reducible] noncomputable def ec70722_3027_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_78

@[reducible] noncomputable def ec70722_3027_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_77

@[reducible] noncomputable def ec70722_3027_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_76

@[reducible] noncomputable def ec70722_3027_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_3027_1_62

@[reducible] noncomputable def ec70722_3027_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_77

@[reducible] noncomputable def ec70722_3027_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_76

@[reducible] noncomputable def ec70722_3027_1_101 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec70722_3027_1_75 p)

@[reducible] noncomputable def ec70722_3027_1_102 :
    Nat :=
  ec70722_3027_1_91 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_103 :
    Nat :=
  ec70722_3027_1_89 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_67

@[reducible] noncomputable def ec70722_3027_1_105 :
    Nat :=
  ec70722_3027_1_92 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_107 :
    Nat :=
  ec70722_3027_1_84 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_108 :
    Nat :=
  ec70722_3027_1_86 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_109 :
    Nat :=
  Nat.mul (nat_lit 70) ec70722_3027_1_70

@[reducible] noncomputable def ec70722_3027_1_110 :
    Nat :=
  ec70722_3027_1_100 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73

@[reducible] noncomputable def ec70722_3027_1_114 :
    Nat :=
  ec70722_3027_1_85 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_68

@[reducible] noncomputable def ec70722_3027_1_117 :
    Nat :=
  ec70722_3027_1_95 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_81

@[reducible] noncomputable def ec70722_3027_1_119 :
    Nat :=
  ec70722_3027_1_53 ec70722_3027_1_20

@[reducible] noncomputable def ec70722_3027_1_120 :
    Nat :=
  ec70722_3027_1_99 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_3027_1_72

@[reducible] noncomputable def ec70722_3027_1_122 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_3027_1_69

@[reducible] noncomputable def ec70722_3027_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_3027_1_79

@[reducible] noncomputable def ec70722_3027_1_124 :
    Nat :=
  ec70722_3027_1_55 ec70722_3027_1_3

@[reducible] noncomputable def ec70722_3027_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_74

@[reducible] noncomputable def ec70722_3027_1_126 :
    Nat :=
  ec70722_3027_1_51 ec70722_3027_1_20

@[reducible] noncomputable def ec70722_3027_1_127 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3027_1_71

@[reducible] noncomputable def ec70722_3027_1_128 :
    Nat :=
  ec70722_3027_1_97 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_123

@[reducible] noncomputable def ec70722_3027_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_121

@[reducible] noncomputable def ec70722_3027_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_123

@[reducible] noncomputable def ec70722_3027_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_121

@[reducible] noncomputable def ec70722_3027_1_135 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_19 (ec70722_3027_1_88 m ν j)

@[reducible] noncomputable def ec70722_3027_1_136 :
    Nat :=
  ec70722_3027_1_132 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_137 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_3027_1_103

@[reducible] noncomputable def ec70722_3027_1_138 :
    Nat :=
  ec70722_3027_1_91 ec70722_3027_1_14

@[reducible] noncomputable def ec70722_3027_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec70722_3027_1_140 :
    Nat :=
  ec70722_3027_1_92 ec70722_3027_1_14

@[reducible] noncomputable def ec70722_3027_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec70722_3027_1_142 :
    Nat :=
  ec70722_3027_1_133 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_143 :
    Nat :=
  ec70722_3027_1_97 ec70722_3027_1_15

@[reducible] noncomputable def ec70722_3027_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_118

@[reducible] noncomputable def ec70722_3027_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec70722_3027_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_104

@[reducible] noncomputable def ec70722_3027_1_147 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_3027_1_105

@[reducible] noncomputable def ec70722_3027_1_148 :
    Nat :=
  ec70722_3027_1_131 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649200))

@[reducible] noncomputable def ec70722_3027_1_150 :
    Nat :=
  ec70722_3027_1_84 ec70722_3027_1_12

@[reducible] noncomputable def ec70722_3027_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec70722_3027_1_152 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_3027_1_107

@[reducible] noncomputable def ec70722_3027_1_153 :
    Nat :=
  ec70722_3027_1_95 ec70722_3027_1_1

@[reducible] noncomputable def ec70722_3027_1_154 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_3027_1_120

@[reducible] noncomputable def ec70722_3027_1_155 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_119

@[reducible] noncomputable def ec70722_3027_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_116

@[reducible] noncomputable def ec70722_3027_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161236))

@[reducible] noncomputable def ec70722_3027_1_158 :
    Nat :=
  ec70722_3027_1_134 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_3027_1_49 ec70722_3027_1_28

@[reducible] noncomputable def ec70722_3027_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec70722_3027_1_161 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70722_3027_1_114

@[reducible] noncomputable def ec70722_3027_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520))

@[reducible] noncomputable def ec70722_3027_1_163 :
    Nat :=
  ec70722_3027_1_86 ec70722_3027_1_18

@[reducible] noncomputable def ec70722_3027_1_164 :
    Nat :=
  ec70722_3027_1_99 ec70722_3027_1_1

@[reducible] noncomputable def ec70722_3027_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_125

@[reducible] noncomputable def ec70722_3027_1_166 :
    Nat :=
  ec70722_3027_1_100 ec70722_3027_1_15

@[reducible] noncomputable def ec70722_3027_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec70722_3027_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992))

@[reducible] noncomputable def ec70722_3027_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649600))

@[reducible] noncomputable def ec70722_3027_1_170 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_3027_1_128

@[reducible] noncomputable def ec70722_3027_1_171 :
    Nat :=
  ec70722_3027_1_89 ec70722_3027_1_12

@[reducible] noncomputable def ec70722_3027_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec70722_3027_1_173 :
    Nat :=
  ec70722_3027_1_85 ec70722_3027_1_18

@[reducible] noncomputable def ec70722_3027_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144

@[reducible] noncomputable def ec70722_3027_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_144

@[reducible] noncomputable def ec70722_3027_1_178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_3027_1_127

@[reducible] noncomputable def ec70722_3027_1_182 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70722_3027_1_136

@[reducible] noncomputable def ec70722_3027_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_156

@[reducible] noncomputable def ec70722_3027_1_184 :
    Nat :=
  ec70722_3027_1_99 ec70722_3027_1_39

@[reducible] noncomputable def ec70722_3027_1_185 :
    Nat :=
  Nat.mul (nat_lit 5865) ec70722_3027_1_148

@[reducible] noncomputable def ec70722_3027_1_186 :
    Nat :=
  ec70722_3027_1_132 ec70722_3027_1_9

@[reducible] noncomputable def ec70722_3027_1_187 :
    Nat :=
  ec70722_3027_1_177 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_188 :
    Nat :=
  Nat.mul (nat_lit 7) ec70722_3027_1_142

@[reducible] noncomputable def ec70722_3027_1_189 :
    Nat :=
  ec70722_3027_1_92 ec70722_3027_1_44

@[reducible] noncomputable def ec70722_3027_1_190 :
    Nat :=
  ec70722_3027_1_134 ec70722_3027_1_9

@[reducible] noncomputable def ec70722_3027_1_191 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_166

@[reducible] noncomputable def ec70722_3027_1_192 :
    Nat :=
  ec70722_3027_1_100 ec70722_3027_1_33

@[reducible] noncomputable def ec70722_3027_1_193 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_3027_1_136

@[reducible] noncomputable def ec70722_3027_1_194 :
    Nat :=
  ec70722_3027_1_89 ec70722_3027_1_37

@[reducible] noncomputable def ec70722_3027_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_165

@[reducible] noncomputable def ec70722_3027_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_146

@[reducible] noncomputable def ec70722_3027_1_197 :
    Nat :=
  ec70722_3027_1_84 ec70722_3027_1_37

@[reducible] noncomputable def ec70722_3027_1_198 :
    Nat :=
  ec70722_3027_1_131 ec70722_3027_1_17

@[reducible] noncomputable def ec70722_3027_1_199 :
    Nat :=
  ec70722_3027_1_91 ec70722_3027_1_44

@[reducible] noncomputable def ec70722_3027_1_200 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_3027_1_143

@[reducible] noncomputable def ec70722_3027_1_201 :
    Nat :=
  ec70722_3027_1_133 ec70722_3027_1_17

@[reducible] noncomputable def ec70722_3027_1_202 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_138

@[reducible] noncomputable def ec70722_3027_1_203 :
    Nat :=
  ec70722_3027_1_85 ec70722_3027_1_43

@[reducible] noncomputable def ec70722_3027_1_204 :
    Nat :=
  ec70722_3027_1_175 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_205 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3027_1_142

@[reducible] noncomputable def ec70722_3027_1_206 :
    Nat :=
  ec70722_3027_1_97 ec70722_3027_1_33

@[reducible] noncomputable def ec70722_3027_1_207 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3027_1_171

@[reducible] noncomputable def ec70722_3027_1_208 :
    Nat :=
  ec70722_3027_1_86 ec70722_3027_1_43

@[reducible] noncomputable def ec70722_3027_1_209 :
    Nat :=
  ec70722_3027_1_95 ec70722_3027_1_39

@[reducible] noncomputable def ec70722_3027_1_210 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_135 m ν j)

@[reducible] noncomputable def ec70722_3027_1_212 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_176 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_3027_1_213 :
    Nat :=
  ec70722_3027_1_175 ec70722_3027_1_0

@[reducible] noncomputable def ec70722_3027_1_214 :
    Nat :=
  ec70722_3027_1_132 ec70722_3027_1_38

@[reducible] noncomputable def ec70722_3027_1_215 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3027_1_184

@[reducible] noncomputable def ec70722_3027_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_195

@[reducible] noncomputable def ec70722_3027_1_217 :
    Nat :=
  ec70722_3027_1_133 ec70722_3027_1_42

@[reducible] noncomputable def ec70722_3027_1_218 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3027_1_203

@[reducible] noncomputable def ec70722_3027_1_219 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3027_1_197

@[reducible] noncomputable def ec70722_3027_1_220 :
    Nat :=
  ec70722_3027_1_134 ec70722_3027_1_38

@[reducible] noncomputable def ec70722_3027_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_196

@[reducible] noncomputable def ec70722_3027_1_222 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3027_1_209

@[reducible] noncomputable def ec70722_3027_1_223 :
    Nat :=
  Nat.add ec70722_3027_1_198 (nat_lit 0)

@[reducible] noncomputable def ec70722_3027_1_224 :
    Nat :=
  ec70722_3027_1_177 ec70722_3027_1_0

@[reducible] noncomputable def ec70722_3027_1_225 :
    Nat :=
  ec70722_3027_1_131 ec70722_3027_1_42

@[reducible] noncomputable def ec70722_3027_1_226 :
    Nat :=
  Nat.mul (nat_lit 12800) ec70722_3027_1_208

@[reducible] noncomputable def ec70722_3027_1_227 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3027_1_192

@[reducible] noncomputable def ec70722_3027_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_183

@[reducible] noncomputable def ec70722_3027_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_221

@[reducible] noncomputable def ec70722_3027_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_221

@[reducible] noncomputable def ec70722_3027_1_231 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1305)) ec70722_3027_1_205

@[reducible] noncomputable def ec70722_3027_1_232 :
    Nat :=
  ec70722_3027_1_230 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_233 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_220

@[reducible] noncomputable def ec70722_3027_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_216

@[reducible] noncomputable def ec70722_3027_1_235 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3027_1_214

@[reducible] noncomputable def ec70722_3027_1_236 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3027_1_225

@[reducible] noncomputable def ec70722_3027_1_237 :
    Nat :=
  ec70722_3027_1_175 ec70722_3027_1_35

@[reducible] noncomputable def ec70722_3027_1_238 :
    Nat :=
  ec70722_3027_1_134 ec70722_3027_1_72

@[reducible] noncomputable def ec70722_3027_1_239 :
    Nat :=
  ec70722_3027_1_132 ec70722_3027_1_72

@[reducible] noncomputable def ec70722_3027_1_240 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_60 (ec70722_3027_1_135 m ν j)

@[reducible] noncomputable def ec70722_3027_1_241 :
    Nat :=
  ec70722_3027_1_177 ec70722_3027_1_35

@[reducible] noncomputable def ec70722_3027_1_242 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_3027_1_217

@[reducible] noncomputable def ec70722_3027_1_243 :
    Nat :=
  ec70722_3027_1_133 ec70722_3027_1_79

@[reducible] noncomputable def ec70722_3027_1_244 :
    Nat :=
  ec70722_3027_1_229 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_228

@[reducible] noncomputable def ec70722_3027_1_246 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec70722_3027_1_223

@[reducible] noncomputable def ec70722_3027_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_234

@[reducible] noncomputable def ec70722_3027_1_248 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_234

@[reducible] noncomputable def ec70722_3027_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_245

@[reducible] noncomputable def ec70722_3027_1_250 :
    Nat :=
  ec70722_3027_1_175 ec70722_3027_1_81

@[reducible] noncomputable def ec70722_3027_1_251 :
    Nat :=
  ec70722_3027_1_229 ec70722_3027_1_5

@[reducible] noncomputable def ec70722_3027_1_253 :
    Nat :=
  ec70722_3027_1_230 ec70722_3027_1_5

@[reducible] noncomputable def ec70722_3027_1_254 :
    Nat :=
  Nat.mul (nat_lit 1280) ec70722_3027_1_238

@[reducible] noncomputable def ec70722_3027_1_255 :
    Nat :=
  ec70722_3027_1_247 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_256 :
    Nat :=
  Nat.mul (nat_lit 70) ec70722_3027_1_244

@[reducible] noncomputable def ec70722_3027_1_257 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70722_3027_1_232

@[reducible] noncomputable def ec70722_3027_1_258 :
    Nat :=
  Nat.mul (nat_lit 128) ec70722_3027_1_243

@[reducible] noncomputable def ec70722_3027_1_259 :
    Nat :=
  ec70722_3027_1_177 ec70722_3027_1_81

@[reducible] noncomputable def ec70722_3027_1_260 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_212 p ec70722_3027_1_30

@[reducible] noncomputable def ec70722_3027_1_261 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3027_1_244

@[reducible] noncomputable def ec70722_3027_1_262 :
    Nat :=
  Nat.add ec70722_3027_1_122 ec70722_3027_1_124

@[reducible] noncomputable def ec70722_3027_1_263 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3027_1_241

@[reducible] noncomputable def ec70722_3027_1_264 :
    Nat :=
  ec70722_3027_1_248 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_265 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_212 p ec70722_3027_1_34

@[reducible] noncomputable def ec70722_3027_1_266 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_31 (ec70722_3027_1_25 p) ec70722_3027_1_151

@[reducible] noncomputable def ec70722_3027_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_3027_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec70722_3027_1_18 ec70722_3027_1_28 ec70722_3027_1_160

@[reducible] noncomputable def ec70722_3027_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_3027_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec70722_3027_1_9 ec70722_3027_1_24 ec70722_3027_1_145

@[reducible] noncomputable def ec70722_3027_1_270 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec70722_3027_1_265 p)

@[reducible] noncomputable def ec70722_3027_1_271 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec70722_3027_1_260 p)

@[reducible] noncomputable def ec70722_3027_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3027_1_255

@[reducible] noncomputable def ec70722_3027_1_276 :
    Nat :=
  ec70722_3027_1_247 ec70722_3027_1_13

@[reducible] noncomputable def ec70722_3027_1_277 :
    Nat :=
  ec70722_3027_1_177 ec70722_3027_1_118

@[reducible] noncomputable def ec70722_3027_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec70722_3027_1_279 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_13

@[reducible] noncomputable def ec70722_3027_1_280 :
    Nat :=
  ec70722_3027_1_230 ec70722_3027_1_40

@[reducible] noncomputable def ec70722_3027_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_249

@[reducible] noncomputable def ec70722_3027_1_282 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70722_3027_1_264

@[reducible] noncomputable def ec70722_3027_1_283 :
    Nat :=
  ec70722_3027_1_175 ec70722_3027_1_118

@[reducible] noncomputable def ec70722_3027_1_284 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_265 p)

@[reducible] noncomputable def ec70722_3027_1_285 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_3027_1_265 p)

@[reducible] noncomputable def ec70722_3027_1_286 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_260 p)

@[reducible] noncomputable def ec70722_3027_1_287 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Pad.shift p t (@Option.some (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ℓ)

@[reducible] noncomputable def ec70722_3027_1_288 :
    Nat :=
  Nat.mul (nat_lit 70) ec70722_3027_1_255

@[reducible] noncomputable def ec70722_3027_1_289 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_270 p)

@[reducible] noncomputable def ec70722_3027_1_290 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_271 p)

@[reducible] noncomputable def ec70722_3027_1_291 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec70722_3027_1_240 m ν j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec70722_3027_1_292 :
    Nat :=
  ec70722_3027_1_16 ec70722_3027_1_261

@[reducible] noncomputable def ec70722_3027_1_293 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_36

@[reducible] noncomputable def ec70722_3027_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_281

@[reducible] noncomputable def ec70722_3027_1_295 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70722_3027_1_278

@[reducible] noncomputable def ec70722_3027_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_3027_1_278

@[reducible] noncomputable def ec70722_3027_1_297 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec70722_3027_1_284 p)

@[reducible] noncomputable def ec70722_3027_1_298 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70722_3027_1_278

@[reducible] noncomputable def ec70722_3027_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_3027_1_278

@[reducible] noncomputable def ec70722_3027_1_300 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_31 (ec70722_3027_1_75 p) ec70722_3027_1_151

@[reducible] noncomputable def ec70722_3027_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_3027_1_278

@[reducible] noncomputable def ec70722_3027_1_302 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_60 (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real ec70722_3027_1_22)) (ec70722_3027_1_88 m ν j))

@[reducible] noncomputable def ec70722_3027_1_303 :
    Nat :=
  ec70722_3027_1_229 ec70722_3027_1_67

@[reducible] noncomputable def ec70722_3027_1_304 :
    Nat :=
  ec70722_3027_1_230 ec70722_3027_1_67

@[reducible] noncomputable def ec70722_3027_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_3027_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec70722_3027_1_17 ec70722_3027_1_98 ec70722_3027_1_162

@[reducible] noncomputable def ec70722_3027_1_306 :
    Nat :=
  ec70722_3027_1_16 ec70722_3027_1_275

@[reducible] noncomputable def ec70722_3027_1_307 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @Int.cast Real Real.instIntCast (ec70722_3027_1_287 p t ℓ)

@[reducible] noncomputable def ec70722_3027_1_308 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_294

@[reducible] noncomputable def ec70722_3027_1_309 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_294

@[reducible] noncomputable def ec70722_3027_1_310 :
    Nat :=
  Nat.add ec70722_3027_1_194 ec70722_3027_1_150

@[reducible] noncomputable def ec70722_3027_1_311 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_304

@[reducible] noncomputable def ec70722_3027_1_312 :
    Nat :=
  Nat.add ec70722_3027_1_147 ec70722_3027_1_202

@[reducible] noncomputable def ec70722_3027_1_313 :
    Nat :=
  ec70722_3027_1_247 ec70722_3027_1_74

@[reducible] noncomputable def ec70722_3027_1_314 :
    Nat :=
  Nat.add ec70722_3027_1_140 ec70722_3027_1_199

@[reducible] noncomputable def ec70722_3027_1_315 :
    Nat :=
  ec70722_3027_1_308 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_316 :
    Nat :=
  ec70722_3027_1_229 ec70722_3027_1_104

@[reducible] noncomputable def ec70722_3027_1_317 :
    Nat :=
  ec70722_3027_1_230 ec70722_3027_1_104

@[reducible] noncomputable def ec70722_3027_1_318 :
    Nat :=
  Nat.add ec70722_3027_1_170 ec70722_3027_1_191

@[reducible] noncomputable def ec70722_3027_1_319 :
    Nat :=
  ec70722_3027_1_309 (nat_lit 1)

@[reducible] noncomputable def ec70722_3027_1_320 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_3027_1_303

@[reducible] noncomputable def ec70722_3027_1_321 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_74

@[reducible] noncomputable def ec70722_3027_1_322 :
    Nat :=
  Nat.add ec70722_3027_1_137 ec70722_3027_1_219

@[reducible] noncomputable def ec70722_3027_1_323 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_3027_1_313

@[reducible] noncomputable def ec70722_3027_1_324 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3027_1_319

@[reducible] noncomputable def ec70722_3027_1_325 :
    Nat :=
  Nat.add ec70722_3027_1_154 ec70722_3027_1_222

@[reducible] noncomputable def ec70722_3027_1_326 :
    Nat :=
  Nat.add ec70722_3027_1_218 ec70722_3027_1_163

@[reducible] noncomputable def ec70722_3027_1_327 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_7

@[reducible] noncomputable def ec70722_3027_1_328 :
    Nat :=
  ec70722_3027_1_230 ec70722_3027_1_146

@[reducible] noncomputable def ec70722_3027_1_329 :
    Nat :=
  ec70722_3027_1_229 ec70722_3027_1_146

@[reducible] noncomputable def ec70722_3027_1_330 :
    Nat :=
  Nat.add ec70722_3027_1_161 ec70722_3027_1_226

@[reducible] noncomputable def ec70722_3027_1_331 :
    Nat :=
  Nat.add ec70722_3027_1_215 ec70722_3027_1_153

@[reducible] noncomputable def ec70722_3027_1_332 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_125

@[reducible] noncomputable def ec70722_3027_1_333 :
    Nat :=
  ec70722_3027_1_247 ec70722_3027_1_125

@[reducible] noncomputable def ec70722_3027_1_334 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_321

@[reducible] noncomputable def ec70722_3027_1_335 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_7

@[reducible] noncomputable def ec70722_3027_1_336 :
    Nat :=
  Nat.mul (nat_lit 69) ec70722_3027_1_315

@[reducible] noncomputable def ec70722_3027_1_337 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @ec70722_3027_1_2 Real.instAddGroup (ec70722_3027_1_307 p t ℓ)

@[reducible] noncomputable def ec70722_3027_1_338 :
    Nat :=
  ec70722_3027_1_21 ec70722_3027_1_310

@[reducible] noncomputable def ec70722_3027_1_339 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec70722_3027_1_318

@[reducible] noncomputable def ec70722_3027_1_340 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_314

@[reducible] noncomputable def ec70722_3027_1_341 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_47

@[reducible] noncomputable def ec70722_3027_1_342 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_3027_1_327

@[reducible] noncomputable def ec70722_3027_1_343 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_3027_1_335

@[reducible] noncomputable def ec70722_3027_1_344 :
    Nat :=
  Nat.add ec70722_3027_1_200 ec70722_3027_1_227

@[reducible] noncomputable def ec70722_3027_1_345 :
    Nat :=
  Nat.add ec70722_3027_1_187 ec70722_3027_1_213

@[reducible] noncomputable def ec70722_3027_1_346 :
    Nat :=
  ec70722_3027_1_230 ec70722_3027_1_196

@[reducible] noncomputable def ec70722_3027_1_347 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_47

@[reducible] noncomputable def ec70722_3027_1_349 :
    Nat :=
  ec70722_3027_1_229 ec70722_3027_1_196

@[reducible] noncomputable def ec70722_3027_1_350 :
    Nat :=
  Nat.mul (nat_lit 100) ec70722_3027_1_335

@[reducible] noncomputable def ec70722_3027_1_351 :
    Nat :=
  ec70722_3027_1_247 ec70722_3027_1_165

@[reducible] noncomputable def ec70722_3027_1_352 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_165

@[reducible] noncomputable def ec70722_3027_1_353 :
    Nat :=
  ec70722_3027_1_11 ec70722_3027_1_325

@[reducible] noncomputable def ec70722_3027_1_354 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_3027_1_337 p t ℓ)

@[reducible] noncomputable def ec70722_3027_1_355 :
    Nat :=
  ec70722_3027_1_4 ec70722_3027_1_330

@[reducible] noncomputable def ec70722_3027_1_356 :
    Nat :=
  ec70722_3027_1_10 ec70722_3027_1_326

@[reducible] noncomputable def ec70722_3027_1_357 :
    Nat :=
  ec70722_3027_1_21 ec70722_3027_1_331

@[reducible] noncomputable def ec70722_3027_1_358 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_337 p t ℓ)

@[reducible] noncomputable def ec70722_3027_1_359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 142208)) ec70722_3027_1_324

@[reducible] noncomputable def ec70722_3027_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_3027_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec70722_3027_1_38 ec70722_3027_1_27 ec70722_3027_1_269

@[reducible] noncomputable def ec70722_3027_1_361 :
    Nat :=
  Nat.add ec70722_3027_1_193 ec70722_3027_1_233

@[reducible] noncomputable def ec70722_3027_1_362 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_195

@[reducible] noncomputable def ec70722_3027_1_363 :
    Nat :=
  Nat.add ec70722_3027_1_237 ec70722_3027_1_204

@[reducible] noncomputable def ec70722_3027_1_364 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_68

@[reducible] noncomputable def ec70722_3027_1_365 :
    Nat :=
  ec70722_3027_1_247 ec70722_3027_1_195

@[reducible] noncomputable def ec70722_3027_1_366 :
    Nat :=
  Nat.add ec70722_3027_1_236 ec70722_3027_1_188

@[reducible] noncomputable def ec70722_3027_1_367 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_3027_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec70722_3027_1_43 ec70722_3027_1_26 ec70722_3027_1_267

@[reducible] noncomputable def ec70722_3027_1_368 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_68

@[reducible] noncomputable def ec70722_3027_1_369 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_3027_1_98 ec70722_3027_1_298

@[reducible] noncomputable def ec70722_3027_1_370 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_344

@[reducible] noncomputable def ec70722_3027_1_371 :
    Nat :=
  ec70722_3027_1_11 ec70722_3027_1_345

@[reducible] noncomputable def ec70722_3027_1_372 :
    Nat :=
  Nat.mul (nat_lit 3) ec70722_3027_1_364

@[reducible] noncomputable def ec70722_3027_1_373 :
    Nat :=
  ec70722_3027_1_247 ec70722_3027_1_216

@[reducible] noncomputable def ec70722_3027_1_374 :
    Nat :=
  ec70722_3027_1_248 ec70722_3027_1_216

@[reducible] noncomputable def ec70722_3027_1_375 :
    Nat :=
  Nat.add ec70722_3027_1_182 ec70722_3027_1_254

@[reducible] noncomputable def ec70722_3027_1_376 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3027_1_368

@[reducible] noncomputable def ec70722_3027_1_377 :
    Nat :=
  Nat.add ec70722_3027_1_185 ec70722_3027_1_258

@[reducible] noncomputable def ec70722_3027_1_378 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_116

@[reducible] noncomputable def ec70722_3027_1_379 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_116

@[reducible] noncomputable def ec70722_3027_1_380 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec70722_3027_1_366

@[reducible] noncomputable def ec70722_3027_1_381 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_60 (@Int.cast Real (@AddGroupWithOne.toIntCast Real ec70722_3027_1_22) (ec70722_3027_1_287 p t ℓ))

@[reducible] noncomputable def ec70722_3027_1_382 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_65 (ec70722_3027_1_75 p) (ec70722_3027_1_266 p)

@[reducible] noncomputable def ec70722_3027_1_383 :
    Nat :=
  ec70722_3027_1_10 ec70722_3027_1_361

@[reducible] noncomputable def ec70722_3027_1_384 :
    Nat :=
  Nat.add ec70722_3027_1_235 ec70722_3027_1_239

@[reducible] noncomputable def ec70722_3027_1_385 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_156

@[reducible] noncomputable def ec70722_3027_1_386 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_156

@[reducible] noncomputable def ec70722_3027_1_387 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_375

@[reducible] noncomputable def ec70722_3027_1_389 :
    Nat :=
  ec70722_3027_1_4 ec70722_3027_1_377

@[reducible] noncomputable def ec70722_3027_1_390 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_183

@[reducible] noncomputable def ec70722_3027_1_391 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_3027_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) ec70722_3027_1_1 (ec70722_3027_1_284 p) ec70722_3027_1_168

@[reducible] noncomputable def ec70722_3027_1_392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70722_3027_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec70722_3027_1_20 ec70722_3027_1_278 ec70722_3027_1_172

@[reducible] noncomputable def ec70722_3027_1_393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_3027_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70722_3027_1_14 ec70722_3027_1_278 ec70722_3027_1_139

@[reducible] noncomputable def ec70722_3027_1_394 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_183

@[reducible] noncomputable def ec70722_3027_1_395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_7 ec70722_3027_1_278 ec70722_3027_1_157

@[reducible] noncomputable def ec70722_3027_1_396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_3027_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70722_3027_1_15 ec70722_3027_1_278 ec70722_3027_1_167

@[reducible] noncomputable def ec70722_3027_1_397 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_13 (ec70722_3027_1_290 p) ec70722_3027_1_169

@[reducible] noncomputable def ec70722_3027_1_398 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_3027_1_388

@[reducible] noncomputable def ec70722_3027_1_399 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_0) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec70722_3027_1_0 (ec70722_3027_1_135 m ν j) (ec70722_3027_1_291 m ν j)

@[reducible] noncomputable def ec70722_3027_1_400 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) ec70722_3027_1_5 (ec70722_3027_1_290 p) ec70722_3027_1_149

@[reducible] noncomputable def ec70722_3027_1_401 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_228

@[reducible] noncomputable def ec70722_3027_1_402 :
    Nat :=
  Nat.add ec70722_3027_1_263 ec70722_3027_1_250

@[reducible] noncomputable def ec70722_3027_1_403 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_228

@[reducible] noncomputable def ec70722_3027_1_407 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_3027_1_398

@[reducible] noncomputable def ec70722_3027_1_409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367

@[reducible] noncomputable def ec70722_3027_1_410 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_245

@[reducible] noncomputable def ec70722_3027_1_411 :
    Nat :=
  Nat.add ec70722_3027_1_280 ec70722_3027_1_251

@[reducible] noncomputable def ec70722_3027_1_412 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_245

@[reducible] noncomputable def ec70722_3027_1_415 :
    Nat :=
  Nat.add ec70722_3027_1_259 ec70722_3027_1_283

@[reducible] noncomputable def ec70722_3027_1_417 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3027_1_410

@[reducible] noncomputable def ec70722_3027_1_420 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_111 (ec70722_3027_1_382 p)

@[reducible] noncomputable def ec70722_3027_1_422 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_249

@[reducible] noncomputable def ec70722_3027_1_423 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_249

@[reducible] noncomputable def ec70722_3027_1_426 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_411

@[reducible] noncomputable def ec70722_3027_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392

@[reducible] noncomputable def ec70722_3027_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_3027_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec70722_3027_1_72 ec70722_3027_1_28 ec70722_3027_1_360

@[reducible] noncomputable def ec70722_3027_1_433 :
    Nat :=
  Nat.add ec70722_3027_1_293 ec70722_3027_1_276

@[reducible] noncomputable def ec70722_3027_1_435 :
    Nat :=
  Nat.add ec70722_3027_1_311 ec70722_3027_1_256

@[reducible] noncomputable def ec70722_3027_1_437 :
    Nat :=
  ec70722_3027_1_308 ec70722_3027_1_281

@[reducible] noncomputable def ec70722_3027_1_438 :
    Nat :=
  ec70722_3027_1_309 ec70722_3027_1_281

@[reducible] noncomputable def ec70722_3027_1_439 :
    Nat :=
  Nat.add ec70722_3027_1_257 ec70722_3027_1_329

@[reducible] noncomputable def ec70722_3027_1_440 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3027_1_438

@[reducible] noncomputable def ec70722_3027_1_441 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3027_1_437

@[reducible] noncomputable def ec70722_3027_1_442 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_3027_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) ec70722_3027_1_39 (ec70722_3027_1_25 p) (ec70722_3027_1_391 p)

@[reducible] noncomputable def ec70722_3027_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_3027_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70722_3027_1_33 ec70722_3027_1_26 ec70722_3027_1_396

@[reducible] noncomputable def ec70722_3027_1_444 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_433

@[reducible] noncomputable def ec70722_3027_1_445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_3027_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70722_3027_1_44 ec70722_3027_1_27 ec70722_3027_1_393

@[reducible] noncomputable def ec70722_3027_1_446 :
    Nat :=
  Nat.add ec70722_3027_1_334 ec70722_3027_1_288

@[reducible] noncomputable def ec70722_3027_1_447 :
    Nat :=
  Nat.add ec70722_3027_1_384 ec70722_3027_1_190

@[reducible] noncomputable def ec70722_3027_1_448 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_439

@[reducible] noncomputable def ec70722_3027_1_449 :
    Nat :=
  Nat.add ec70722_3027_1_279 ec70722_3027_1_351

@[reducible] noncomputable def ec70722_3027_1_450 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec70722_3027_1_447

@[reducible] noncomputable def ec70722_3027_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_3027_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_3027_1_3 ec70722_3027_1_388 ec70722_3027_1_141

@[reducible] noncomputable def ec70722_3027_1_452 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_3027_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec70722_3027_1_42 ec70722_3027_1_278 ec70722_3027_1_305

@[reducible] noncomputable def ec70722_3027_1_453 :
    Nat :=
  Nat.add ec70722_3027_1_389 ec70722_3027_1_231

@[reducible] noncomputable def ec70722_3027_1_454 :
    Nat :=
  Nat.add ec70722_3027_1_317 ec70722_3027_1_329

@[reducible] noncomputable def ec70722_3027_1_455 :
    Nat :=
  Nat.add ec70722_3027_1_246 ec70722_3027_1_380

@[reducible] noncomputable def ec70722_3027_1_456 :
    Nat :=
  Nat.add ec70722_3027_1_277 ec70722_3027_1_363

@[reducible] noncomputable def ec70722_3027_1_457 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_449

@[reducible] noncomputable def ec70722_3027_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_12) :=
  ec70722_3027_1_31 ec70722_3027_1_398 ec70722_3027_1_151

@[reducible] noncomputable def ec70722_3027_1_459 :
    Nat :=
  Nat.add ec70722_3027_1_349 ec70722_3027_1_320

@[reducible] noncomputable def ec70722_3027_1_460 :
    Nat :=
  Nat.add ec70722_3027_1_282 ec70722_3027_1_373

@[reducible] noncomputable def ec70722_3027_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429

@[reducible] noncomputable def ec70722_3027_1_466 :
    Nat :=
  Nat.add ec70722_3027_1_333 ec70722_3027_1_323

@[reducible] noncomputable def ec70722_3027_1_467 :
    Nat :=
  Nat.add ec70722_3027_1_346 ec70722_3027_1_316

@[reducible] noncomputable def ec70722_3027_1_468 :
    Nat :=
  ec70722_3027_1_11 ec70722_3027_1_456

@[reducible] noncomputable def ec70722_3027_1_469 :
    Nat :=
  Nat.add ec70722_3027_1_322 ec70722_3027_1_338

@[reducible] noncomputable def ec70722_3027_1_472 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_454

@[reducible] noncomputable def ec70722_3027_1_482 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)

@[reducible] noncomputable def ec70722_3027_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443

@[reducible] noncomputable def ec70722_3027_1_490 :
    Nat :=
  Nat.add ec70722_3027_1_336 ec70722_3027_1_350

@[reducible] noncomputable def ec70722_3027_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445

@[reducible] noncomputable def ec70722_3027_1_492 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_467

@[reducible] noncomputable def ec70722_3027_1_497 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_460

@[reducible] noncomputable def ec70722_3027_1_502 :
    Nat :=
  Nat.add ec70722_3027_1_332 ec70722_3027_1_365

@[reducible] noncomputable def ec70722_3027_1_503 :
    Nat :=
  Nat.add ec70722_3027_1_341 ec70722_3027_1_343

@[reducible] noncomputable def ec70722_3027_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451

@[reducible] noncomputable def ec70722_3027_1_508 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2060)) ec70722_3027_1_490

@[reducible] noncomputable def ec70722_3027_1_509 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_502

@[reducible] noncomputable def ec70722_3027_1_510 :
    Nat :=
  Nat.add ec70722_3027_1_347 ec70722_3027_1_376

@[reducible] noncomputable def ec70722_3027_1_511 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_36 (ec70722_3027_1_260 p) (ec70722_3027_1_397 p)

@[reducible] noncomputable def ec70722_3027_1_512 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) ec70722_3027_1_40 (ec70722_3027_1_260 p) (ec70722_3027_1_400 p)

@[reducible] noncomputable def ec70722_3027_1_513 :
    Nat :=
  Nat.add ec70722_3027_1_362 ec70722_3027_1_373

@[reducible] noncomputable def ec70722_3027_1_514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_37) :=
  ec70722_3027_1_65 ec70722_3027_1_24 ec70722_3027_1_458

@[reducible] noncomputable def ec70722_3027_1_515 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_47 (ec70722_3027_1_284 p) ec70722_3027_1_395

@[reducible] noncomputable def ec70722_3027_1_516 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_510

@[reducible] noncomputable def ec70722_3027_1_517 :
    Nat :=
  Nat.add ec70722_3027_1_386 ec70722_3027_1_368

@[reducible] noncomputable def ec70722_3027_1_518 :
    Nat :=
  Nat.add ec70722_3027_1_372 ec70722_3027_1_378

@[reducible] noncomputable def ec70722_3027_1_519 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_513

@[reducible] noncomputable def ec70722_3027_1_520 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_3027_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_65 ec70722_3027_1_398 (ec70722_3027_1_300 p)

@[reducible] noncomputable def ec70722_3027_1_521 :
    Nat :=
  Nat.add ec70722_3027_1_327 ec70722_3027_1_412

@[reducible] noncomputable def ec70722_3027_1_522 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_518

@[reducible] noncomputable def ec70722_3027_1_524 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_517

@[reducible] noncomputable def ec70722_3027_1_525 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63999)) ec70722_3027_1_521

@[reducible] noncomputable def ec70722_3027_1_526 :
    Nat :=
  Nat.add ec70722_3027_1_371 ec70722_3027_1_402

@[reducible] noncomputable def ec70722_3027_1_527 :
    Nat :=
  Nat.add ec70722_3027_1_394 ec70722_3027_1_385

@[reducible] noncomputable def ec70722_3027_1_528 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec70722_3027_1_35 (ec70722_3027_1_337 p t ℓ) (ec70722_3027_1_399 m ν j)

@[reducible] noncomputable def ec70722_3027_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70722_3027_1_111 ec70722_3027_1_514

@[reducible] noncomputable def ec70722_3027_1_533 :
    Nat :=
  Nat.add ec70722_3027_1_306 ec70722_3027_1_446

@[reducible] noncomputable def ec70722_3027_1_537 :
    Nat :=
  Nat.add ec70722_3027_1_253 ec70722_3027_1_459

@[reducible] noncomputable def ec70722_3027_1_539 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@SubNegMonoid.toAddMonoid Real (@AddGroup.toSubNegMonoid Real ec70722_3027_1_6)))))) (ec70722_3027_1_381 p t ℓ) (ec70722_3027_1_302 m ν j)

@[reducible] noncomputable def ec70722_3027_1_540 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_527

@[reducible] noncomputable def ec70722_3027_1_541 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_111 (ec70722_3027_1_520 p)

@[reducible] noncomputable def ec70722_3027_1_544 :
    Nat :=
  Nat.add ec70722_3027_1_342 ec70722_3027_1_440

@[reducible] noncomputable def ec70722_3027_1_547 :
    Nat :=
  Nat.add ec70722_3027_1_403 ec70722_3027_1_390

@[reducible] noncomputable def ec70722_3027_1_548 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_68 (ec70722_3027_1_25 p) (ec70722_3027_1_515 p)

@[reducible] noncomputable def ec70722_3027_1_549 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_537

@[reducible] noncomputable def ec70722_3027_1_551 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_539 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_553 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_547

@[reducible] noncomputable def ec70722_3027_1_554 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec70722_3027_1_544

@[reducible] noncomputable def ec70722_3027_1_555 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_3027_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec70722_3027_1_79 (ec70722_3027_1_284 p) ec70722_3027_1_452

@[reducible] noncomputable def ec70722_3027_1_556 :
    Nat :=
  Nat.add ec70722_3027_1_352 ec70722_3027_1_466

@[reducible] noncomputable def ec70722_3027_1_557 :
    Nat :=
  Nat.add ec70722_3027_1_417 ec70722_3027_1_423

@[reducible] noncomputable def ec70722_3027_1_558 :
    Nat :=
  ec70722_3027_1_8 ec70722_3027_1_556

@[reducible] noncomputable def ec70722_3027_1_559 :
    Nat :=
  Nat.add ec70722_3027_1_387 ec70722_3027_1_450

@[reducible] noncomputable def ec70722_3027_1_560 :
    Nat :=
  Nat.add ec70722_3027_1_359 ec70722_3027_1_508

@[reducible] noncomputable def ec70722_3027_1_561 :
    Nat :=
  Nat.add ec70722_3027_1_441 ec70722_3027_1_422

@[reducible] noncomputable def ec70722_3027_1_563 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)

@[reducible] noncomputable def ec70722_3027_1_566 :
    Nat :=
  Nat.add ec70722_3027_1_379 ec70722_3027_1_503

@[reducible] noncomputable def ec70722_3027_1_568 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_74 ec70722_3027_1_278 (ec70722_3027_1_511 p)

@[reducible] noncomputable def ec70722_3027_1_571 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_561

@[reducible] noncomputable def ec70722_3027_1_574 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) ec70722_3027_1_67 ec70722_3027_1_278 (ec70722_3027_1_512 p)

@[reducible] noncomputable def ec70722_3027_1_576 :
    Nat :=
  Nat.add ec70722_3027_1_426 ec70722_3027_1_448

@[reducible] noncomputable def ec70722_3027_1_577 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_566

@[reducible] noncomputable def ec70722_3027_1_578 :
    Nat :=
  Nat.add ec70722_3027_1_415 ec70722_3027_1_468

@[reducible] noncomputable def ec70722_3027_1_579 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec70722_3027_1_81 (ec70722_3027_1_271 p) (ec70722_3027_1_528 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_580 :
    Nat :=
  Nat.add ec70722_3027_1_435 ec70722_3027_1_472

@[reducible] noncomputable def ec70722_3027_1_582 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_116 (ec70722_3027_1_286 p) (ec70722_3027_1_548 p)

@[reducible] noncomputable def ec70722_3027_1_583 :
    Nat :=
  Nat.add ec70722_3027_1_457 ec70722_3027_1_497

@[reducible] noncomputable def ec70722_3027_1_585 :
    Nat :=
  Nat.add ec70722_3027_1_519 ec70722_3027_1_444

@[reducible] noncomputable def ec70722_3027_1_586 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_125 (ec70722_3027_1_210 m ν j) (ec70722_3027_1_568 p)

@[reducible] noncomputable def ec70722_3027_1_589 :
    Nat :=
  Nat.add ec70722_3027_1_292 ec70722_3027_1_580

@[reducible] noncomputable def ec70722_3027_1_590 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) ec70722_3027_1_104 (ec70722_3027_1_289 p) (ec70722_3027_1_574 p)

@[reducible] noncomputable def ec70722_3027_1_591 :
    Nat :=
  Nat.add ec70722_3027_1_557 ec70722_3027_1_401

@[reducible] noncomputable def ec70722_3027_1_592 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_156 (ec70722_3027_1_75 p) (ec70722_3027_1_582 p)

@[reducible] noncomputable def ec70722_3027_1_593 :
    Nat :=
  ec70722_3027_1_23 ec70722_3027_1_591

@[reducible] noncomputable def ec70722_3027_1_594 :
    Nat :=
  Nat.add ec70722_3027_1_492 ec70722_3027_1_549

@[reducible] noncomputable def ec70722_3027_1_595 :
    Nat :=
  Nat.add ec70722_3027_1_509 ec70722_3027_1_558

@[reducible] noncomputable def ec70722_3027_1_596 :
    Nat :=
  Nat.add ec70722_3027_1_522 ec70722_3027_1_553

@[reducible] noncomputable def ec70722_3027_1_598 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) ec70722_3027_1_146 (ec70722_3027_1_265 p) (ec70722_3027_1_590 p)

@[reducible] noncomputable def ec70722_3027_1_603 :
    Nat :=
  Nat.add ec70722_3027_1_525 ec70722_3027_1_571

@[reducible] noncomputable def ec70722_3027_1_604 :
    Nat :=
  Nat.add ec70722_3027_1_524 ec70722_3027_1_577

@[reducible] noncomputable def ec70722_3027_1_606 :
    Nat :=
  Nat.add ec70722_3027_1_554 ec70722_3027_1_560

@[reducible] noncomputable def ec70722_3027_1_608 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_183 ec70722_3027_1_398 (ec70722_3027_1_592 p)

@[reducible] noncomputable def ec70722_3027_1_609 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec70722_3027_1_118 (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_579 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_610 :
    Nat :=
  Nat.add ec70722_3027_1_533 ec70722_3027_1_585

@[reducible] noncomputable def ec70722_3027_1_611 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_621 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_228 ec70722_3027_1_24 (ec70722_3027_1_608 p)

@[reducible] noncomputable def ec70722_3027_1_622 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) ec70722_3027_1_196) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) ec70722_3027_1_196 (ec70722_3027_1_358 p t ℓ) (ec70722_3027_1_598 p)

@[reducible] noncomputable def ec70722_3027_1_623 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_165 (ec70722_3027_1_551 p m ν t j ℓ) (ec70722_3027_1_586 p m ν j)

@[reducible] noncomputable def ec70722_3027_1_625 :
    Nat :=
  Nat.add ec70722_3027_1_516 ec70722_3027_1_596

@[reducible] noncomputable def ec70722_3027_1_631 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)

@[reducible] noncomputable def ec70722_3027_1_638 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_245 ec70722_3027_1_27 (ec70722_3027_1_621 p)

@[reducible] noncomputable def ec70722_3027_1_639 :
    Nat :=
  Nat.add ec70722_3027_1_576 ec70722_3027_1_594

@[reducible] noncomputable def ec70722_3027_1_641 :
    Nat :=
  Nat.add ec70722_3027_1_540 ec70722_3027_1_604

@[reducible] noncomputable def ec70722_3027_1_642 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_195) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_195 (ec70722_3027_1_289 p) (ec70722_3027_1_623 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_643 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_249 ec70722_3027_1_28 (ec70722_3027_1_638 p)

@[reducible] noncomputable def ec70722_3027_1_647 :
    Nat :=
  Nat.add ec70722_3027_1_583 ec70722_3027_1_595

@[reducible] noncomputable def ec70722_3027_1_649 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) ec70722_3027_1_281) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) ec70722_3027_1_281 ec70722_3027_1_26 (ec70722_3027_1_643 p)

@[reducible] noncomputable def ec70722_3027_1_650 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) ec70722_3027_1_216 (ec70722_3027_1_265 p) (ec70722_3027_1_642 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_651 :
    Nat :=
  Nat.add ec70722_3027_1_593 ec70722_3027_1_603

@[reducible] noncomputable def ec70722_3027_1_655 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)

@[reducible] noncomputable def ec70722_3027_1_664 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)

@[reducible] noncomputable def ec70722_3027_1_680 :
    Nat :=
  Nat.add ec70722_3027_1_606 ec70722_3027_1_625

@[reducible] noncomputable def ec70722_3027_1_684 :
    Nat :=
  Nat.add ec70722_3027_1_651 ec70722_3027_1_641

@[reducible] noncomputable def ec70722_3027_1_787 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_337 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_790 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_358 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_797 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_240 m ν j

@[reducible] noncomputable def ec70722_3027_1_798 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_0) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_399 m ν j

@[reducible] noncomputable def ec70722_3027_1_800 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_337 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_801 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_358 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_803 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_135 m ν j

@[reducible] noncomputable def ec70722_3027_1_805 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_291 m ν j

@[reducible] noncomputable def ec70722_3027_1_806 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_354 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_808 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_210 m ν j

@[reducible] noncomputable def ec70722_3027_1_811 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_586 p m ν j

@[reducible] noncomputable def ec70722_3027_1_813 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_551 p m ν t j ℓ

@[reducible] noncomputable def ec70722_3027_1_814 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_539 p m ν t j ℓ

@[reducible] noncomputable def ec70722_3027_1_820 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_528 p m ν t j ℓ

@[reducible] noncomputable def ec70722_3027_1_839 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_801 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_840 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_800 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_842 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_797 m ν j

@[reducible] noncomputable def ec70722_3027_1_843 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_803 m ν j

@[reducible] noncomputable def ec70722_3027_1_844 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_805 m ν j

@[reducible] noncomputable def ec70722_3027_1_845 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_800 p t ℓ

@[reducible] noncomputable def ec70722_3027_1_846 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_808 m ν j

@[reducible] noncomputable def ec70722_3027_1_848 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_0) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_798 m ν j

@[reducible] noncomputable def ec70722_3027_1_849 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) ec70722_3027_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_811 p m ν j

@[reducible] noncomputable def ec70722_3027_1_857 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_814 p m ν t j ℓ

@[reducible] noncomputable def ec70722_3027_1_858 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec70722_3027_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_820 p m ν t j ℓ

@[reducible] noncomputable def ec70722_3027_1_870 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (m ν : Nat) → Int → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_813 p m ν t j ℓ

@[reducible] noncomputable def ec70722_3156_1_0 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_28 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_3156_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec70722_3156_1_20

@[reducible] noncomputable def ec70722_3156_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec70722_3156_1_2

@[reducible] noncomputable def ec70722_3156_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec70722_3156_1_9

@[reducible] noncomputable def ec70722_3156_1_36 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec70722_3156_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_3156_1_4

@[reducible] noncomputable def ec70722_3156_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec70722_3156_1_13

@[reducible] noncomputable def ec70722_3156_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_13

@[reducible] noncomputable def ec70722_3156_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70722_3156_1_14

@[reducible] noncomputable def ec70722_3156_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70722_3156_1_11

@[reducible] noncomputable def ec70722_3156_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_10

@[reducible] noncomputable def ec70722_3156_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_8

@[reducible] noncomputable def ec70722_3156_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_17

@[reducible] noncomputable def ec70722_3156_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_22

@[reducible] noncomputable def ec70722_3156_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_3156_1_27

@[reducible] noncomputable def ec70722_3156_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70722_3156_1_27

@[reducible] noncomputable def ec70722_3156_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_3156_1_27

@[reducible] noncomputable def ec70722_3156_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_3156_1_26

@[reducible] noncomputable def ec70722_3156_1_51 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_3156_1_28 p)

@[reducible] noncomputable def ec70722_3156_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70722_3156_1_23

@[reducible] noncomputable def ec70722_3156_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec70722_3156_1_28 p)

@[reducible] noncomputable def ec70722_3156_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_37

@[reducible] noncomputable def ec70722_3156_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70722_3156_1_24

@[reducible] noncomputable def ec70722_3156_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70722_3156_1_28 p)

@[reducible] noncomputable def ec70722_3156_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_37

@[reducible] noncomputable def ec70722_3156_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_39

@[reducible] noncomputable def ec70722_3156_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_43

@[reducible] noncomputable def ec70722_3156_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70722_3156_1_40

@[reducible] noncomputable def ec70722_3156_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec70722_3156_1_34

@[reducible] noncomputable def ec70722_3156_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70722_3156_1_42

@[reducible] noncomputable def ec70722_3156_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_46

@[reducible] noncomputable def ec70722_3156_1_66 :
    Nat :=
  ec70722_3156_1_54 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_3156_1_36 p)

@[reducible] noncomputable def ec70722_3156_1_68 :
    Nat :=
  ec70722_3156_1_58 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_45

@[reducible] noncomputable def ec70722_3156_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec70722_3156_1_32

@[reducible] noncomputable def ec70722_3156_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec70722_3156_1_33

@[reducible] noncomputable def ec70722_3156_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec70722_3156_1_39

@[reducible] noncomputable def ec70722_3156_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_44

@[reducible] noncomputable def ec70722_3156_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70722_3156_1_56

@[reducible] noncomputable def ec70722_3156_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_62

@[reducible] noncomputable def ec70722_3156_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec70722_3156_1_56

@[reducible] noncomputable def ec70722_3156_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec70722_3156_1_56

@[reducible] noncomputable def ec70722_3156_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_71

@[reducible] noncomputable def ec70722_3156_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_63

@[reducible] noncomputable def ec70722_3156_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_62

@[reducible] noncomputable def ec70722_3156_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_63

@[reducible] noncomputable def ec70722_3156_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_59

@[reducible] noncomputable def ec70722_3156_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec70722_3156_1_56

@[reducible] noncomputable def ec70722_3156_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_3156_1_56

@[reducible] noncomputable def ec70722_3156_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_59

@[reducible] noncomputable def ec70722_3156_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_71

@[reducible] noncomputable def ec70722_3156_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec70722_3156_1_67 p)

@[reducible] noncomputable def ec70722_3156_1_92 :
    Nat :=
  ec70722_3156_1_82 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_65

@[reducible] noncomputable def ec70722_3156_1_95 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3156_1_68

@[reducible] noncomputable def ec70722_3156_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70722_3156_1_64

@[reducible] noncomputable def ec70722_3156_1_97 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_3156_1_66

@[reducible] noncomputable def ec70722_3156_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_73

@[reducible] noncomputable def ec70722_3156_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59

@[reducible] noncomputable def ec70722_3156_1_100 :
    Nat :=
  ec70722_3156_1_86 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_61

@[reducible] noncomputable def ec70722_3156_1_103 :
    Nat :=
  ec70722_3156_1_83 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec70722_3156_1_70

@[reducible] noncomputable def ec70722_3156_1_105 :
    Nat :=
  ec70722_3156_1_87 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_106 :
    Nat :=
  ec70722_3156_1_79 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_107 :
    Nat :=
  ec70722_3156_1_81 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_108 :
    Nat :=
  ec70722_3156_1_58 ec70722_3156_1_4

@[reducible] noncomputable def ec70722_3156_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_69

@[reducible] noncomputable def ec70722_3156_1_110 :
    Nat :=
  ec70722_3156_1_78 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_111 :
    Nat :=
  ec70722_3156_1_75 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_104

@[reducible] noncomputable def ec70722_3156_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_96

@[reducible] noncomputable def ec70722_3156_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_104

@[reducible] noncomputable def ec70722_3156_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_96

@[reducible] noncomputable def ec70722_3156_1_116 :
    Nat :=
  ec70722_3156_1_82 ec70722_3156_1_9

@[reducible] noncomputable def ec70722_3156_1_117 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70722_3156_1_106

@[reducible] noncomputable def ec70722_3156_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_3156_1_50 ec70722_3156_1_23

@[reducible] noncomputable def ec70722_3156_1_119 :
    Nat :=
  ec70722_3156_1_87 ec70722_3156_1_2

@[reducible] noncomputable def ec70722_3156_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17768))

@[reducible] noncomputable def ec70722_3156_1_121 :
    Nat :=
  ec70722_3156_1_75 ec70722_3156_1_14

@[reducible] noncomputable def ec70722_3156_1_122 :
    Nat :=
  ec70722_3156_1_113 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_94

@[reducible] noncomputable def ec70722_3156_1_124 :
    Nat :=
  ec70722_3156_1_86 ec70722_3156_1_13

@[reducible] noncomputable def ec70722_3156_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_98

@[reducible] noncomputable def ec70722_3156_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  ec70722_3156_1_0 ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec70722_3156_1_127 :
    Nat :=
  Nat.mul (nat_lit 297) ec70722_3156_1_105

@[reducible] noncomputable def ec70722_3156_1_128 :
    Nat :=
  ec70722_3156_1_78 ec70722_3156_1_2

@[reducible] noncomputable def ec70722_3156_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec70722_3156_1_130 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70722_3156_1_100

@[reducible] noncomputable def ec70722_3156_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec70722_3156_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec70722_3156_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec70722_3156_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_102

@[reducible] noncomputable def ec70722_3156_1_135 :
    Nat :=
  ec70722_3156_1_114 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825984))

@[reducible] noncomputable def ec70722_3156_1_137 :
    Nat :=
  ec70722_3156_1_112 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_138 :
    Nat :=
  ec70722_3156_1_81 ec70722_3156_1_14

@[reducible] noncomputable def ec70722_3156_1_139 :
    Nat :=
  ec70722_3156_1_79 ec70722_3156_1_9

@[reducible] noncomputable def ec70722_3156_1_140 :
    Nat :=
  ec70722_3156_1_83 ec70722_3156_1_13

@[reducible] noncomputable def ec70722_3156_1_141 :
    Nat :=
  ec70722_3156_1_115 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_142 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70722_3156_1_103

@[reducible] noncomputable def ec70722_3156_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_109

@[reducible] noncomputable def ec70722_3156_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16948))

@[reducible] noncomputable def ec70722_3156_1_145 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_0 (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec70722_3156_1_146 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46928))

@[reducible] noncomputable def ec70722_3156_1_147 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48336))

@[reducible] noncomputable def ec70722_3156_1_148 :
    Nat → Nat :=
  Nat.add ec70722_3156_1_142

@[reducible] noncomputable def ec70722_3156_1_151 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329136))

@[reducible] noncomputable def ec70722_3156_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_3156_1_95

@[reducible] noncomputable def ec70722_3156_1_156 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_3156_1_124

@[reducible] noncomputable def ec70722_3156_1_157 :
    Nat :=
  ec70722_3156_1_87 ec70722_3156_1_33

@[reducible] noncomputable def ec70722_3156_1_158 :
    Nat :=
  ec70722_3156_1_78 ec70722_3156_1_33

@[reducible] noncomputable def ec70722_3156_1_159 :
    Nat :=
  ec70722_3156_1_86 ec70722_3156_1_39

@[reducible] noncomputable def ec70722_3156_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_123

@[reducible] noncomputable def ec70722_3156_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_143

@[reducible] noncomputable def ec70722_3156_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_125

@[reducible] noncomputable def ec70722_3156_1_163 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3156_1_122

@[reducible] noncomputable def ec70722_3156_1_164 :
    Nat :=
  ec70722_3156_1_112 ec70722_3156_1_20

@[reducible] noncomputable def ec70722_3156_1_165 :
    Nat :=
  Nat.mul (nat_lit 1485) ec70722_3156_1_135

@[reducible] noncomputable def ec70722_3156_1_166 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70722_3156_1_141

@[reducible] noncomputable def ec70722_3156_1_167 :
    Nat :=
  ec70722_3156_1_75 ec70722_3156_1_40

@[reducible] noncomputable def ec70722_3156_1_168 :
    Nat :=
  ec70722_3156_1_79 ec70722_3156_1_34

@[reducible] noncomputable def ec70722_3156_1_169 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70722_3156_1_140

@[reducible] noncomputable def ec70722_3156_1_170 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_3156_1_138

@[reducible] noncomputable def ec70722_3156_1_171 :
    Nat :=
  ec70722_3156_1_81 ec70722_3156_1_40

@[reducible] noncomputable def ec70722_3156_1_172 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_3156_1_116

@[reducible] noncomputable def ec70722_3156_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_134

@[reducible] noncomputable def ec70722_3156_1_174 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3156_1_139

@[reducible] noncomputable def ec70722_3156_1_175 :
    Nat :=
  ec70722_3156_1_114 ec70722_3156_1_20

@[reducible] noncomputable def ec70722_3156_1_176 :
    Nat :=
  ec70722_3156_1_113 ec70722_3156_1_11

@[reducible] noncomputable def ec70722_3156_1_177 :
    Nat :=
  ec70722_3156_1_115 ec70722_3156_1_11

@[reducible] noncomputable def ec70722_3156_1_178 :
    Nat :=
  ec70722_3156_1_82 ec70722_3156_1_34

@[reducible] noncomputable def ec70722_3156_1_179 :
    Nat :=
  ec70722_3156_1_83 ec70722_3156_1_39

@[reducible] noncomputable def ec70722_3156_1_182 :
    Nat → Nat :=
  Nat.add ec70722_3156_1_179

@[reducible] noncomputable def ec70722_3156_1_183 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_150 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_3156_1_184 :
    Nat :=
  Nat.add ec70722_3156_1_177 (nat_lit 0)

@[reducible] noncomputable def ec70722_3156_1_185 :
    Nat :=
  ec70722_3156_1_113 ec70722_3156_1_42

@[reducible] noncomputable def ec70722_3156_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_173

@[reducible] noncomputable def ec70722_3156_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_161

@[reducible] noncomputable def ec70722_3156_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_160

@[reducible] noncomputable def ec70722_3156_1_189 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_3156_1_159

@[reducible] noncomputable def ec70722_3156_1_190 :
    Nat :=
  Nat.mul (nat_lit 128) ec70722_3156_1_158

@[reducible] noncomputable def ec70722_3156_1_191 :
    Nat :=
  ec70722_3156_1_112 ec70722_3156_1_32

@[reducible] noncomputable def ec70722_3156_1_192 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_157

@[reducible] noncomputable def ec70722_3156_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_162

@[reducible] noncomputable def ec70722_3156_1_194 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3156_1_167

@[reducible] noncomputable def ec70722_3156_1_195 :
    Nat :=
  ec70722_3156_1_115 ec70722_3156_1_42

@[reducible] noncomputable def ec70722_3156_1_196 :
    Nat :=
  ec70722_3156_1_114 ec70722_3156_1_32

@[reducible] noncomputable def ec70722_3156_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_188

@[reducible] noncomputable def ec70722_3156_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 76)) ec70722_3156_1_163

@[reducible] noncomputable def ec70722_3156_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_188

@[reducible] noncomputable def ec70722_3156_1_200 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_196

@[reducible] noncomputable def ec70722_3156_1_201 :
    Nat :=
  ec70722_3156_1_112 ec70722_3156_1_70

@[reducible] noncomputable def ec70722_3156_1_202 :
    Nat :=
  ec70722_3156_1_197 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_203 :
    Nat :=
  ec70722_3156_1_113 ec70722_3156_1_64

@[reducible] noncomputable def ec70722_3156_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_186

@[reducible] noncomputable def ec70722_3156_1_205 :
    Nat :=
  ec70722_3156_1_114 ec70722_3156_1_70

@[reducible] noncomputable def ec70722_3156_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_193

@[reducible] noncomputable def ec70722_3156_1_207 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_3156_1_185

@[reducible] noncomputable def ec70722_3156_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_187

@[reducible] noncomputable def ec70722_3156_1_209 :
    Nat :=
  ec70722_3156_1_199 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_210 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec70722_3156_1_184

@[reducible] noncomputable def ec70722_3156_1_211 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3156_1_202

@[reducible] noncomputable def ec70722_3156_1_213 :
    Nat :=
  ec70722_3156_1_199 ec70722_3156_1_22

@[reducible] noncomputable def ec70722_3156_1_214 :
    Nat :=
  Nat.mul (nat_lit 64) ec70722_3156_1_201

@[reducible] noncomputable def ec70722_3156_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_208

@[reducible] noncomputable def ec70722_3156_1_216 :
    Nat :=
  Nat.mul (nat_lit 32) ec70722_3156_1_203

@[reducible] noncomputable def ec70722_3156_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_204

@[reducible] noncomputable def ec70722_3156_1_218 :
    Nat :=
  Nat.add ec70722_3156_1_97 ec70722_3156_1_108

@[reducible] noncomputable def ec70722_3156_1_219 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_183 p ec70722_3156_1_30

@[reducible] noncomputable def ec70722_3156_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_206

@[reducible] noncomputable def ec70722_3156_1_221 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_183 p ec70722_3156_1_35

@[reducible] noncomputable def ec70722_3156_1_222 :
    Nat :=
  ec70722_3156_1_197 ec70722_3156_1_22

@[reducible] noncomputable def ec70722_3156_1_223 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70722_3156_1_209

@[reducible] noncomputable def ec70722_3156_1_224 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec70722_3156_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) ec70722_3156_1_9 (ec70722_3156_1_28 p) ec70722_3156_1_120

@[reducible] noncomputable def ec70722_3156_1_225 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Prop :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_3156_1_221 p)

@[reducible] noncomputable def ec70722_3156_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec70722_3156_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec70722_3156_1_2 ec70722_3156_1_23 ec70722_3156_1_133

@[reducible] noncomputable def ec70722_3156_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec70722_3156_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec70722_3156_1_20 ec70722_3156_1_24 ec70722_3156_1_132

@[reducible] noncomputable def ec70722_3156_1_229 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_3156_1_221 p)

@[reducible] noncomputable def ec70722_3156_1_230 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_22) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) ec70722_3156_1_22 (ec70722_3156_1_36 p) ec70722_3156_1_136

@[reducible] noncomputable def ec70722_3156_1_231 :
    Nat :=
  Nat.add ec70722_3156_1_107 ec70722_3156_1_121

@[reducible] noncomputable def ec70722_3156_1_232 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70722_3156_1_221 p)

@[reducible] noncomputable def ec70722_3156_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_217

@[reducible] noncomputable def ec70722_3156_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_220

@[reducible] noncomputable def ec70722_3156_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec70722_3156_1_236 :
    Nat :=
  ec70722_3156_1_197 ec70722_3156_1_46

@[reducible] noncomputable def ec70722_3156_1_237 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_3156_1_219 p)

@[reducible] noncomputable def ec70722_3156_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_215

@[reducible] noncomputable def ec70722_3156_1_239 :
    Nat :=
  ec70722_3156_1_199 ec70722_3156_1_46

@[reducible] noncomputable def ec70722_3156_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @ec70722_3156_1_25 (@ec70722_3156_1_12 (@NPow.toPow Real (@Monoid.toNPow Real (@MonoidWithZero.toMonoid Real Real.instMonoidWithZero)))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_41

@[reducible] noncomputable def ec70722_3156_1_241 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 73786976294838206463)) ec70722_3156_1_211

@[reducible] noncomputable def ec70722_3156_1_242 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_234

@[reducible] noncomputable def ec70722_3156_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_234

@[reducible] noncomputable def ec70722_3156_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_233

@[reducible] noncomputable def ec70722_3156_1_245 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_38 ec70722_3156_1_56 (ec70722_3156_1_145 p)

@[reducible] noncomputable def ec70722_3156_1_246 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_8 ec70722_3156_1_56 (ec70722_3156_1_147 p)

@[reducible] noncomputable def ec70722_3156_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_238

@[reducible] noncomputable def ec70722_3156_1_248 :
    Nat :=
  ec70722_3156_1_197 ec70722_3156_1_65

@[reducible] noncomputable def ec70722_3156_1_249 :
    Nat :=
  ec70722_3156_1_182 ec70722_3156_1_100

@[reducible] noncomputable def ec70722_3156_1_250 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_10 ec70722_3156_1_56 (ec70722_3156_1_146 p)

@[reducible] noncomputable def ec70722_3156_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_3156_1_235

@[reducible] noncomputable def ec70722_3156_1_252 :
    Nat :=
  ec70722_3156_1_199 ec70722_3156_1_65

@[reducible] noncomputable def ec70722_3156_1_253 :
    Nat :=
  ec70722_3156_1_242 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_254 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_3156_1_240 p)

@[reducible] noncomputable def ec70722_3156_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70722_3156_1_235

@[reducible] noncomputable def ec70722_3156_1_256 :
    Nat :=
  ec70722_3156_1_243 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_257 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_38 (ec70722_3156_1_67 p) ec70722_3156_1_126

@[reducible] noncomputable def ec70722_3156_1_258 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec70722_3156_1_229 p)

@[reducible] noncomputable def ec70722_3156_1_259 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_17 ec70722_3156_1_56 (ec70722_3156_1_151 p)

@[reducible] noncomputable def ec70722_3156_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_3156_1_235

@[reducible] noncomputable def ec70722_3156_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_247

@[reducible] noncomputable def ec70722_3156_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70722_3156_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) ec70722_3156_1_11 ec70722_3156_1_85 ec70722_3156_1_144

@[reducible] noncomputable def ec70722_3156_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_247

@[reducible] noncomputable def ec70722_3156_1_264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_244

@[reducible] noncomputable def ec70722_3156_1_265 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec70722_3156_1_231

@[reducible] noncomputable def ec70722_3156_1_266 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_244

@[reducible] noncomputable def ec70722_3156_1_267 :
    Nat :=
  ec70722_3156_1_261 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_268 :
    Nat :=
  ec70722_3156_1_263 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_269 :
    Nat :=
  ec70722_3156_1_197 ec70722_3156_1_94

@[reducible] noncomputable def ec70722_3156_1_270 :
    Nat :=
  ec70722_3156_1_266 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_271 :
    Nat :=
  ec70722_3156_1_148 ec70722_3156_1_156

@[reducible] noncomputable def ec70722_3156_1_272 :
    Nat :=
  Nat.add ec70722_3156_1_140 ec70722_3156_1_159

@[reducible] noncomputable def ec70722_3156_1_273 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_8

@[reducible] noncomputable def ec70722_3156_1_274 :
    Nat :=
  ec70722_3156_1_182 ec70722_3156_1_124

@[reducible] noncomputable def ec70722_3156_1_276 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_8

@[reducible] noncomputable def ec70722_3156_1_277 :
    Nat :=
  ec70722_3156_1_264 (nat_lit 1)

@[reducible] noncomputable def ec70722_3156_1_278 :
    Nat :=
  Nat.add ec70722_3156_1_117 ec70722_3156_1_172

@[reducible] noncomputable def ec70722_3156_1_279 :
    Nat :=
  ec70722_3156_1_199 ec70722_3156_1_94

@[reducible] noncomputable def ec70722_3156_1_280 :
    Nat :=
  ec70722_3156_1_19 ec70722_3156_1_249

@[reducible] noncomputable def ec70722_3156_1_281 :
    Nat :=
  Nat.add ec70722_3156_1_127 ec70722_3156_1_190

@[reducible] noncomputable def ec70722_3156_1_282 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_17

@[reducible] noncomputable def ec70722_3156_1_283 :
    Nat :=
  Nat.add ec70722_3156_1_192 ec70722_3156_1_128

@[reducible] noncomputable def ec70722_3156_1_284 :
    Nat :=
  Nat.add ec70722_3156_1_195 ec70722_3156_1_122

@[reducible] noncomputable def ec70722_3156_1_285 :
    Nat :=
  ec70722_3156_1_199 ec70722_3156_1_123

@[reducible] noncomputable def ec70722_3156_1_286 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_10

@[reducible] noncomputable def ec70722_3156_1_287 :
    Nat :=
  ec70722_3156_1_197 ec70722_3156_1_123

@[reducible] noncomputable def ec70722_3156_1_288 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_17

@[reducible] noncomputable def ec70722_3156_1_289 :
    Nat :=
  Nat.add ec70722_3156_1_135 ec70722_3156_1_191

@[reducible] noncomputable def ec70722_3156_1_290 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_44

@[reducible] noncomputable def ec70722_3156_1_291 :
    Nat :=
  Nat.add ec70722_3156_1_174 ec70722_3156_1_178

@[reducible] noncomputable def ec70722_3156_1_292 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3156_1_276

@[reducible] noncomputable def ec70722_3156_1_293 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_44

@[reducible] noncomputable def ec70722_3156_1_294 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_10

@[reducible] noncomputable def ec70722_3156_1_295 :
    Nat :=
  ec70722_3156_1_148 ec70722_3156_1_189

@[reducible] noncomputable def ec70722_3156_1_296 :
    Nat :=
  ec70722_3156_1_19 ec70722_3156_1_274

@[reducible] noncomputable def ec70722_3156_1_297 :
    Nat :=
  ec70722_3156_1_19 ec70722_3156_1_272

@[reducible] noncomputable def ec70722_3156_1_298 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec70722_3156_1_278

@[reducible] noncomputable def ec70722_3156_1_299 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_43

@[reducible] noncomputable def ec70722_3156_1_300 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_45

@[reducible] noncomputable def ec70722_3156_1_302 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3156_1_282

@[reducible] noncomputable def ec70722_3156_1_303 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_45

@[reducible] noncomputable def ec70722_3156_1_304 :
    Nat :=
  Nat.add ec70722_3156_1_169 ec70722_3156_1_189

@[reducible] noncomputable def ec70722_3156_1_305 :
    Nat :=
  ec70722_3156_1_197 ec70722_3156_1_160

@[reducible] noncomputable def ec70722_3156_1_306 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_43

@[reducible] noncomputable def ec70722_3156_1_307 :
    Nat :=
  ec70722_3156_1_199 ec70722_3156_1_160

@[reducible] noncomputable def ec70722_3156_1_308 :
    Nat :=
  Nat.add ec70722_3156_1_170 ec70722_3156_1_194

@[reducible] noncomputable def ec70722_3156_1_309 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_3156_1_294

@[reducible] noncomputable def ec70722_3156_1_310 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_73

@[reducible] noncomputable def ec70722_3156_1_311 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_73

@[reducible] noncomputable def ec70722_3156_1_312 :
    Nat :=
  ec70722_3156_1_5 ec70722_3156_1_292

@[reducible] noncomputable def ec70722_3156_1_313 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec70722_3156_1_289

@[reducible] noncomputable def ec70722_3156_1_314 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec70722_3156_1_284

@[reducible] noncomputable def ec70722_3156_1_315 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_283

@[reducible] noncomputable def ec70722_3156_1_316 :
    Nat :=
  ec70722_3156_1_19 ec70722_3156_1_291

@[reducible] noncomputable def ec70722_3156_1_317 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec70722_3156_1_281

@[reducible] noncomputable def ec70722_3156_1_318 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_69

@[reducible] noncomputable def ec70722_3156_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec70722_3156_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec70722_3156_1_32 ec70722_3156_1_26 ec70722_3156_1_228

@[reducible] noncomputable def ec70722_3156_1_320 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_60 (ec70722_3156_1_36 p) (ec70722_3156_1_221 p)

@[reducible] noncomputable def ec70722_3156_1_321 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_98

@[reducible] noncomputable def ec70722_3156_1_322 :
    Nat :=
  Nat.mul (nat_lit 4) ec70722_3156_1_307

@[reducible] noncomputable def ec70722_3156_1_323 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_61

@[reducible] noncomputable def ec70722_3156_1_324 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_98

@[reducible] noncomputable def ec70722_3156_1_325 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_61

@[reducible] noncomputable def ec70722_3156_1_326 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_69

@[reducible] noncomputable def ec70722_3156_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec70722_3156_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec70722_3156_1_33 ec70722_3156_1_27 ec70722_3156_1_227

@[reducible] noncomputable def ec70722_3156_1_328 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_3156_1_311

@[reducible] noncomputable def ec70722_3156_1_329 :
    Nat :=
  ec70722_3156_1_18 ec70722_3156_1_302

@[reducible] noncomputable def ec70722_3156_1_331 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_3156_1_85 ec70722_3156_1_255

@[reducible] noncomputable def ec70722_3156_1_332 :
    Nat :=
  ec70722_3156_1_15 ec70722_3156_1_309

@[reducible] noncomputable def ec70722_3156_1_333 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3156_1_326

@[reducible] noncomputable def ec70722_3156_1_334 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_125

@[reducible] noncomputable def ec70722_3156_1_335 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_109

@[reducible] noncomputable def ec70722_3156_1_336 :
    Nat :=
  Nat.add ec70722_3156_1_165 ec70722_3156_1_214

@[reducible] noncomputable def ec70722_3156_1_337 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_3156_1_318

@[reducible] noncomputable def ec70722_3156_1_338 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3156_1_325

@[reducible] noncomputable def ec70722_3156_1_339 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_102

@[reducible] noncomputable def ec70722_3156_1_340 :
    Nat :=
  Nat.add ec70722_3156_1_166 ec70722_3156_1_216

@[reducible] noncomputable def ec70722_3156_1_341 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_3156_1_323

@[reducible] noncomputable def ec70722_3156_1_342 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_109

@[reducible] noncomputable def ec70722_3156_1_343 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_125

@[reducible] noncomputable def ec70722_3156_1_344 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_102

@[reducible] noncomputable def ec70722_3156_1_345 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_72 (ec70722_3156_1_28 p) (ec70722_3156_1_257 p)

@[reducible] noncomputable def ec70722_3156_1_346 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_143

@[reducible] noncomputable def ec70722_3156_1_347 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_134

@[reducible] noncomputable def ec70722_3156_1_348 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_162

@[reducible] noncomputable def ec70722_3156_1_349 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_134

@[reducible] noncomputable def ec70722_3156_1_350 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_334

@[reducible] noncomputable def ec70722_3156_1_351 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_143

@[reducible] noncomputable def ec70722_3156_1_352 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_162

@[reducible] noncomputable def ec70722_3156_1_353 :
    Nat :=
  Nat.add ec70722_3156_1_200 ec70722_3156_1_205

@[reducible] noncomputable def ec70722_3156_1_355 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_173

@[reducible] noncomputable def ec70722_3156_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70722_3156_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec70722_3156_1_14 ec70722_3156_1_235 ec70722_3156_1_131

@[reducible] noncomputable def ec70722_3156_1_357 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_161

@[reducible] noncomputable def ec70722_3156_1_358 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_193

@[reducible] noncomputable def ec70722_3156_1_359 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_349

@[reducible] noncomputable def ec70722_3156_1_360 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_193

@[reducible] noncomputable def ec70722_3156_1_361 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_161

@[reducible] noncomputable def ec70722_3156_1_362 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_173

@[reducible] noncomputable def ec70722_3156_1_363 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_351

@[reducible] noncomputable def ec70722_3156_1_364 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_3156_1_354

@[reducible] noncomputable def ec70722_3156_1_365 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_206

@[reducible] noncomputable def ec70722_3156_1_366 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_186

@[reducible] noncomputable def ec70722_3156_1_367 :
    Nat :=
  ec70722_3156_1_243 ec70722_3156_1_206

@[reducible] noncomputable def ec70722_3156_1_368 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_186

@[reducible] noncomputable def ec70722_3156_1_369 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_187

@[reducible] noncomputable def ec70722_3156_1_370 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_360

@[reducible] noncomputable def ec70722_3156_1_371 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3156_1_358

@[reducible] noncomputable def ec70722_3156_1_372 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_187

@[reducible] noncomputable def ec70722_3156_1_374 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70722_3156_1_364

@[reducible] noncomputable def ec70722_3156_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327

@[reducible] noncomputable def ec70722_3156_1_379 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_208

@[reducible] noncomputable def ec70722_3156_1_380 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_208

@[reducible] noncomputable def ec70722_3156_1_381 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3156_1_372

@[reducible] noncomputable def ec70722_3156_1_382 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3156_1_367

@[reducible] noncomputable def ec70722_3156_1_384 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_369

@[reducible] noncomputable def ec70722_3156_1_386 :
    Nat :=
  ec70722_3156_1_242 ec70722_3156_1_220

@[reducible] noncomputable def ec70722_3156_1_387 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_3156_1_368

@[reducible] noncomputable def ec70722_3156_1_388 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_204

@[reducible] noncomputable def ec70722_3156_1_389 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_366

@[reducible] noncomputable def ec70722_3156_1_391 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_215

@[reducible] noncomputable def ec70722_3156_1_392 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_217

@[reducible] noncomputable def ec70722_3156_1_393 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_215

@[reducible] noncomputable def ec70722_3156_1_397 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_217

@[reducible] noncomputable def ec70722_3156_1_398 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_99 (ec70722_3156_1_345 p)

@[reducible] noncomputable def ec70722_3156_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec70722_3156_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec70722_3156_1_70 ec70722_3156_1_23 ec70722_3156_1_319

@[reducible] noncomputable def ec70722_3156_1_404 :
    Nat :=
  ec70722_3156_1_264 ec70722_3156_1_233

@[reducible] noncomputable def ec70722_3156_1_405 :
    Nat :=
  ec70722_3156_1_263 ec70722_3156_1_238

@[reducible] noncomputable def ec70722_3156_1_406 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_391

@[reducible] noncomputable def ec70722_3156_1_407 :
    Nat :=
  ec70722_3156_1_261 ec70722_3156_1_238

@[reducible] noncomputable def ec70722_3156_1_408 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_3156_1_397

@[reducible] noncomputable def ec70722_3156_1_409 :
    Nat :=
  ec70722_3156_1_266 ec70722_3156_1_233

@[reducible] noncomputable def ec70722_3156_1_410 :
    Nat :=
  Nat.mul (nat_lit 3) ec70722_3156_1_393

@[reducible] noncomputable def ec70722_3156_1_411 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_3156_1_392

@[reducible] noncomputable def ec70722_3156_1_412 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3156_1_229 p) ec70722_3156_1_251

@[reducible] noncomputable def ec70722_3156_1_413 :
    Nat :=
  Nat.add ec70722_3156_1_239 ec70722_3156_1_248

@[reducible] noncomputable def ec70722_3156_1_414 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) ec70722_3156_1_46 (ec70722_3156_1_219 p) (ec70722_3156_1_230 p)

@[reducible] noncomputable def ec70722_3156_1_415 :
    Nat :=
  ec70722_3156_1_16 ec70722_3156_1_413

@[reducible] noncomputable def ec70722_3156_1_416 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec70722_3156_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) ec70722_3156_1_34 (ec70722_3156_1_229 p) (ec70722_3156_1_224 p)

@[reducible] noncomputable def ec70722_3156_1_417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70722_3156_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec70722_3156_1_40 ec70722_3156_1_27 ec70722_3156_1_356

@[reducible] noncomputable def ec70722_3156_1_418 :
    Nat :=
  Nat.add ec70722_3156_1_210 ec70722_3156_1_314

@[reducible] noncomputable def ec70722_3156_1_419 :
    Nat :=
  Nat.add ec70722_3156_1_353 ec70722_3156_1_164

@[reducible] noncomputable def ec70722_3156_1_420 :
    Nat :=
  Nat.add ec70722_3156_1_222 ec70722_3156_1_305

@[reducible] noncomputable def ec70722_3156_1_421 :
    Nat :=
  Nat.add ec70722_3156_1_223 ec70722_3156_1_305

@[reducible] noncomputable def ec70722_3156_1_422 :
    Nat :=
  Nat.add ec70722_3156_1_213 ec70722_3156_1_305

@[reducible] noncomputable def ec70722_3156_1_423 :
    Nat :=
  Nat.add ec70722_3156_1_340 ec70722_3156_1_198

@[reducible] noncomputable def ec70722_3156_1_424 :
    Nat :=
  Nat.add ec70722_3156_1_293 ec70722_3156_1_253

@[reducible] noncomputable def ec70722_3156_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70722_3156_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) ec70722_3156_1_42 ec70722_3156_1_235 ec70722_3156_1_262

@[reducible] noncomputable def ec70722_3156_1_426 :
    Nat :=
  ec70722_3156_1_16 ec70722_3156_1_421

@[reducible] noncomputable def ec70722_3156_1_427 :
    Nat :=
  ec70722_3156_1_16 ec70722_3156_1_422

@[reducible] noncomputable def ec70722_3156_1_428 :
    Nat :=
  ec70722_3156_1_19 ec70722_3156_1_419

@[reducible] noncomputable def ec70722_3156_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_3156_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_3156_1_4 ec70722_3156_1_354 ec70722_3156_1_129

@[reducible] noncomputable def ec70722_3156_1_430 :
    Nat :=
  Nat.add ec70722_3156_1_322 ec70722_3156_1_236

@[reducible] noncomputable def ec70722_3156_1_431 :
    Nat :=
  Nat.add ec70722_3156_1_269 ec70722_3156_1_287

@[reducible] noncomputable def ec70722_3156_1_432 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_424

@[reducible] noncomputable def ec70722_3156_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_13) :=
  ec70722_3156_1_38 ec70722_3156_1_364 ec70722_3156_1_126

@[reducible] noncomputable def ec70722_3156_1_436 :
    Nat :=
  Nat.add ec70722_3156_1_299 ec70722_3156_1_277

@[reducible] noncomputable def ec70722_3156_1_438 :
    Nat :=
  Nat.add ec70722_3156_1_300 ec70722_3156_1_268

@[reducible] noncomputable def ec70722_3156_1_439 :
    Nat :=
  Nat.add ec70722_3156_1_273 ec70722_3156_1_310

@[reducible] noncomputable def ec70722_3156_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403

@[reducible] noncomputable def ec70722_3156_1_442 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec70722_3156_1_430

@[reducible] noncomputable def ec70722_3156_1_448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417

@[reducible] noncomputable def ec70722_3156_1_453 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)

@[reducible] noncomputable def ec70722_3156_1_459 :
    Nat :=
  ec70722_3156_1_1 ec70722_3156_1_438

@[reducible] noncomputable def ec70722_3156_1_460 :
    Nat :=
  ec70722_3156_1_5 ec70722_3156_1_439

@[reducible] noncomputable def ec70722_3156_1_466 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_436

@[reducible] noncomputable def ec70722_3156_1_467 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_60 (ec70722_3156_1_320 p) (ec70722_3156_1_240 p)

@[reducible] noncomputable def ec70722_3156_1_469 :
    Nat :=
  Nat.add ec70722_3156_1_324 ec70722_3156_1_290

@[reducible] noncomputable def ec70722_3156_1_471 :
    Nat :=
  Nat.add ec70722_3156_1_288 ec70722_3156_1_326

@[reducible] noncomputable def ec70722_3156_1_472 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429

@[reducible] noncomputable def ec70722_3156_1_474 :
    Nat :=
  Nat.add ec70722_3156_1_286 ec70722_3156_1_325

@[reducible] noncomputable def ec70722_3156_1_476 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_469

@[reducible] noncomputable def ec70722_3156_1_477 :
    Nat :=
  ec70722_3156_1_18 ec70722_3156_1_471

@[reducible] noncomputable def ec70722_3156_1_478 :
    Nat :=
  ec70722_3156_1_15 ec70722_3156_1_474

@[reducible] noncomputable def ec70722_3156_1_479 :
    Nat :=
  Nat.add ec70722_3156_1_342 ec70722_3156_1_303

@[reducible] noncomputable def ec70722_3156_1_480 :
    Nat :=
  Nat.add ec70722_3156_1_311 ec70722_3156_1_343

@[reducible] noncomputable def ec70722_3156_1_481 :
    Nat :=
  Nat.add ec70722_3156_1_344 ec70722_3156_1_306

@[reducible] noncomputable def ec70722_3156_1_482 :
    Nat :=
  Nat.add ec70722_3156_1_256 ec70722_3156_1_365

@[reducible] noncomputable def ec70722_3156_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_39) :=
  ec70722_3156_1_72 ec70722_3156_1_24 ec70722_3156_1_433

@[reducible] noncomputable def ec70722_3156_1_484 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec70722_3156_1_482

@[reducible] noncomputable def ec70722_3156_1_485 :
    Nat :=
  ec70722_3156_1_3 ec70722_3156_1_480

@[reducible] noncomputable def ec70722_3156_1_486 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_481

@[reducible] noncomputable def ec70722_3156_1_487 :
    Nat :=
  ec70722_3156_1_1 ec70722_3156_1_479

@[reducible] noncomputable def ec70722_3156_1_488 :
    Nat :=
  Nat.add ec70722_3156_1_318 ec70722_3156_1_346

@[reducible] noncomputable def ec70722_3156_1_489 :
    Nat :=
  Nat.add ec70722_3156_1_323 ec70722_3156_1_347

@[reducible] noncomputable def ec70722_3156_1_490 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_45 ec70722_3156_1_364 (ec70722_3156_1_259 p)

@[reducible] noncomputable def ec70722_3156_1_491 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_44 ec70722_3156_1_364 (ec70722_3156_1_246 p)

@[reducible] noncomputable def ec70722_3156_1_492 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec70722_3156_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_72 ec70722_3156_1_364 (ec70722_3156_1_245 p)

@[reducible] noncomputable def ec70722_3156_1_493 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_43) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_43 ec70722_3156_1_364 (ec70722_3156_1_250 p)

@[reducible] noncomputable def ec70722_3156_1_494 :
    Nat :=
  Nat.add ec70722_3156_1_267 ec70722_3156_1_393

@[reducible] noncomputable def ec70722_3156_1_495 :
    Nat :=
  Nat.add ec70722_3156_1_270 ec70722_3156_1_392

@[reducible] noncomputable def ec70722_3156_1_496 :
    Nat :=
  ec70722_3156_1_3 ec70722_3156_1_489

@[reducible] noncomputable def ec70722_3156_1_498 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8959)) ec70722_3156_1_488

@[reducible] noncomputable def ec70722_3156_1_499 :
    Nat :=
  Nat.add ec70722_3156_1_350 ec70722_3156_1_352

@[reducible] noncomputable def ec70722_3156_1_500 :
    Nat :=
  Nat.add ec70722_3156_1_328 ec70722_3156_1_371

@[reducible] noncomputable def ec70722_3156_1_501 :
    Nat :=
  ec70722_3156_1_1 ec70722_3156_1_494

@[reducible] noncomputable def ec70722_3156_1_502 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_495

@[reducible] noncomputable def ec70722_3156_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70722_3156_1_99 ec70722_3156_1_483

@[reducible] noncomputable def ec70722_3156_1_504 :
    Nat :=
  ec70722_3156_1_7 ec70722_3156_1_500

@[reducible] noncomputable def ec70722_3156_1_509 :
    Nat :=
  Nat.add ec70722_3156_1_341 ec70722_3156_1_387

@[reducible] noncomputable def ec70722_3156_1_512 :
    Nat :=
  Nat.add ec70722_3156_1_337 ec70722_3156_1_381

@[reducible] noncomputable def ec70722_3156_1_513 :
    Nat :=
  Nat.add ec70722_3156_1_279 ec70722_3156_1_420

@[reducible] noncomputable def ec70722_3156_1_514 :
    Nat :=
  Nat.add ec70722_3156_1_359 ec70722_3156_1_362

@[reducible] noncomputable def ec70722_3156_1_515 :
    Nat :=
  Nat.add ec70722_3156_1_363 ec70722_3156_1_357

@[reducible] noncomputable def ec70722_3156_1_516 :
    Nat :=
  Nat.add ec70722_3156_1_370 ec70722_3156_1_348

@[reducible] noncomputable def ec70722_3156_1_521 :
    Nat :=
  Nat.add ec70722_3156_1_252 ec70722_3156_1_431

@[reducible] noncomputable def ec70722_3156_1_522 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_99 (ec70722_3156_1_492 p)

@[reducible] noncomputable def ec70722_3156_1_524 :
    Nat :=
  ec70722_3156_1_7 ec70722_3156_1_509

@[reducible] noncomputable def ec70722_3156_1_526 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_516

@[reducible] noncomputable def ec70722_3156_1_527 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34)) ec70722_3156_1_512

@[reducible] noncomputable def ec70722_3156_1_529 :
    Nat :=
  ec70722_3156_1_16 ec70722_3156_1_513

@[reducible] noncomputable def ec70722_3156_1_530 :
    Nat :=
  Nat.add ec70722_3156_1_389 ec70722_3156_1_355

@[reducible] noncomputable def ec70722_3156_1_531 :
    Nat :=
  Nat.add ec70722_3156_1_405 ec70722_3156_1_333

@[reducible] noncomputable def ec70722_3156_1_532 :
    Nat :=
  Nat.add ec70722_3156_1_384 ec70722_3156_1_361

@[reducible] noncomputable def ec70722_3156_1_533 :
    Nat :=
  ec70722_3156_1_16 ec70722_3156_1_521

@[reducible] noncomputable def ec70722_3156_1_534 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70722_3156_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) ec70722_3156_1_64 (ec70722_3156_1_229 p) ec70722_3156_1_425

@[reducible] noncomputable def ec70722_3156_1_535 :
    Nat :=
  ec70722_3156_1_1 ec70722_3156_1_532

@[reducible] noncomputable def ec70722_3156_1_536 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_530

@[reducible] noncomputable def ec70722_3156_1_537 :
    Nat :=
  Nat.add ec70722_3156_1_382 ec70722_3156_1_386

@[reducible] noncomputable def ec70722_3156_1_538 :
    Nat :=
  Nat.add ec70722_3156_1_336 ec70722_3156_1_428

@[reducible] noncomputable def ec70722_3156_1_539 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_537

@[reducible] noncomputable def ec70722_3156_1_540 :
    Nat :=
  Nat.add ec70722_3156_1_406 ec70722_3156_1_379

@[reducible] noncomputable def ec70722_3156_1_541 :
    Nat :=
  Nat.add ec70722_3156_1_408 ec70722_3156_1_388

@[reducible] noncomputable def ec70722_3156_1_542 :
    Nat :=
  Nat.add ec70722_3156_1_312 ec70722_3156_1_460

@[reducible] noncomputable def ec70722_3156_1_543 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_540

@[reducible] noncomputable def ec70722_3156_1_544 :
    Nat :=
  ec70722_3156_1_21 ec70722_3156_1_541

@[reducible] noncomputable def ec70722_3156_1_545 :
    Nat :=
  Nat.add ec70722_3156_1_407 ec70722_3156_1_410

@[reducible] noncomputable def ec70722_3156_1_546 :
    Nat :=
  Nat.add ec70722_3156_1_409 ec70722_3156_1_411

@[reducible] noncomputable def ec70722_3156_1_549 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)

@[reducible] noncomputable def ec70722_3156_1_552 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_545

@[reducible] noncomputable def ec70722_3156_1_556 :
    Nat :=
  ec70722_3156_1_21 ec70722_3156_1_546

@[reducible] noncomputable def ec70722_3156_1_558 :
    Nat :=
  Nat.add ec70722_3156_1_332 ec70722_3156_1_478

@[reducible] noncomputable def ec70722_3156_1_559 :
    Nat :=
  Nat.add ec70722_3156_1_329 ec70722_3156_1_477

@[reducible] noncomputable def ec70722_3156_1_560 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_61 ec70722_3156_1_235 (ec70722_3156_1_493 p)

@[reducible] noncomputable def ec70722_3156_1_561 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_69 ec70722_3156_1_235 (ec70722_3156_1_490 p)

@[reducible] noncomputable def ec70722_3156_1_562 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_73 ec70722_3156_1_235 (ec70722_3156_1_491 p)

@[reducible] noncomputable def ec70722_3156_1_563 :
    Nat :=
  Nat.add ec70722_3156_1_499 ec70722_3156_1_321

@[reducible] noncomputable def ec70722_3156_1_564 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_563

@[reducible] noncomputable def ec70722_3156_1_566 :
    Nat :=
  Nat.add ec70722_3156_1_514 ec70722_3156_1_339

@[reducible] noncomputable def ec70722_3156_1_567 :
    Nat :=
  Nat.add ec70722_3156_1_515 ec70722_3156_1_335

@[reducible] noncomputable def ec70722_3156_1_568 :
    Nat :=
  Nat.add ec70722_3156_1_442 ec70722_3156_1_427

@[reducible] noncomputable def ec70722_3156_1_569 :
    Nat :=
  ec70722_3156_1_1 ec70722_3156_1_567

@[reducible] noncomputable def ec70722_3156_1_570 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_566

@[reducible] noncomputable def ec70722_3156_1_571 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_102 ec70722_3156_1_24 (ec70722_3156_1_560 p)

@[reducible] noncomputable def ec70722_3156_1_572 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_98 ec70722_3156_1_24 (ec70722_3156_1_562 p)

@[reducible] noncomputable def ec70722_3156_1_573 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_109 ec70722_3156_1_24 (ec70722_3156_1_561 p)

@[reducible] noncomputable def ec70722_3156_1_574 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) ec70722_3156_1_65 (ec70722_3156_1_467 p) (ec70722_3156_1_414 p)

@[reducible] noncomputable def ec70722_3156_1_576 :
    Nat :=
  Nat.add ec70722_3156_1_432 ec70722_3156_1_484

@[reducible] noncomputable def ec70722_3156_1_577 :
    Nat :=
  Nat.add ec70722_3156_1_380 ec70722_3156_1_531

@[reducible] noncomputable def ec70722_3156_1_578 :
    Nat :=
  ec70722_3156_1_6 ec70722_3156_1_577

@[reducible] noncomputable def ec70722_3156_1_579 :
    Nat :=
  Nat.add ec70722_3156_1_415 ec70722_3156_1_533

@[reducible] noncomputable def ec70722_3156_1_580 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_134 ec70722_3156_1_26 (ec70722_3156_1_571 p)

@[reducible] noncomputable def ec70722_3156_1_581 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_125 ec70722_3156_1_26 (ec70722_3156_1_572 p)

@[reducible] noncomputable def ec70722_3156_1_582 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_143 ec70722_3156_1_26 (ec70722_3156_1_573 p)

@[reducible] noncomputable def ec70722_3156_1_583 :
    Nat :=
  Nat.add ec70722_3156_1_529 ec70722_3156_1_426

@[reducible] noncomputable def ec70722_3156_1_584 :
    Nat :=
  Nat.add ec70722_3156_1_459 ec70722_3156_1_501

@[reducible] noncomputable def ec70722_3156_1_585 :
    Nat :=
  Nat.add ec70722_3156_1_466 ec70722_3156_1_502

@[reducible] noncomputable def ec70722_3156_1_586 :
    Nat :=
  Nat.add ec70722_3156_1_485 ec70722_3156_1_526

@[reducible] noncomputable def ec70722_3156_1_587 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_173) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_173 ec70722_3156_1_23 (ec70722_3156_1_580 p)

@[reducible] noncomputable def ec70722_3156_1_588 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_161 ec70722_3156_1_23 (ec70722_3156_1_582 p)

@[reducible] noncomputable def ec70722_3156_1_589 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_162 ec70722_3156_1_23 (ec70722_3156_1_581 p)

@[reducible] noncomputable def ec70722_3156_1_591 :
    Nat :=
  Nat.add ec70722_3156_1_241 ec70722_3156_1_579

@[reducible] noncomputable def ec70722_3156_1_592 :
    Nat :=
  Nat.add ec70722_3156_1_498 ec70722_3156_1_535

@[reducible] noncomputable def ec70722_3156_1_593 :
    Nat :=
  Nat.add ec70722_3156_1_496 ec70722_3156_1_536

@[reducible] noncomputable def ec70722_3156_1_594 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) ec70722_3156_1_94 (ec70722_3156_1_320 p) (ec70722_3156_1_574 p)

@[reducible] noncomputable def ec70722_3156_1_597 :
    Nat :=
  Nat.add ec70722_3156_1_556 ec70722_3156_1_486

@[reducible] noncomputable def ec70722_3156_1_598 :
    Nat :=
  Nat.add ec70722_3156_1_552 ec70722_3156_1_487

@[reducible] noncomputable def ec70722_3156_1_601 :
    Nat :=
  Nat.add ec70722_3156_1_476 ec70722_3156_1_564

@[reducible] noncomputable def ec70722_3156_1_602 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_193 ec70722_3156_1_27 (ec70722_3156_1_589 p)

@[reducible] noncomputable def ec70722_3156_1_603 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_186 ec70722_3156_1_27 (ec70722_3156_1_587 p)

@[reducible] noncomputable def ec70722_3156_1_604 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_187 ec70722_3156_1_27 (ec70722_3156_1_588 p)

@[reducible] noncomputable def ec70722_3156_1_606 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) ec70722_3156_1_123 (ec70722_3156_1_240 p) (ec70722_3156_1_594 p)

@[reducible] noncomputable def ec70722_3156_1_607 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_206) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_206 (ec70722_3156_1_28 p) (ec70722_3156_1_602 p)

@[reducible] noncomputable def ec70722_3156_1_608 :
    Nat :=
  Nat.add ec70722_3156_1_504 ec70722_3156_1_576

@[reducible] noncomputable def ec70722_3156_1_609 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_208 (ec70722_3156_1_237 p) (ec70722_3156_1_604 p)

@[reducible] noncomputable def ec70722_3156_1_610 :
    Nat :=
  Nat.add ec70722_3156_1_527 ec70722_3156_1_584

@[reducible] noncomputable def ec70722_3156_1_611 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_204 (ec70722_3156_1_237 p) (ec70722_3156_1_603 p)

@[reducible] noncomputable def ec70722_3156_1_612 :
    Nat :=
  Nat.add ec70722_3156_1_524 ec70722_3156_1_585

@[reducible] noncomputable def ec70722_3156_1_614 :
    Nat :=
  Nat.add ec70722_3156_1_578 ec70722_3156_1_559

@[reducible] noncomputable def ec70722_3156_1_616 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) ec70722_3156_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) ec70722_3156_1_160 (ec70722_3156_1_221 p) (ec70722_3156_1_606 p)

@[reducible] noncomputable def ec70722_3156_1_617 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_215 (ec70722_3156_1_28 p) (ec70722_3156_1_609 p)

@[reducible] noncomputable def ec70722_3156_1_618 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) ec70722_3156_1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) ec70722_3156_1_220 (ec70722_3156_1_229 p) (ec70722_3156_1_607 p)

@[reducible] noncomputable def ec70722_3156_1_620 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_217 (ec70722_3156_1_28 p) (ec70722_3156_1_611 p)

@[reducible] noncomputable def ec70722_3156_1_622 :
    Nat :=
  Nat.add ec70722_3156_1_583 ec70722_3156_1_568

@[reducible] noncomputable def ec70722_3156_1_627 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)

@[reducible] noncomputable def ec70722_3156_1_634 :
    Nat :=
  Nat.add ec70722_3156_1_544 ec70722_3156_1_597

@[reducible] noncomputable def ec70722_3156_1_636 :
    Nat :=
  Nat.add ec70722_3156_1_543 ec70722_3156_1_598

@[reducible] noncomputable def ec70722_3156_1_637 :
    Nat :=
  Nat.add ec70722_3156_1_539 ec70722_3156_1_601

@[reducible] noncomputable def ec70722_3156_1_639 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)

@[reducible] noncomputable def ec70722_3156_1_648 :
    Nat :=
  Nat.add ec70722_3156_1_569 ec70722_3156_1_592

@[reducible] noncomputable def ec70722_3156_1_650 :
    Nat :=
  Nat.add ec70722_3156_1_570 ec70722_3156_1_593

@[reducible] noncomputable def ec70722_3156_1_651 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) ec70722_3156_1_233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) ec70722_3156_1_233 (ec70722_3156_1_229 p) (ec70722_3156_1_620 p)

@[reducible] noncomputable def ec70722_3156_1_652 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) ec70722_3156_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) ec70722_3156_1_238 (ec70722_3156_1_254 p) (ec70722_3156_1_617 p)

@[reducible] noncomputable def ec70722_3156_1_655 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)

@[reducible] noncomputable def ec70722_3156_1_665 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)

@[reducible] noncomputable def ec70722_3156_1_678 :
    Nat :=
  Nat.add ec70722_3156_1_586 ec70722_3156_1_608

@[reducible] noncomputable def ec70722_3156_1_679 :
    Nat :=
  Nat.add ec70722_3156_1_542 ec70722_3156_1_637

@[reducible] noncomputable def ec70722_3156_1_680 :
    Nat :=
  Nat.add ec70722_3156_1_558 ec70722_3156_1_634

@[reducible] noncomputable def ec70722_3156_1_683 :
    Nat :=
  Nat.add ec70722_3156_1_614 ec70722_3156_1_636

@[reducible] noncomputable def ec70722_3156_1_684 :
    Nat :=
  Nat.add ec70722_3156_1_650 ec70722_3156_1_612

@[reducible] noncomputable def ec70722_3156_1_685 :
    Nat :=
  Nat.add ec70722_3156_1_648 ec70722_3156_1_610

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A

local notation "moveCost(" t ")" => labelCost (cost m ν t) (p.q * p.X ^ 600)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_19 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_15 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_7

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_14

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_5296_1_5

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_28 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_2 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_10

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_5296_1_11

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_33 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_2 (OAI.NumberTheory.ABC.Effective.Params.q p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_3

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_15 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_5296_1_22

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_5296_1_21

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_27

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_27

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_43 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 600) (ec70722_5296_1_19 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_5296_1_22

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_45 :
    Nat :=
  ec70722_5296_1_42 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_28 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_48 :
    Nat :=
  ec70722_5296_1_41 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_23

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_29

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_24

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_5296_1_30

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_34

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_55 :
    Nat :=
  Nat.add ec70722_5296_1_35 (nat_lit 0)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_26

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_53 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_52

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_52

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_54

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_63 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_48

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_50

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_56

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_66 :
    Nat :=
  ec70722_5296_1_41 ec70722_5296_1_5

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_67 :
    Nat :=
  ec70722_5296_1_60 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_51

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_69 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_5296_1_45

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_64

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_72 :
    Nat :=
  ec70722_5296_1_60 ec70722_5296_1_11

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 848944))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_5296_1_39 ec70722_5296_1_20

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_65

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_77 :
    Nat :=
  ec70722_5296_1_61 ec70722_5296_1_11

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_68

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_62

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1176496))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_81 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_5296_1_63

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_79

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_78

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_79

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_78

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_93 :
    Nat :=
  ec70722_5296_1_60 ec70722_5296_1_30

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_94 :
    Nat :=
  ec70722_5296_1_86 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_95 :
    Nat :=
  ec70722_5296_1_83 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_96 :
    Nat :=
  ec70722_5296_1_88 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_71

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_76

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_99 :
    Nat :=
  ec70722_5296_1_82 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_100 :
    Nat :=
  ec70722_5296_1_61 ec70722_5296_1_30

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_101 :
    Nat :=
  Nat.add ec70722_5296_1_77 (nat_lit 0)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_103 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_85 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_97

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_105 :
    Nat :=
  ec70722_5296_1_88 ec70722_5296_1_7

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_106 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_94

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_107 :
    Nat :=
  ec70722_5296_1_86 ec70722_5296_1_3

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_108 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_93

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_109 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_5296_1_96

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_110 :
    Nat :=
  ec70722_5296_1_83 ec70722_5296_1_7

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_111 :
    Nat :=
  ec70722_5296_1_82 ec70722_5296_1_3

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_98

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_113 :
    Nat :=
  ec70722_5296_1_82 ec70722_5296_1_34

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_114 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_107

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_115 :
    Nat :=
  ec70722_5296_1_88 ec70722_5296_1_24

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_104

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_117 :
    Nat :=
  ec70722_5296_1_83 ec70722_5296_1_24

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_118 :
    Nat :=
  ec70722_5296_1_86 ec70722_5296_1_34

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_112

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_120 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_103 p ec70722_5296_1_36

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_121 :
    Nat :=
  ec70722_5296_1_86 ec70722_5296_1_54

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_119

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_123 :
    Nat :=
  Nat.add ec70722_5296_1_69 ec70722_5296_1_66

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_124 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_103 p ec70722_5296_1_25

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_116

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_128 :
    Nat :=
  ec70722_5296_1_88 ec70722_5296_1_51

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_129 :
    Nat :=
  ec70722_5296_1_82 ec70722_5296_1_54

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_130 :
    Nat :=
  ec70722_5296_1_83 ec70722_5296_1_51

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_131 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_103 p ec70722_5296_1_32

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_132 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_133 :
    Nat :=
  ec70722_5296_1_83 ec70722_5296_1_68

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_134 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_124 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_122

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_137 :
    Nat :=
  ec70722_5296_1_86 ec70722_5296_1_62

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_125

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_139 :
    Nat :=
  Nat.add ec70722_5296_1_67 ec70722_5296_1_72

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_140 :
    Nat :=
  ec70722_5296_1_88 ec70722_5296_1_68

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_141 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_131 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_5296_1_136

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_138

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_5296_1_136

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_135

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_5296_1_136

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_143

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_145

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_148

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_147

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_156 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_58 p (ec70722_5296_1_141 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_152

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_153

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_159

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_159

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_161

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_161

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_166 :
    Nat :=
  ec70722_5296_1_165 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_167 :
    Nat :=
  ec70722_5296_1_163 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_168 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_87 p (ec70722_5296_1_124 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_169 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_87 p (ec70722_5296_1_131 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_170 :
    Nat :=
  Nat.add ec70722_5296_1_109 ec70722_5296_1_110

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_171 :
    Nat :=
  ec70722_5296_1_162 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_172 :
    Nat :=
  ec70722_5296_1_164 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_173 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_87 p (ec70722_5296_1_120 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_175 :
    Nat :=
  Nat.add ec70722_5296_1_95 ec70722_5296_1_130

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_176 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_173 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_177 :
    Nat :=
  Nat.add ec70722_5296_1_99 ec70722_5296_1_129

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_178 :
    Nat :=
  Nat.add ec70722_5296_1_105 ec70722_5296_1_117

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_179 :
    Nat :=
  Nat.add ec70722_5296_1_111 ec70722_5296_1_118

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_180 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_14

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_181 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_10

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_182 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_10

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_183 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_168 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_184 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_172

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_185 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_169 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_186 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5296_1_171

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_187 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_5296_1_173 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_188 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_14

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_189 :
    Nat :=
  Nat.mul (nat_lit 2) ec70722_5296_1_188

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_190 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_26

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_191 :
    Nat :=
  Nat.add ec70722_5296_1_100 ec70722_5296_1_139

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_192 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_5296_1_181

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_193 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_5296_1_180

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_194 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_26

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_195 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_5296_1_182

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_196 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_29

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_197 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_198 :
    Nat :=
  ec70722_5296_1_9 ec70722_5296_1_178

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_199 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_200 :
    Nat :=
  ec70722_5296_1_8 ec70722_5296_1_184

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_202 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_203 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_204 :
    Nat :=
  ec70722_5296_1_4 ec70722_5296_1_186

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_10 ec70722_5296_1_136 ec70722_5296_1_73

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_206 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_56

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_207 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_56

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_208 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_50

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_209 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_50

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_14 ec70722_5296_1_136 ec70722_5296_1_80

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_5296_1_201

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_212 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_65

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_213 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_64

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_214 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_64

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_215 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_65

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_217 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_76

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_218 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_76

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_219 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_71

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_220 :
    Nat :=
  Nat.add ec70722_5296_1_121 ec70722_5296_1_137

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_221 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec70722_5296_1_15 (ec70722_5296_1_199 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_222 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_71

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_223 :
    Nat :=
  Nat.add ec70722_5296_1_130 ec70722_5296_1_133

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_224 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_98

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_225 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_98

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_226 :
    Nat :=
  Nat.mul (nat_lit 600) ec70722_5296_1_218

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_227 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_97

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_228 :
    Nat :=
  Nat.mul (nat_lit 600) ec70722_5296_1_222

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_229 :
    Nat :=
  Nat.mul (nat_lit 200) ec70722_5296_1_217

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_230 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_97

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_231 :
    Nat :=
  Nat.mul (nat_lit 570) ec70722_5296_1_219

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_232 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_112

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_233 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_112

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_234 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_104

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_235 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_104

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_236 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_119

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_237 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_116

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_238 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_116

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_239 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_119

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_240 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_122

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_241 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_125

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_242 :
    Nat :=
  Nat.add ec70722_5296_1_106 ec70722_5296_1_179

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_243 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_122

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_244 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_125

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_245 :
    Nat :=
  Nat.add ec70722_5296_1_108 ec70722_5296_1_191

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_246 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_135

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_247 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_138

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_248 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_138

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_249 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_135

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_5296_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_5296_1_5 ec70722_5296_1_201 ec70722_5296_1_75

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_251 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_143

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_252 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_145

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_253 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_143

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_254 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_145

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_255 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_147

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_256 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_5296_1_254

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_257 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_147

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_258 :
    Nat :=
  Nat.add ec70722_5296_1_140 ec70722_5296_1_175

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_259 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_5296_1_253

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_260 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_148

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_261 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_148

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_262 :
    Nat :=
  Nat.add ec70722_5296_1_177 ec70722_5296_1_137

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_263 :
    Nat :=
  ec70722_5296_1_162 ec70722_5296_1_152

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_264 :
    Nat :=
  ec70722_5296_1_165 ec70722_5296_1_153

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_265 :
    Nat :=
  ec70722_5296_1_164 ec70722_5296_1_153

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_266 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_176 p) ec70722_5296_1_144

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_267 :
    Nat :=
  ec70722_5296_1_163 ec70722_5296_1_152

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_268 :
    Nat :=
  ec70722_5296_1_9 ec70722_5296_1_258

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_269 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_5296_1_265

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_271 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_5296_1_264

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_274 :
    Nat :=
  Nat.add ec70722_5296_1_115 ec70722_5296_1_223

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_275 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_5296_1_267

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_277 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_5296_1_263

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_278 :
    Nat :=
  Nat.add ec70722_5296_1_113 ec70722_5296_1_220

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_279 :
    Nat :=
  ec70722_5296_1_9 ec70722_5296_1_274

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_281 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_173 p) (ec70722_5296_1_168 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_282 :
    Nat :=
  Nat.add ec70722_5296_1_166 ec70722_5296_1_181

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_283 :
    Nat :=
  Nat.add ec70722_5296_1_167 ec70722_5296_1_188

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_284 :
    Nat :=
  ec70722_5296_1_8 ec70722_5296_1_282

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_285 :
    Nat :=
  ec70722_5296_1_4 ec70722_5296_1_283

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_286 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_46 (ec70722_5296_1_173 p) (ec70722_5296_1_168 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_288 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_5296_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70722_5296_1_11 (ec70722_5296_1_168 p) (ec70722_5296_1_202 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_289 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec70722_5296_1_7 (ec70722_5296_1_169 p) (ec70722_5296_1_197 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_290 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70722_5296_1_3 (ec70722_5296_1_169 p) (ec70722_5296_1_203 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_291 :
    Nat :=
  Nat.add ec70722_5296_1_262 ec70722_5296_1_114

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_292 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_29 (ec70722_5296_1_185 p) ec70722_5296_1_205

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_293 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_26 (ec70722_5296_1_185 p) ec70722_5296_1_210

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_294 :
    Nat :=
  Nat.add ec70722_5296_1_208 ec70722_5296_1_214

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_295 :
    Nat :=
  Nat.add ec70722_5296_1_207 ec70722_5296_1_212

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_296 :
    Nat :=
  Nat.add ec70722_5296_1_225 ec70722_5296_1_189

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_297 :
    Nat :=
  Nat.add ec70722_5296_1_209 ec70722_5296_1_235

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_298 :
    Nat :=
  Nat.add ec70722_5296_1_206 ec70722_5296_1_233

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_299 :
    Nat :=
  Nat.add ec70722_5296_1_228 ec70722_5296_1_213

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_300 :
    Nat :=
  Nat.add ec70722_5296_1_226 ec70722_5296_1_215

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_301 :
    Nat :=
  ec70722_5296_1_6 ec70722_5296_1_300

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_302 :
    Nat :=
  ec70722_5296_1_13 ec70722_5296_1_299

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_303 :
    Nat :=
  Nat.add ec70722_5296_1_182 ec70722_5296_1_251

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_304 :
    Nat :=
  Nat.add ec70722_5296_1_180 ec70722_5296_1_252

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_305 :
    Nat :=
  Nat.add ec70722_5296_1_234 ec70722_5296_1_231

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_306 :
    Nat :=
  Nat.add ec70722_5296_1_232 ec70722_5296_1_229

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_307 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31999)) ec70722_5296_1_304

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_308 :
    Nat :=
  Nat.add ec70722_5296_1_268 ec70722_5296_1_170

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_309 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19199)) ec70722_5296_1_303

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_310 :
    Nat :=
  Nat.add ec70722_5296_1_240 ec70722_5296_1_217

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_311 :
    Nat :=
  Nat.add ec70722_5296_1_241 ec70722_5296_1_219

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_312 :
    Nat :=
  ec70722_5296_1_6 ec70722_5296_1_306

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_313 :
    Nat :=
  ec70722_5296_1_13 ec70722_5296_1_305

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_314 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_50 (ec70722_5296_1_53 p) (ec70722_5296_1_292 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_315 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_56 (ec70722_5296_1_53 p) (ec70722_5296_1_293 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_316 :
    Nat :=
  ec70722_5296_1_0 ec70722_5296_1_310

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_317 :
    Nat :=
  ec70722_5296_1_12 ec70722_5296_1_311

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_318 :
    Nat :=
  Nat.add ec70722_5296_1_195 ec70722_5296_1_269

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_319 :
    Nat :=
  Nat.add ec70722_5296_1_193 ec70722_5296_1_277

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_320 :
    Nat :=
  Nat.add ec70722_5296_1_236 ec70722_5296_1_243

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_321 :
    Nat :=
  Nat.add ec70722_5296_1_237 ec70722_5296_1_244

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_322 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 124)) ec70722_5296_1_319

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec70722_5296_1_318

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_324 :
    Nat :=
  Nat.add ec70722_5296_1_248 ec70722_5296_1_238

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_325 :
    Nat :=
  Nat.add ec70722_5296_1_198 ec70722_5296_1_279

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_326 :
    Nat :=
  Nat.add ec70722_5296_1_246 ec70722_5296_1_239

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_327 :
    Nat :=
  ec70722_5296_1_12 ec70722_5296_1_321

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_328 :
    Nat :=
  ec70722_5296_1_0 ec70722_5296_1_320

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_329 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_168 p) (ec70722_5296_1_286 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_331 :
    Nat :=
  ec70722_5296_1_12 ec70722_5296_1_324

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_332 :
    Nat :=
  ec70722_5296_1_0 ec70722_5296_1_326

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_333 :
    Nat :=
  Nat.add ec70722_5296_1_204 ec70722_5296_1_285

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_334 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_46 (ec70722_5296_1_168 p) (ec70722_5296_1_286 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_335 :
    Nat :=
  Nat.add ec70722_5296_1_259 ec70722_5296_1_255

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_336 :
    Nat :=
  Nat.add ec70722_5296_1_256 ec70722_5296_1_260

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_337 :
    Nat :=
  Nat.add ec70722_5296_1_294 ec70722_5296_1_196

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_338 :
    Nat :=
  Nat.add ec70722_5296_1_295 ec70722_5296_1_190

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_339 :
    Nat :=
  Nat.add ec70722_5296_1_194 ec70722_5296_1_296

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_340 :
    Nat :=
  Nat.add ec70722_5296_1_271 ec70722_5296_1_257

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_341 :
    Nat :=
  Nat.add ec70722_5296_1_275 ec70722_5296_1_261

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_342 :
    Nat :=
  ec70722_5296_1_6 ec70722_5296_1_338

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_343 :
    Nat :=
  ec70722_5296_1_13 ec70722_5296_1_337

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_344 :
    Nat :=
  ec70722_5296_1_6 ec70722_5296_1_339

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_345 :
    Nat :=
  ec70722_5296_1_0 ec70722_5296_1_341

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_346 :
    Nat :=
  ec70722_5296_1_12 ec70722_5296_1_340

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_347 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_64 (ec70722_5296_1_141 p) (ec70722_5296_1_314 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_348 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_65 (ec70722_5296_1_141 p) (ec70722_5296_1_315 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_349 :
    Nat :=
  Nat.add ec70722_5296_1_224 ec70722_5296_1_298

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_350 :
    Nat :=
  Nat.add ec70722_5296_1_227 ec70722_5296_1_297

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_351 :
    Nat :=
  ec70722_5296_1_6 ec70722_5296_1_349

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_352 :
    Nat :=
  ec70722_5296_1_13 ec70722_5296_1_350

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_353 :
    Nat :=
  Nat.add ec70722_5296_1_278 ec70722_5296_1_291

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_354 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_71 (ec70722_5296_1_19 p) (ec70722_5296_1_347 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_76 (ec70722_5296_1_19 p) (ec70722_5296_1_348 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_356 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_5296_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70722_5296_1_30 (ec70722_5296_1_286 p) (ec70722_5296_1_288 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_357 :
    Nat :=
  Nat.add ec70722_5296_1_284 ec70722_5296_1_302

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_358 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_365 :
    Nat :=
  Nat.add ec70722_5296_1_336 ec70722_5296_1_249

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_366 :
    Nat :=
  Nat.add ec70722_5296_1_335 ec70722_5296_1_247

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_367 :
    Nat :=
  ec70722_5296_1_0 ec70722_5296_1_365

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_368 :
    Nat :=
  ec70722_5296_1_12 ec70722_5296_1_366

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_370 :
    Nat :=
  Nat.add ec70722_5296_1_301 ec70722_5296_1_312

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_371 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70722_5296_1_34 (ec70722_5296_1_334 p) (ec70722_5296_1_290 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_372 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec70722_5296_1_24 (ec70722_5296_1_334 p) (ec70722_5296_1_289 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_373 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_98 (ec70722_5296_1_183 p) (ec70722_5296_1_355 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_374 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_97 (ec70722_5296_1_176 p) (ec70722_5296_1_354 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_375 :
    Nat :=
  Nat.add ec70722_5296_1_200 ec70722_5296_1_357

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_376 :
    Nat :=
  Nat.add ec70722_5296_1_328 ec70722_5296_1_316

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_377 :
    Nat :=
  Nat.add ec70722_5296_1_327 ec70722_5296_1_317

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_378 :
    Nat :=
  Nat.add ec70722_5296_1_346 ec70722_5296_1_323

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_379 :
    Nat :=
  Nat.add ec70722_5296_1_345 ec70722_5296_1_322

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_380 :
    Nat :=
  Nat.add ec70722_5296_1_344 ec70722_5296_1_333

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_381 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec70722_5296_1_51 (ec70722_5296_1_168 p) (ec70722_5296_1_372 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_382 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70722_5296_1_54 (ec70722_5296_1_168 p) (ec70722_5296_1_371 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_383 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_104 (ec70722_5296_1_132 p) (ec70722_5296_1_374 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_384 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_112 (ec70722_5296_1_134 p) (ec70722_5296_1_373 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_385 :
    Nat :=
  Nat.add ec70722_5296_1_351 ec70722_5296_1_342

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_386 :
    Nat :=
  Nat.add ec70722_5296_1_343 ec70722_5296_1_352

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_387 :
    Nat :=
  Nat.add ec70722_5296_1_332 ec70722_5296_1_367

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_388 :
    Nat :=
  Nat.add ec70722_5296_1_331 ec70722_5296_1_368

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_389 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_116 ec70722_5296_1_211 (ec70722_5296_1_383 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_390 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_119 ec70722_5296_1_211 (ec70722_5296_1_384 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_391 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_5296_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70722_5296_1_62 (ec70722_5296_1_286 p) (ec70722_5296_1_382 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_392 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70722_5296_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec70722_5296_1_68 (ec70722_5296_1_286 p) (ec70722_5296_1_381 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_393 :
    Nat :=
  Nat.add ec70722_5296_1_309 ec70722_5296_1_378

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_394 :
    Nat :=
  Nat.add ec70722_5296_1_307 ec70722_5296_1_379

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_395 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_125 (ec70722_5296_1_47 p) (ec70722_5296_1_389 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_396 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_122 (ec70722_5296_1_47 p) (ec70722_5296_1_390 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_397 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_405 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_416 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_135 ec70722_5296_1_18 (ec70722_5296_1_396 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_417 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_138 ec70722_5296_1_18 (ec70722_5296_1_395 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_418 :
    Nat :=
  Nat.add ec70722_5296_1_313 ec70722_5296_1_388

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_419 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_143 ec70722_5296_1_21 (ec70722_5296_1_417 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_420 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_145 ec70722_5296_1_21 (ec70722_5296_1_416 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_421 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_147 ec70722_5296_1_20 (ec70722_5296_1_419 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_422 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_148 ec70722_5296_1_20 (ec70722_5296_1_420 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_423 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) ec70722_5296_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) ec70722_5296_1_152 ec70722_5296_1_22 (ec70722_5296_1_422 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_424 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) ec70722_5296_1_153) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) ec70722_5296_1_153 ec70722_5296_1_22 (ec70722_5296_1_421 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_425 :
    Nat :=
  Nat.add ec70722_5296_1_376 ec70722_5296_1_385

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_426 :
    Nat :=
  Nat.add ec70722_5296_1_377 ec70722_5296_1_386

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_427 :
    Nat :=
  Nat.add ec70722_5296_1_370 ec70722_5296_1_387

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_432 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_438 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_457 :
    Nat :=
  Nat.add ec70722_5296_1_375 ec70722_5296_1_418

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_458 :
    Nat :=
  Nat.add ec70722_5296_1_380 ec70722_5296_1_427

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_460 :
    Nat :=
  Nat.add ec70722_5296_1_393 ec70722_5296_1_426

omit str fit A in
@[reducible] noncomputable def ec70722_5296_1_461 :
    Nat :=
  Nat.add ec70722_5296_1_394 ec70722_5296_1_425

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_8 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_0

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_4

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_17 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_5 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_5424_1_2

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_5424_1_9

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_19

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_19

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_25 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5424_1_17 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_26 :
    Nat :=
  ec70722_5424_1_24 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_14

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_29 :
    Nat :=
  ec70722_5424_1_22 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_15

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_30

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_28

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_33 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5424_1_26

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_34 :
    Nat :=
  ec70722_5424_1_24 ec70722_5424_1_2

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_35 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_5424_1_29

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_5424_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_32

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_38 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) (nat_lit 1) ec70722_5424_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 245008))

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_31

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_39

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_39

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_42 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_5424_1_33

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_45 :
    Nat :=
  ec70722_5424_1_41 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_46 :
    Nat :=
  ec70722_5424_1_40 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_37

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_49 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_43 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_51 :
    Nat :=
  ec70722_5424_1_40 ec70722_5424_1_4

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_47

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_53 :
    Nat :=
  ec70722_5424_1_41 ec70722_5424_1_4

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_52

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_55 :
    Nat :=
  ec70722_5424_1_40 ec70722_5424_1_15

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_49 p ec70722_5424_1_18

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_59 :
    Nat :=
  Nat.add ec70722_5424_1_35 ec70722_5424_1_34

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_60 :
    Nat :=
  ec70722_5424_1_41 ec70722_5424_1_30

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_61 :
    Nat :=
  ec70722_5424_1_40 ec70722_5424_1_30

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_54

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_63 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_49 p ec70722_5424_1_20

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5424_1_63 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_62

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_67 :
    Nat :=
  ec70722_5424_1_40 ec70722_5424_1_31

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_68 :
    Nat :=
  ec70722_5424_1_41 ec70722_5424_1_31

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5424_1_57 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_6 (ec70722_5424_1_57 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_72 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_6 (ec70722_5424_1_63 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_5424_1_70

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_66

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5424_1_71 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_76 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5424_1_72 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_74

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_77

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_78

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_78

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_82 :
    Nat :=
  ec70722_5424_1_80 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_83 :
    Nat :=
  Nat.add ec70722_5424_1_46 ec70722_5424_1_53

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_84 :
    Nat :=
  ec70722_5424_1_79 (nat_lit 1)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_5424_1_84

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_86 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_0

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_87 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_0

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_88 :
    Nat :=
  Nat.add ec70722_5424_1_55 ec70722_5424_1_45

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_89 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_14

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_90 :
    Nat :=
  Nat.mul (nat_lit 1) ec70722_5424_1_86

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_91 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_5424_1_87

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_92 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_14

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_50 (ec70722_5424_1_63 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_94 :
    Nat :=
  ec70722_5424_1_7 ec70722_5424_1_85

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_95 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_50 (ec70722_5424_1_57 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_96 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_28

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_97 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_28

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_98 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_48 (ec70722_5424_1_71 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_48 (ec70722_5424_1_72 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_0 ec70722_5424_1_70 ec70722_5424_1_38

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_102 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_32

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_103 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_32

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_5424_1_100

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_105 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_37

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_106 :
    Nat :=
  Nat.add ec70722_5424_1_60 ec70722_5424_1_60

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_107 :
    Nat :=
  Nat.mul (nat_lit 40) ec70722_5424_1_103

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_108 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_37

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_109 :
    Nat :=
  Nat.mul (nat_lit 50) ec70722_5424_1_102

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec70722_5424_1_98 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_111 :
    Nat :=
  Nat.add ec70722_5424_1_61 ec70722_5424_1_68

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_112 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_47

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_113 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_47

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_114 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_52

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_115 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_52

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec70722_5424_1_111

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_117 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_54

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_118 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_54

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_119 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_62

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_120 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_62

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_121 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_66

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_122 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_66

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_123 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_5424_1_121

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_124 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_74

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_125 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_74

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_5424_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_5424_1_2 ec70722_5424_1_100 ec70722_5424_1_36

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_127 :
    Nat :=
  ec70722_5424_1_80 ec70722_5424_1_77

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_128 :
    Nat :=
  ec70722_5424_1_79 ec70722_5424_1_77

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_129 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_5424_1_127

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_130 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_5424_1_128

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_131 :
    Nat :=
  Nat.add ec70722_5424_1_51 ec70722_5424_1_106

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_136 :
    Nat :=
  Nat.add ec70722_5424_1_83 ec70722_5424_1_88

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_137 :
    Nat :=
  Nat.add ec70722_5424_1_82 ec70722_5424_1_86

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_138 :
    Nat :=
  ec70722_5424_1_7 ec70722_5424_1_137

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_139 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_14 (ec70722_5424_1_75 p) ec70722_5424_1_101

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_140 :
    Nat :=
  Nat.add ec70722_5424_1_96 ec70722_5424_1_89

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_141 :
    Nat :=
  ec70722_5424_1_3 ec70722_5424_1_140

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_142 :
    Nat :=
  Nat.add ec70722_5424_1_108 ec70722_5424_1_90

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_143 :
    Nat :=
  Nat.add ec70722_5424_1_97 ec70722_5424_1_107

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_144 :
    Nat :=
  ec70722_5424_1_3 ec70722_5424_1_143

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_145 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real (@AddCommMagma.toAdd Real (@AddCommSemigroup.toAddCommMagma Real Real.instAddCommSemigroup))) (ec70722_5424_1_93 p) (ec70722_5424_1_93 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_146 :
    Nat :=
  Nat.add ec70722_5424_1_87 ec70722_5424_1_122

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_147 :
    Nat :=
  Nat.add ec70722_5424_1_105 ec70722_5424_1_113

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_148 :
    Nat :=
  Nat.add ec70722_5424_1_109 ec70722_5424_1_112

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_149 :
    Nat :=
  Nat.add ec70722_5424_1_118 ec70722_5424_1_103

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_150 :
    Nat :=
  ec70722_5424_1_3 ec70722_5424_1_147

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_151 :
    Nat :=
  ec70722_5424_1_3 ec70722_5424_1_148

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6399)) ec70722_5424_1_146

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_153 :
    Nat :=
  ec70722_5424_1_1 ec70722_5424_1_149

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_154 :
    Nat :=
  Nat.add ec70722_5424_1_114 ec70722_5424_1_117

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_155 :
    Nat :=
  Nat.add ec70722_5424_1_91 ec70722_5424_1_130

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_156 :
    Nat :=
  Nat.add ec70722_5424_1_119 ec70722_5424_1_115

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_157 :
    Nat :=
  ec70722_5424_1_1 ec70722_5424_1_154

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec70722_5424_1_155

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_159 :
    Nat :=
  ec70722_5424_1_1 ec70722_5424_1_156

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_160 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_28 (ec70722_5424_1_69 p) (ec70722_5424_1_139 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_161 :
    Nat :=
  Nat.add ec70722_5424_1_94 ec70722_5424_1_138

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_162 :
    Nat :=
  Nat.add ec70722_5424_1_131 ec70722_5424_1_116

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_163 :
    Nat :=
  Nat.add ec70722_5424_1_123 ec70722_5424_1_125

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_164 :
    Nat :=
  Nat.add ec70722_5424_1_92 ec70722_5424_1_142

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_165 :
    Nat :=
  Nat.add ec70722_5424_1_129 ec70722_5424_1_124

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_166 :
    Nat :=
  ec70722_5424_1_3 ec70722_5424_1_164

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_167 :
    Nat :=
  ec70722_5424_1_1 ec70722_5424_1_165

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_168 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_32 (ec70722_5424_1_8 p) (ec70722_5424_1_160 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_169 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec70722_5424_1_4 (ec70722_5424_1_145 p) (ec70722_5424_1_110 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_170 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_37 (ec70722_5424_1_76 p) (ec70722_5424_1_168 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_171 :
    Nat :=
  Nat.add ec70722_5424_1_163 ec70722_5424_1_120

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_172 :
    Nat :=
  Nat.add ec70722_5424_1_141 ec70722_5424_1_144

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_173 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_15) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec70722_5424_1_15 (ec70722_5424_1_71 p) (ec70722_5424_1_169 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_174 :
    Nat :=
  ec70722_5424_1_1 ec70722_5424_1_171

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_176 :
    Nat :=
  Nat.add ec70722_5424_1_150 ec70722_5424_1_151

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_177 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_47 (ec70722_5424_1_65 p) (ec70722_5424_1_170 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_178 :
    Nat :=
  Nat.add ec70722_5424_1_158 ec70722_5424_1_161

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_179 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec70722_5424_1_30 (ec70722_5424_1_99 p) (ec70722_5424_1_173 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_180 :
    Nat :=
  Nat.add ec70722_5424_1_153 ec70722_5424_1_166

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_181 :
    Nat :=
  Nat.add ec70722_5424_1_167 ec70722_5424_1_157

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_182 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec70722_5424_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec70722_5424_1_31 (ec70722_5424_1_72 p) (ec70722_5424_1_179 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_183 :
    Nat :=
  Nat.add ec70722_5424_1_174 ec70722_5424_1_152

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_184 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_52 ec70722_5424_1_104 (ec70722_5424_1_177 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_189 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_192 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_54 (ec70722_5424_1_25 p) (ec70722_5424_1_184 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_193 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_62 ec70722_5424_1_10 (ec70722_5424_1_192 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_194 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_66 ec70722_5424_1_9 (ec70722_5424_1_193 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_195 :
    Nat :=
  Nat.add ec70722_5424_1_172 ec70722_5424_1_176

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_196 :
    Nat :=
  Nat.add ec70722_5424_1_159 ec70722_5424_1_183

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_197 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_74 ec70722_5424_1_11 (ec70722_5424_1_194 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_198 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) ec70722_5424_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) ec70722_5424_1_77 ec70722_5424_1_12 (ec70722_5424_1_197 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_199 :
    Nat :=
  Nat.add ec70722_5424_1_181 ec70722_5424_1_180

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_203 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_212 :
    Nat :=
  Nat.add ec70722_5424_1_178 ec70722_5424_1_195

omit str fit A in
@[reducible] noncomputable def ec70722_5424_1_214 :
    Nat :=
  Nat.add ec70722_5424_1_196 ec70722_5424_1_199

omit fit A

omit str in
@[reducible] noncomputable def ec70722_6765_1_1 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true σ

omit str in
@[reducible] noncomputable def ec70722_6765_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_13 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_14 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.H p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_6765_1_4

omit str in
@[reducible] noncomputable def ec70722_6765_1_16 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_7 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_2

omit str in
@[reducible] noncomputable def ec70722_6765_1_20 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_7 (OAI.NumberTheory.ABC.Effective.Params.q p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_6765_1_9

omit str in
@[reducible] noncomputable def ec70722_6765_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_15

omit str in
@[reducible] noncomputable def ec70722_6765_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_15

omit str in
@[reducible] noncomputable def ec70722_6765_1_27 :
    Nat :=
  ec70722_6765_1_26 (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_19

omit str in
@[reducible] noncomputable def ec70722_6765_1_29 :
    Nat :=
  ec70722_6765_1_25 (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_31 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_20 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_32 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_16 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) (nat_lit 1) ec70722_6765_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116662960))

omit str in
@[reducible] noncomputable def ec70722_6765_1_35 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec70722_6765_1_29

omit str in
@[reducible] noncomputable def ec70722_6765_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_28

omit str in
@[reducible] noncomputable def ec70722_6765_1_37 :
    Nat :=
  ec70722_6765_1_26 ec70722_6765_1_4

omit str in
@[reducible] noncomputable def ec70722_6765_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_6765_1_27

omit str in
@[reducible] noncomputable def ec70722_6765_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_36

omit str in
@[reducible] noncomputable def ec70722_6765_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_6765_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit str in
@[reducible] noncomputable def ec70722_6765_1_42 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec70722_6765_1_38

omit str in
@[reducible] noncomputable def ec70722_6765_1_46 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_30 σ (ec70722_6765_1_20 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_39

omit str in
@[reducible] noncomputable def ec70722_6765_1_48 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_41 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_49 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_46 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_47

omit str in
@[reducible] noncomputable def ec70722_6765_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_50

omit str in
@[reducible] noncomputable def ec70722_6765_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_48 p ec70722_6765_1_17

omit str in
@[reducible] noncomputable def ec70722_6765_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_51

omit str in
@[reducible] noncomputable def ec70722_6765_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_48 p ec70722_6765_1_22

omit str in
@[reducible] noncomputable def ec70722_6765_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_41 (OAI.NumberTheory.ABC.Effective.Params.H p) ec70722_6765_1_21

omit str in
@[reducible] noncomputable def ec70722_6765_1_58 :
    Nat :=
  Nat.add ec70722_6765_1_35 ec70722_6765_1_37

omit str in
@[reducible] noncomputable def ec70722_6765_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_2 ec70722_6765_1_23 ec70722_6765_1_34

omit str in
@[reducible] noncomputable def ec70722_6765_1_60 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_57 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_61 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_56 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit str in
@[reducible] noncomputable def ec70722_6765_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_54

omit str in
@[reducible] noncomputable def ec70722_6765_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_53 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_66 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_41 (ec70722_6765_1_16 p) ec70722_6765_1_21

omit str in
@[reducible] noncomputable def ec70722_6765_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Inv.inv Real Real.instInv (ec70722_6765_1_53 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_63

omit str in
@[reducible] noncomputable def ec70722_6765_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_66 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_67 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_68

omit str in
@[reducible] noncomputable def ec70722_6765_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_71

omit str in
@[reducible] noncomputable def ec70722_6765_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_72

omit str in
@[reducible] noncomputable def ec70722_6765_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_73

omit str in
@[reducible] noncomputable def ec70722_6765_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_19 ec70722_6765_1_10 ec70722_6765_1_59

omit str in
@[reducible] noncomputable def ec70722_6765_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_75

omit str in
@[reducible] noncomputable def ec70722_6765_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_77

omit str in
@[reducible] noncomputable def ec70722_6765_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_6765_1_30 ec70722_6765_1_23 (ec70722_6765_1_67 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_79 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_78

omit str in
@[reducible] noncomputable def ec70722_6765_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_6765_1_80

omit str in
@[reducible] noncomputable def ec70722_6765_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_82

omit str in
@[reducible] noncomputable def ec70722_6765_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84

omit str in
@[reducible] noncomputable def ec70722_6765_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84

omit str in
@[reducible] noncomputable def ec70722_6765_1_87 :
    Nat :=
  ec70722_6765_1_86 (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_88 :
    Nat :=
  ec70722_6765_1_85 (nat_lit 1)

omit str in
@[reducible] noncomputable def ec70722_6765_1_89 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_2

omit str in
@[reducible] noncomputable def ec70722_6765_1_90 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_2

omit str in
@[reducible] noncomputable def ec70722_6765_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec70722_6765_1_90

omit str in
@[reducible] noncomputable def ec70722_6765_1_92 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_19

omit str in
@[reducible] noncomputable def ec70722_6765_1_93 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_19

omit str in
@[reducible] noncomputable def ec70722_6765_1_94 :
    Nat :=
  Nat.mul (nat_lit 256) ec70722_6765_1_93

omit str in
@[reducible] noncomputable def ec70722_6765_1_95 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_28

omit str in
@[reducible] noncomputable def ec70722_6765_1_96 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_28

omit str in
@[reducible] noncomputable def ec70722_6765_1_97 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_6765_1_92

omit str in
@[reducible] noncomputable def ec70722_6765_1_98 :
    Nat :=
  ec70722_6765_1_3 ec70722_6765_1_91

omit str in
@[reducible] noncomputable def ec70722_6765_1_99 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_36

omit str in
@[reducible] noncomputable def ec70722_6765_1_100 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_36

omit str in
@[reducible] noncomputable def ec70722_6765_1_101 :
    Nat :=
  Nat.mul (nat_lit 594) ec70722_6765_1_95

omit str in
@[reducible] noncomputable def ec70722_6765_1_102 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_39

omit str in
@[reducible] noncomputable def ec70722_6765_1_103 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_39

omit str in
@[reducible] noncomputable def ec70722_6765_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_6765_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_6765_1_4 ec70722_6765_1_80 ec70722_6765_1_40

omit str in
@[reducible] noncomputable def ec70722_6765_1_105 :
    Nat :=
  Nat.mul (nat_lit 3) ec70722_6765_1_102

omit str in
@[reducible] noncomputable def ec70722_6765_1_106 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_47

omit str in
@[reducible] noncomputable def ec70722_6765_1_107 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_47

omit str in
@[reducible] noncomputable def ec70722_6765_1_108 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_50

omit str in
@[reducible] noncomputable def ec70722_6765_1_109 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_50

omit str in
@[reducible] noncomputable def ec70722_6765_1_110 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_51

omit str in
@[reducible] noncomputable def ec70722_6765_1_111 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_51

omit str in
@[reducible] noncomputable def ec70722_6765_1_112 :
    Nat :=
  Nat.mul (nat_lit 1000) ec70722_6765_1_108

omit str in
@[reducible] noncomputable def ec70722_6765_1_113 :
    Nat :=
  Nat.mul (nat_lit 510) ec70722_6765_1_109

omit str in
@[reducible] noncomputable def ec70722_6765_1_115 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_54

omit str in
@[reducible] noncomputable def ec70722_6765_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104

omit str in
@[reducible] noncomputable def ec70722_6765_1_117 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_54

omit str in
@[reducible] noncomputable def ec70722_6765_1_120 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_63

omit str in
@[reducible] noncomputable def ec70722_6765_1_121 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_63

omit str in
@[reducible] noncomputable def ec70722_6765_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_28 ec70722_6765_1_62 ec70722_6765_1_76

omit str in
@[reducible] noncomputable def ec70722_6765_1_123 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_68

omit str in
@[reducible] noncomputable def ec70722_6765_1_124 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_68

omit str in
@[reducible] noncomputable def ec70722_6765_1_125 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_71

omit str in
@[reducible] noncomputable def ec70722_6765_1_126 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_71

omit str in
@[reducible] noncomputable def ec70722_6765_1_127 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_72

omit str in
@[reducible] noncomputable def ec70722_6765_1_128 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_72

omit str in
@[reducible] noncomputable def ec70722_6765_1_129 :
    Nat :=
  Nat.mul (nat_lit 3) ec70722_6765_1_125

omit str in
@[reducible] noncomputable def ec70722_6765_1_130 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_73

omit str in
@[reducible] noncomputable def ec70722_6765_1_131 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_73

omit str in
@[reducible] noncomputable def ec70722_6765_1_132 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_75

omit str in
@[reducible] noncomputable def ec70722_6765_1_133 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_75

omit str in
@[reducible] noncomputable def ec70722_6765_1_134 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_77

omit str in
@[reducible] noncomputable def ec70722_6765_1_135 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_77

omit str in
@[reducible] noncomputable def ec70722_6765_1_136 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_78

omit str in
@[reducible] noncomputable def ec70722_6765_1_137 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_78

omit str in
@[reducible] noncomputable def ec70722_6765_1_138 :
    Nat :=
  ec70722_6765_1_85 ec70722_6765_1_82

omit str in
@[reducible] noncomputable def ec70722_6765_1_139 :
    Nat :=
  ec70722_6765_1_86 ec70722_6765_1_82

omit str in
@[reducible] noncomputable def ec70722_6765_1_140 :
    Nat :=
  Nat.mul (nat_lit 10) ec70722_6765_1_138

omit str in
@[reducible] noncomputable def ec70722_6765_1_141 :
    Nat :=
  Nat.add ec70722_6765_1_97 ec70722_6765_1_87

omit str in
@[reducible] noncomputable def ec70722_6765_1_142 :
    Nat :=
  Nat.add ec70722_6765_1_89 ec70722_6765_1_96

omit str in
@[reducible] noncomputable def ec70722_6765_1_143 :
    Nat :=
  ec70722_6765_1_5 ec70722_6765_1_141

omit str in
@[reducible] noncomputable def ec70722_6765_1_144 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_36 (ec70722_6765_1_60 p) ec70722_6765_1_122

omit str in
@[reducible] noncomputable def ec70722_6765_1_145 :
    Nat :=
  ec70722_6765_1_3 ec70722_6765_1_142

omit str in
@[reducible] noncomputable def ec70722_6765_1_147 :
    Nat :=
  Nat.add ec70722_6765_1_101 ec70722_6765_1_94

omit str in
@[reducible] noncomputable def ec70722_6765_1_148 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12434)) ec70722_6765_1_147

omit str in
@[reducible] noncomputable def ec70722_6765_1_149 :
    Nat :=
  Nat.add ec70722_6765_1_105 ec70722_6765_1_100

omit str in
@[reducible] noncomputable def ec70722_6765_1_150 :
    Nat :=
  Nat.add ec70722_6765_1_106 ec70722_6765_1_103

omit str in
@[reducible] noncomputable def ec70722_6765_1_151 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_149

omit str in
@[reducible] noncomputable def ec70722_6765_1_152 :
    Nat :=
  ec70722_6765_1_0 ec70722_6765_1_150

omit str in
@[reducible] noncomputable def ec70722_6765_1_153 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_39 (ec70722_6765_1_14 p) (ec70722_6765_1_144 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_154 :
    Nat :=
  Nat.add ec70722_6765_1_99 ec70722_6765_1_121

omit str in
@[reducible] noncomputable def ec70722_6765_1_155 :
    Nat :=
  Nat.add ec70722_6765_1_112 ec70722_6765_1_107

omit str in
@[reducible] noncomputable def ec70722_6765_1_156 :
    Nat :=
  ec70722_6765_1_0 ec70722_6765_1_155

omit str in
@[reducible] noncomputable def ec70722_6765_1_157 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_154

omit str in
@[reducible] noncomputable def ec70722_6765_1_158 :
    Nat :=
  Nat.add ec70722_6765_1_126 ec70722_6765_1_109

omit str in
@[reducible] noncomputable def ec70722_6765_1_159 :
    Nat :=
  Nat.add ec70722_6765_1_115 ec70722_6765_1_120

omit str in
@[reducible] noncomputable def ec70722_6765_1_160 :
    Nat :=
  Nat.add ec70722_6765_1_111 ec70722_6765_1_123

omit str in
@[reducible] noncomputable def ec70722_6765_1_161 :
    Nat :=
  Nat.add ec70722_6765_1_140 ec70722_6765_1_88

omit str in
@[reducible] noncomputable def ec70722_6765_1_162 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 318719)) ec70722_6765_1_158

omit str in
@[reducible] noncomputable def ec70722_6765_1_163 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_160

omit str in
@[reducible] noncomputable def ec70722_6765_1_164 :
    Nat :=
  Nat.add ec70722_6765_1_95 ec70722_6765_1_139

omit str in
@[reducible] noncomputable def ec70722_6765_1_165 :
    Nat :=
  Nat.add ec70722_6765_1_131 ec70722_6765_1_113

omit str in
@[reducible] noncomputable def ec70722_6765_1_166 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3183359)) ec70722_6765_1_164

omit str in
@[reducible] noncomputable def ec70722_6765_1_167 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_165

omit str in
@[reducible] noncomputable def ec70722_6765_1_168 :
    Nat :=
  Nat.add ec70722_6765_1_124 ec70722_6765_1_129

omit str in
@[reducible] noncomputable def ec70722_6765_1_169 :
    Nat :=
  Nat.add ec70722_6765_1_134 ec70722_6765_1_117

omit str in
@[reducible] noncomputable def ec70722_6765_1_170 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_168

omit str in
@[reducible] noncomputable def ec70722_6765_1_171 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_169

omit str in
@[reducible] noncomputable def ec70722_6765_1_172 :
    Nat :=
  Nat.add ec70722_6765_1_130 ec70722_6765_1_128

omit str in
@[reducible] noncomputable def ec70722_6765_1_173 :
    Nat :=
  Nat.add ec70722_6765_1_133 ec70722_6765_1_125

omit str in
@[reducible] noncomputable def ec70722_6765_1_174 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_172

omit str in
@[reducible] noncomputable def ec70722_6765_1_175 :
    Nat :=
  ec70722_6765_1_5 ec70722_6765_1_173

omit str in
@[reducible] noncomputable def ec70722_6765_1_176 :
    Nat :=
  Nat.add ec70722_6765_1_127 ec70722_6765_1_135

omit str in
@[reducible] noncomputable def ec70722_6765_1_177 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_176

omit str in
@[reducible] noncomputable def ec70722_6765_1_178 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_47 (ec70722_6765_1_61 p) (ec70722_6765_1_153 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_179 :
    Nat :=
  Nat.add ec70722_6765_1_137 ec70722_6765_1_132

omit str in
@[reducible] noncomputable def ec70722_6765_1_180 :
    Nat :=
  ec70722_6765_1_5 ec70722_6765_1_179

omit str in
@[reducible] noncomputable def ec70722_6765_1_181 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_50 (ec70722_6765_1_13 p) (ec70722_6765_1_178 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_183 :
    Nat :=
  Nat.add ec70722_6765_1_163 ec70722_6765_1_98

omit str in
@[reducible] noncomputable def ec70722_6765_1_184 :
    Nat :=
  Nat.add ec70722_6765_1_159 ec70722_6765_1_110

omit str in
@[reducible] noncomputable def ec70722_6765_1_185 :
    Nat :=
  ec70722_6765_1_6 ec70722_6765_1_184

omit str in
@[reducible] noncomputable def ec70722_6765_1_186 :
    Nat :=
  Nat.add ec70722_6765_1_143 ec70722_6765_1_148

omit str in
@[reducible] noncomputable def ec70722_6765_1_187 :
    Nat :=
  Nat.add ec70722_6765_1_161 ec70722_6765_1_136

omit str in
@[reducible] noncomputable def ec70722_6765_1_188 :
    Nat :=
  ec70722_6765_1_5 ec70722_6765_1_187

omit str in
@[reducible] noncomputable def ec70722_6765_1_189 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_51 (ec70722_6765_1_49 p σ) (ec70722_6765_1_181 p)

omit str in
@[reducible] noncomputable def ec70722_6765_1_190 :
    Nat :=
  Nat.add ec70722_6765_1_145 ec70722_6765_1_151

omit str in
@[reducible] noncomputable def ec70722_6765_1_191 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_54 (ec70722_6765_1_1 σ) (ec70722_6765_1_189 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_192 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_63 (ec70722_6765_1_31 p) (ec70722_6765_1_191 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_193 :
    Nat :=
  Nat.add ec70722_6765_1_156 ec70722_6765_1_177

omit str in
@[reducible] noncomputable def ec70722_6765_1_194 :
    Nat :=
  Nat.add ec70722_6765_1_175 ec70722_6765_1_162

omit str in
@[reducible] noncomputable def ec70722_6765_1_195 :
    Nat :=
  Nat.add ec70722_6765_1_174 ec70722_6765_1_167

omit str in
@[reducible] noncomputable def ec70722_6765_1_196 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_68 (ec70722_6765_1_69 p) (ec70722_6765_1_192 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_197 :
    Nat :=
  Nat.add ec70722_6765_1_152 ec70722_6765_1_190

omit str in
@[reducible] noncomputable def ec70722_6765_1_198 :
    Nat :=
  Nat.add ec70722_6765_1_171 ec70722_6765_1_185

omit str in
@[reducible] noncomputable def ec70722_6765_1_199 :
    Nat :=
  Nat.add ec70722_6765_1_166 ec70722_6765_1_186

omit str in
@[reducible] noncomputable def ec70722_6765_1_200 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_71 (ec70722_6765_1_32 p) (ec70722_6765_1_196 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_201 :
    Nat :=
  Nat.add ec70722_6765_1_180 ec70722_6765_1_188

omit str in
@[reducible] noncomputable def ec70722_6765_1_202 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_72 (ec70722_6765_1_70 p) (ec70722_6765_1_200 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_203 :
    Nat :=
  Nat.add ec70722_6765_1_170 ec70722_6765_1_195

omit str in
@[reducible] noncomputable def ec70722_6765_1_204 :
    Nat :=
  Nat.add ec70722_6765_1_157 ec70722_6765_1_198

omit str in
@[reducible] noncomputable def ec70722_6765_1_205 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_73 (ec70722_6765_1_64 p) (ec70722_6765_1_202 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_206 :
    Nat :=
  Nat.add ec70722_6765_1_183 ec70722_6765_1_197

omit str in
@[reducible] noncomputable def ec70722_6765_1_207 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_75 ec70722_6765_1_83 (ec70722_6765_1_205 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_208 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_77 (ec70722_6765_1_81 p) (ec70722_6765_1_207 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_209 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_78 ec70722_6765_1_8 (ec70722_6765_1_208 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_210 :
    Nat :=
  Nat.add ec70722_6765_1_193 ec70722_6765_1_203

omit str in
@[reducible] noncomputable def ec70722_6765_1_211 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) ec70722_6765_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) ec70722_6765_1_82 ec70722_6765_1_9 (ec70722_6765_1_209 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_212 :
    Nat :=
  Nat.add ec70722_6765_1_201 ec70722_6765_1_199

omit str in
@[reducible] noncomputable def ec70722_6765_1_213 :
    Nat :=
  Nat.add ec70722_6765_1_194 ec70722_6765_1_204

omit str in
@[reducible] noncomputable def ec70722_6765_1_215 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)

omit str in
@[reducible] noncomputable def ec70722_6765_1_228 :
    Nat :=
  Nat.add ec70722_6765_1_206 ec70722_6765_1_210

omit str in
@[reducible] noncomputable def ec70722_6765_1_229 :
    Nat :=
  Nat.add ec70722_6765_1_212 ec70722_6765_1_213

omit str in
@[reducible] noncomputable def ec70722_6765_1_390 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_46 p σ

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_PaddedPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a folded path to a transport on the pad

Match each block of pads to its right translate by a small mask.
A repair modulo `ℓ^s` connects this translate to the encoded list.
Centrality lets us use the same match at the other end of the path,
after repairing the small translation for `ℓ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

variable (y : p.Label → ℤ)

variable (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ))
include small cong

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec4237_2497_1_23

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4237_2497_1_7

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4237_2497_1_20

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4237_2497_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec4237_2497_1_11

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4237_2497_1_13

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4237_2497_1_11

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec4237_2497_1_9

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_14

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4237_2497_1_26

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4237_2497_1_22

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_18

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4237_2497_1_4

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_19

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_0

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4237_2497_1_33

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec4237_2497_1_31

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_45

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4237_2497_1_29

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_49

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4237_2497_1_29

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec4237_2497_1_30

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_45

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_49

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_63 :
    Nat :=
  ec4237_2497_1_62 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4237_2497_1_38

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4237_2497_1_46

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_66 :
    Nat :=
  ec4237_2497_1_58 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_51

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4237_2497_1_36

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec4237_2497_1_40

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec4237_2497_1_34

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_73 :
    Nat :=
  ec4237_2497_1_56 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4237_2497_1_39

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_48

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4237_2497_1_35

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_52

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_43

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_74

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_70

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_65

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_64

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4237_2497_1_53

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_64

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_71

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_65

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_70

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_74

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_71

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_98 :
    Nat :=
  ec4237_2497_1_95 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_99 :
    Nat :=
  ec4237_2497_1_80 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_100 :
    Nat :=
  ec4237_2497_1_96 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_102 :
    Nat :=
  Nat.mul (nat_lit 70) ec4237_2497_1_73

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_103 :
    Nat :=
  ec4237_2497_1_93 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec4237_2497_1_72

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_106 :
    Nat :=
  ec4237_2497_1_92 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_107 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec4237_2497_1_63

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_108 :
    Nat :=
  ec4237_2497_1_86 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_109 :
    Nat :=
  ec4237_2497_1_97 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_110 :
    Nat :=
  ec4237_2497_1_82 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_111 :
    Nat :=
  ec4237_2497_1_58 ec4237_2497_1_4

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_115 :
    Nat :=
  ec4237_2497_1_61 ec4237_2497_1_26

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_116 :
    Nat :=
  Nat.add (nat_lit 0) ec4237_2497_1_66

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_68

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_77

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_78

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_120 :
    Nat :=
  ec4237_2497_1_56 ec4237_2497_1_26

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_122 :
    Nat :=
  ec4237_2497_1_91 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_75

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_124 :
    Nat :=
  ec4237_2497_1_85 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4237_2497_1_76

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_125

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_105

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_105

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_125

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_131 :
    Nat :=
  ec4237_2497_1_82 ec4237_2497_1_20

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_132 :
    Nat :=
  ec4237_2497_1_97 ec4237_2497_1_9

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_136 :
    Nat :=
  ec4237_2497_1_128 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_137 :
    Nat :=
  Nat.mul (nat_lit 20493) ec4237_2497_1_98

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_117

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_139 :
    Nat :=
  Nat.mul (nat_lit 5865) ec4237_2497_1_100

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_118

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_142 :
    Nat :=
  ec4237_2497_1_96 ec4237_2497_1_11

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033399222324433200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033399222324433200))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_144 :
    Nat :=
  ec4237_2497_1_92 ec4237_2497_1_9

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_119

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_146 :
    Nat :=
  ec4237_2497_1_86 ec4237_2497_1_13

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9507379501711720438984537514323476480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9507379501711720438984537514323476480))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_148 :
    Nat :=
  Nat.mul (nat_lit 5865) ec4237_2497_1_109

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_149 :
    Nat :=
  Nat.mul (nat_lit 5865) ec4237_2497_1_99

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_152 :
    Nat :=
  Nat.mul (nat_lit 69) ec4237_2497_1_122

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_153 :
    Nat :=
  ec4237_2497_1_93 ec4237_2497_1_22

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_154 :
    Nat :=
  ec4237_2497_1_91 ec4237_2497_1_13

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_155 :
    Nat :=
  ec4237_2497_1_126 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_156 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_115

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_157 :
    Nat :=
  Nat.mul (nat_lit 69) ec4237_2497_1_124

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764102172110471823472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76059036013693764102172110471823472))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_159 :
    Nat :=
  ec4237_2497_1_129 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_162 :
    Nat :=
  ec4237_2497_1_85 ec4237_2497_1_22

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_163 :
    Nat :=
  ec4237_2497_1_80 ec4237_2497_1_11

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_123

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664753063325148250229971000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664753063325148250229971000))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_166 :
    Nat :=
  ec4237_2497_1_95 ec4237_2497_1_20

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_167 :
    Nat :=
  ec4237_2497_1_127 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_168 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec4237_2497_1_116

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_170 :
    Nat → Nat :=
  Nat.add ec4237_2497_1_139

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_171 :
    Nat :=
  ec4237_2497_1_91 ec4237_2497_1_38

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_172 :
    Nat :=
  Nat.mul (nat_lit 69) ec4237_2497_1_155

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_145

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_174 :
    Nat :=
  ec4237_2497_1_96 ec4237_2497_1_39

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_175 :
    Nat :=
  ec4237_2497_1_126 ec4237_2497_1_7

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_138

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_177 :
    Nat :=
  ec4237_2497_1_95 ec4237_2497_1_36

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_178 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_153

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_179 :
    Nat :=
  Nat.add (nat_lit 0) ec4237_2497_1_167

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_180 :
    Nat :=
  ec4237_2497_1_80 ec4237_2497_1_39

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_181 :
    Nat :=
  ec4237_2497_1_129 ec4237_2497_1_7

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_182 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_146

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_183 :
    Nat :=
  Nat.mul (nat_lit 7) ec4237_2497_1_167

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_184 :
    Nat :=
  ec4237_2497_1_92 ec4237_2497_1_40

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_185 :
    Nat :=
  ec4237_2497_1_128 ec4237_2497_1_23

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_186 :
    Nat :=
  ec4237_2497_1_85 ec4237_2497_1_46

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_187 :
    Nat :=
  ec4237_2497_1_86 ec4237_2497_1_38

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_188 :
    Nat :=
  ec4237_2497_1_97 ec4237_2497_1_40

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_189 :
    Nat :=
  Nat.mul (nat_lit 594) ec4237_2497_1_162

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_190 :
    Nat :=
  ec4237_2497_1_93 ec4237_2497_1_46

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_191 :
    Nat :=
  ec4237_2497_1_127 ec4237_2497_1_23

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_192 :
    Nat :=
  ec4237_2497_1_82 ec4237_2497_1_36

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_193 :
    Nat :=
  Nat.mul (nat_lit 256) ec4237_2497_1_163

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_164

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_195 :
    Nat :=
  Nat.mul (nat_lit 20493) ec4237_2497_1_155

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_196 :
    Nat :=
  Nat.mul (nat_lit 439875) ec4237_2497_1_136

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_140

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_176

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_199 :
    Nat :=
  Nat.mul (nat_lit 256) ec4237_2497_1_190

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_197

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_201 :
    Nat :=
  ec4237_2497_1_128 ec4237_2497_1_34

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_202 :
    Nat :=
  ec4237_2497_1_126 ec4237_2497_1_35

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_203 :
    Nat :=
  Nat.mul (nat_lit 12800) ec4237_2497_1_192

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_204 :
    Nat :=
  Nat.mul (nat_lit 256) ec4237_2497_1_184

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_205 :
    Nat :=
  Nat.add ec4237_2497_1_185 (nat_lit 0)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_206 :
    Nat :=
  ec4237_2497_1_127 ec4237_2497_1_34

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_207 :
    Nat :=
  Nat.mul (nat_lit 300) ec4237_2497_1_188

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_208 :
    Nat :=
  Nat.mul (nat_lit 10) ec4237_2497_1_177

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_209 :
    Nat :=
  ec4237_2497_1_129 ec4237_2497_1_35

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_173

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_194

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_212 :
    Nat :=
  Nat.mul (nat_lit 256) ec4237_2497_1_180

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_213 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec4237_2497_1_179

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_214 :
    Nat :=
  ec4237_2497_1_127 ec4237_2497_1_72

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_200

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_198

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_217 :
    Nat :=
  Nat.mul (nat_lit 10) ec4237_2497_1_201

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_218 :
    Nat :=
  Nat.mul (nat_lit 64) ec4237_2497_1_206

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_219 :
    Nat :=
  ec4237_2497_1_126 ec4237_2497_1_76

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_220 :
    Nat :=
  ec4237_2497_1_129 ec4237_2497_1_76

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_221 :
    Nat :=
  Nat.mul (nat_lit 10) ec4237_2497_1_202

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_210

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_223 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_209

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_211

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_225 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec4237_2497_1_205

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_226 :
    Nat :=
  Nat.mul (nat_lit 64) ec4237_2497_1_214

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_216

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_222

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_229 :
    Nat :=
  Nat.add ec4237_2497_1_107 ec4237_2497_1_111

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_224

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_215

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_232 :
    Nat :=
  Nat.mul (nat_lit 1280) ec4237_2497_1_220

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4237_2497_1_11) :=
  ec4237_2497_1_37 ec4237_2497_1_33 ec4237_2497_1_134

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4237_2497_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec4237_2497_1_20 ec4237_2497_1_31 ec4237_2497_1_161

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4237_2497_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec4237_2497_1_7 ec4237_2497_1_33 ec4237_2497_1_133

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_227

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_231

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_230

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_228

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_242 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_241

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_241

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_244 :
    Nat :=
  ec4237_2497_1_242 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4237_2497_1_239

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_246 :
    Nat :=
  ec4237_2497_1_243 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_237

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4237_2497_1_239

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4237_2497_1_239

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_250 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4237_2497_1_239

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_240

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_238

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec4237_2497_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec4237_2497_1_23 ec4237_2497_1_87 ec4237_2497_1_150

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_251

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_251

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_256 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4237_2497_1_244

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_257 :
    Nat :=
  ec4237_2497_1_254 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_258 :
    Nat :=
  Nat.mul (nat_lit 70) ec4237_2497_1_244

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_247

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_260 :
    Nat :=
  Nat.add ec4237_2497_1_142 ec4237_2497_1_180

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_261 :
    Nat :=
  Nat.add ec4237_2497_1_152 ec4237_2497_1_182

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_252

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_263 :
    Nat :=
  ec4237_2497_1_170 ec4237_2497_1_193

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_264 :
    Nat :=
  Nat.add ec4237_2497_1_157 ec4237_2497_1_178

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_265 :
    Nat :=
  Nat.add (nat_lit 0) ec4237_2497_1_244

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_266 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4237_2497_1_246

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_267 :
    Nat :=
  Nat.add ec4237_2497_1_154 ec4237_2497_1_187

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_268 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_14

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_269 :
    Nat :=
  ec4237_2497_1_255 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_270 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_14

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_271 :
    Nat :=
  Nat.add ec4237_2497_1_174 ec4237_2497_1_163

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_262

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_262

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_274 :
    Nat :=
  Nat.add ec4237_2497_1_137 ec4237_2497_1_203

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_275 :
    Nat :=
  Nat.add ec4237_2497_1_207 ec4237_2497_1_144

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_276 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_43

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_277 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_43

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_278 :
    Nat :=
  Nat.add ec4237_2497_1_148 ec4237_2497_1_204

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_279 :
    Nat :=
  Nat.add ec4237_2497_1_208 ec4237_2497_1_131

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_280 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4237_2497_1_269

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_281 :
    Nat :=
  Nat.add (nat_lit 0) ec4237_2497_1_269

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_282 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_18

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_283 :
    Nat :=
  ec4237_2497_1_273 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_284 :
    Nat :=
  ec4237_2497_1_170 ec4237_2497_1_212

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_285 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_18

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_286 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4237_2497_1_257

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_287 :
    Nat :=
  Nat.mul (nat_lit 70) ec4237_2497_1_269

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_288 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_268

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_289 :
    Nat :=
  Nat.mul (nat_lit 2) ec4237_2497_1_270

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_290 :
    Nat :=
  ec4237_2497_1_272 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_259

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_292 :
    Nat :=
  ec4237_2497_1_24 ec4237_2497_1_271

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_293 :
    Nat :=
  ec4237_2497_1_5 ec4237_2497_1_267

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_294 :
    Nat :=
  ec4237_2497_1_24 ec4237_2497_1_260

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_295 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5440166188265831286177320140729)) ec4237_2497_1_265

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_296 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec4237_2497_1_264

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_297 :
    Nat :=
  Nat.add (nat_lit 0) ec4237_2497_1_283

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_298 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4237_2497_1_283

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_299 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_48

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_300 :
    Nat :=
  Nat.add ec4237_2497_1_189 ec4237_2497_1_199

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_301 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_78

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_302 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_0

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_303 :
    Nat :=
  Nat.mul (nat_lit 2) ec4237_2497_1_282

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_291

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_306 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_0

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_307 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_285

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_308 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4237_2497_1_290

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_309 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_78

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_310 :
    Nat :=
  Nat.mul (nat_lit 70) ec4237_2497_1_283

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_311 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_48

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_312 :
    Nat :=
  ec4237_2497_1_15 ec4237_2497_1_274

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_313 :
    Nat :=
  ec4237_2497_1_24 ec4237_2497_1_275

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_314 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec4237_2497_1_278

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_315 :
    Nat :=
  ec4237_2497_1_10 ec4237_2497_1_279

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_316 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2417851639229258349412142284729)) ec4237_2497_1_281

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4237_2497_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec4237_2497_1_35 ec4237_2497_1_29 ec4237_2497_1_236

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_318 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_52

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_319 :
    Nat :=
  Nat.mul (nat_lit 2) ec4237_2497_1_302

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_320 :
    Nat :=
  Nat.mul (nat_lit 100) ec4237_2497_1_306

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_321 :
    Nat :=
  Nat.add ec4237_2497_1_172 ec4237_2497_1_223

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_305

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_323 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_119

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4237_2497_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec4237_2497_1_36 ec4237_2497_1_30 ec4237_2497_1_235

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_325 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_75

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_326 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_119

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_327 :
    Nat :=
  Nat.add ec4237_2497_1_217 ec4237_2497_1_183

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_328 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_322

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_329 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2376844875427930109359368277911666687)) ec4237_2497_1_297

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_330 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_322

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_331 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4237_2497_1_87 ec4237_2497_1_249

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_332 :
    Nat :=
  ec4237_2497_1_5 ec4237_2497_1_300

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_333 :
    Nat :=
  ec4237_2497_1_328 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_334 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_77

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_335 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_123

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_336 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_77

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_337 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_145

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_338 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_123

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_339 :
    Nat :=
  ec4237_2497_1_330 (nat_lit 1)

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_340 :
    Nat :=
  Nat.add ec4237_2497_1_195 ec4237_2497_1_232

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_341 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_145

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_342 :
    Nat :=
  Nat.add ec4237_2497_1_196 ec4237_2497_1_226

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_343 :
    Nat :=
  ec4237_2497_1_10 ec4237_2497_1_321

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec4237_2497_1_327

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_345 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4237_2497_1_333

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_346 :
    Nat :=
  Nat.add ec4237_2497_1_221 ec4237_2497_1_219

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec4237_2497_1_333

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_348 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_173

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_349 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_19

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_350 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_164

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_351 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_19

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_352 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_118

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_353 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4237_2497_1_339

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_354 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_164

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_355 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_118

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_356 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_173

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_357 :
    Nat :=
  ec4237_2497_1_5 ec4237_2497_1_340

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_358 :
    Nat :=
  ec4237_2497_1_15 ec4237_2497_1_342

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9507379501711720438984537514323476480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_0 ec4237_2497_1_239 ec4237_2497_1_147

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_361 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4237_2497_1_355

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4237_2497_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec4237_2497_1_22 ec4237_2497_1_239 ec4237_2497_1_151

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_363 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_140

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664753063325148250229971000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664753063325148250229971000) ec4237_2497_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_14 ec4237_2497_1_239 ec4237_2497_1_165

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_365 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_210

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_366 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_194

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_367 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_51

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_368 :
    Nat :=
  Nat.mul (nat_lit 4) ec4237_2497_1_351

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_369 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_51

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4237_2497_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec4237_2497_1_13 ec4237_2497_1_239 ec4237_2497_1_130

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_371 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4237_2497_1_356

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_372 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_210

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4237_2497_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec4237_2497_1_26 ec4237_2497_1_239 ec4237_2497_1_141

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_374 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_194

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_375 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_140

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033399222324433200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033399222324433200) ec4237_2497_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_18 ec4237_2497_1_239 ec4237_2497_1_143

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19014759003423441022448898809004031)) ec4237_2497_1_347

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_378 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4237_2497_1_359

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_379 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_197

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_380 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_197

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_381 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_211

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_382 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_211

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_383 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_68

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_384 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_222

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_385 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_222

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_386 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_68

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_392 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4237_2497_1_378

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_393 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_224

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_394 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_224

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_395 :
    Nat :=
  ec4237_2497_1_243 ec4237_2497_1_228

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_396 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_200

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_398 :
    Nat :=
  ec4237_2497_1_242 ec4237_2497_1_228

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_399 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4237_2497_1_385

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_400 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_200

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_401 :
    Nat :=
  Nat.mul (nat_lit 300) ec4237_2497_1_380

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_404 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4237_2497_1_381

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_405 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_117

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_406 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_117

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_407 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4237_2497_1_406

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_408 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_138

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_409 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_230

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_410 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_138

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_411 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_230

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_412 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_215

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_413 :
    Nat :=
  Nat.mul (nat_lit 10) ec4237_2497_1_395

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_414 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_215

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4237_2497_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec4237_2497_1_76 ec4237_2497_1_31 ec4237_2497_1_317

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_420 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_176

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_421 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_231

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_422 :
    Nat :=
  ec4237_2497_1_255 ec4237_2497_1_240

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_423 :
    Nat :=
  ec4237_2497_1_254 ec4237_2497_1_240

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4237_2497_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec4237_2497_1_39 ec4237_2497_1_378

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_426 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4237_2497_1_409

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_427 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4237_2497_1_414

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_428 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_231

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_430 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_176

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_431 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4237_2497_1_410

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_432 :
    Nat :=
  Nat.mul (nat_lit 6) ec4237_2497_1_422

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_433 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_198

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_434 :
    Nat :=
  Nat.mul (nat_lit 4) ec4237_2497_1_420

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_435 :
    Nat :=
  Nat.mul (nat_lit 10) ec4237_2497_1_423

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_436 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_198

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_437 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_238

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_438 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_238

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4237_2497_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec4237_2497_1_46 ec4237_2497_1_30 ec4237_2497_1_362

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4237_2497_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec4237_2497_1_38 ec4237_2497_1_29 ec4237_2497_1_370

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_441 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4237_2497_1_436

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_442 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4237_2497_1_437

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_443 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_216

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_444 :
    Nat :=
  ec4237_2497_1_273 ec4237_2497_1_252

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_445 :
    Nat :=
  ec4237_2497_1_272 ec4237_2497_1_252

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_446 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_216

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_447 :
    Nat :=
  Nat.add ec4237_2497_1_346 ec4237_2497_1_181

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_448 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_227

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_449 :
    Nat :=
  Nat.mul (nat_lit 10) ec4237_2497_1_445

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_450 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_227

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec4237_2497_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec4237_2497_1_34 ec4237_2497_1_239 ec4237_2497_1_253

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_452 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec4237_2497_1_447

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4237_2497_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec4237_2497_1_4 ec4237_2497_1_359 ec4237_2497_1_135

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_454 :
    Nat :=
  Nat.add ec4237_2497_1_358 ec4237_2497_1_213

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_455 :
    Nat :=
  Nat.add ec4237_2497_1_288 ec4237_2497_1_258

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_456 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_237

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_457 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_237

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_458 :
    Nat :=
  Nat.add ec4237_2497_1_225 ec4237_2497_1_344

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_462 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_247

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_463 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_247

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_464 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_471 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_259

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_475 :
    Nat :=
  Nat.add ec4237_2497_1_307 ec4237_2497_1_287

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_481 :
    Nat :=
  Nat.add ec4237_2497_1_266 ec4237_2497_1_323

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_483 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_259

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_492 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_291

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_494 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_291

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_496 :
    Nat :=
  ec4237_2497_1_1 ec4237_2497_1_481

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_497 :
    Nat :=
  Nat.add ec4237_2497_1_320 ec4237_2497_1_310

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_498 :
    Nat :=
  ec4237_2497_1_328 ec4237_2497_1_305

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_499 :
    Nat :=
  Nat.add ec4237_2497_1_326 ec4237_2497_1_301

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_500 :
    Nat :=
  ec4237_2497_1_330 ec4237_2497_1_305

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_501 :
    Nat :=
  Nat.add ec4237_2497_1_365 ec4237_2497_1_256

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_502 :
    Nat :=
  Nat.add ec4237_2497_1_286 ec4237_2497_1_354

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_503 :
    Nat :=
  Nat.mul (nat_lit 6) ec4237_2497_1_500

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_504 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 393215)) ec4237_2497_1_497

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_505 :
    Nat :=
  ec4237_2497_1_1 ec4237_2497_1_499

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_506 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4237_2497_1_39) :=
  ec4237_2497_1_425 ec4237_2497_1_234

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_507 :
    Nat :=
  ec4237_2497_1_8 ec4237_2497_1_502

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_508 :
    Nat :=
  Nat.add ec4237_2497_1_375 ec4237_2497_1_298

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_509 :
    Nat :=
  Nat.add ec4237_2497_1_308 ec4237_2497_1_375

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_510 :
    Nat :=
  Nat.add ec4237_2497_1_398 ec4237_2497_1_289

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_511 :
    Nat :=
  Nat.add ec4237_2497_1_393 ec4237_2497_1_280

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_512 :
    Nat :=
  Nat.add ec4237_2497_1_309 ec4237_2497_1_384

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_513 :
    Nat :=
  Nat.add ec4237_2497_1_350 ec4237_2497_1_338

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_514 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 128849018879999998)) ec4237_2497_1_509

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_515 :
    Nat :=
  Nat.add ec4237_2497_1_363 ec4237_2497_1_336

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_516 :
    Nat :=
  Nat.add ec4237_2497_1_413 ec4237_2497_1_277

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_517 :
    Nat :=
  Nat.add ec4237_2497_1_372 ec4237_2497_1_337

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_518 :
    Nat :=
  ec4237_2497_1_8 ec4237_2497_1_513

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_519 :
    Nat :=
  ec4237_2497_1_1 ec4237_2497_1_512

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_521 :
    Nat :=
  ec4237_2497_1_16 ec4237_2497_1_515

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_522 :
    Nat :=
  ec4237_2497_1_25 ec4237_2497_1_516

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec4237_2497_1_112 ec4237_2497_1_506

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_528 :
    Nat :=
  ec4237_2497_1_28 ec4237_2497_1_517

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_530 :
    Nat :=
  Nat.add ec4237_2497_1_421 ec4237_2497_1_298

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_532 :
    Nat :=
  Nat.add ec4237_2497_1_341 ec4237_2497_1_398

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_533 :
    Nat :=
  Nat.add ec4237_2497_1_335 ec4237_2497_1_411

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_534 :
    Nat :=
  Nat.add ec4237_2497_1_401 ec4237_2497_1_352

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_535 :
    Nat :=
  Nat.add ec4237_2497_1_311 ec4237_2497_1_432

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_536 :
    Nat :=
  Nat.add ec4237_2497_1_399 ec4237_2497_1_348

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_537 :
    Nat :=
  Nat.add ec4237_2497_1_369 ec4237_2497_1_386

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_538 :
    Nat :=
  ec4237_2497_1_28 ec4237_2497_1_532

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_539 :
    Nat :=
  Nat.add ec4237_2497_1_394 ec4237_2497_1_374

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_540 :
    Nat :=
  Nat.add ec4237_2497_1_435 ec4237_2497_1_325

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_541 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29491199)) ec4237_2497_1_536

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_542 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec4237_2497_1_534

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_543 :
    Nat :=
  ec4237_2497_1_25 ec4237_2497_1_535

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_544 :
    Nat :=
  ec4237_2497_1_8 ec4237_2497_1_533

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_545 :
    Nat :=
  Nat.add ec4237_2497_1_349 ec4237_2497_1_430

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_546 :
    Nat :=
  Nat.add ec4237_2497_1_334 ec4237_2497_1_438

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_547 :
    Nat :=
  Nat.add ec4237_2497_1_430 ec4237_2497_1_345

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_548 :
    Nat :=
  ec4237_2497_1_25 ec4237_2497_1_540

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_549 :
    Nat :=
  ec4237_2497_1_27 ec4237_2497_1_539

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_550 :
    Nat :=
  Nat.add ec4237_2497_1_366 ec4237_2497_1_422

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_551 :
    Nat :=
  Nat.add ec4237_2497_1_449 ec4237_2497_1_318

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_552 :
    Nat :=
  ec4237_2497_1_16 ec4237_2497_1_546

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_553 :
    Nat :=
  Nat.add ec4237_2497_1_426 ec4237_2497_1_382

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_554 :
    Nat :=
  ec4237_2497_1_27 ec4237_2497_1_550

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_555 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799)) ec4237_2497_1_551

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_556 :
    Nat :=
  Nat.add ec4237_2497_1_431 ec4237_2497_1_405

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_557 :
    Nat :=
  Nat.add ec4237_2497_1_428 ec4237_2497_1_400

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_558 :
    Nat :=
  Nat.add ec4237_2497_1_368 ec4237_2497_1_443

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_559 :
    Nat :=
  Nat.add ec4237_2497_1_316 ec4237_2497_1_475

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_560 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec4237_2497_1_553

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_561 :
    Nat :=
  Nat.add ec4237_2497_1_357 ec4237_2497_1_452

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_562 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 103079215103)) ec4237_2497_1_556

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_563 :
    Nat :=
  ec4237_2497_1_3 ec4237_2497_1_557

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_564 :
    Nat :=
  Nat.add ec4237_2497_1_353 ec4237_2497_1_463

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_565 :
    Nat :=
  Nat.add ec4237_2497_1_396 ec4237_2497_1_444

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_566 :
    Nat :=
  Nat.add ec4237_2497_1_442 ec4237_2497_1_412

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_567 :
    Nat :=
  ec4237_2497_1_6 ec4237_2497_1_564

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_568 :
    Nat :=
  ec4237_2497_1_3 ec4237_2497_1_565

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_569 :
    Nat :=
  Nat.add ec4237_2497_1_494 ec4237_2497_1_345

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_570 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12884901887999)) ec4237_2497_1_566

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_571 :
    Nat :=
  Nat.add ec4237_2497_1_276 ec4237_2497_1_510

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_572 :
    Nat :=
  Nat.add ec4237_2497_1_457 ec4237_2497_1_408

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_573 :
    Nat :=
  Nat.add ec4237_2497_1_434 ec4237_2497_1_443

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_574 :
    Nat :=
  ec4237_2497_1_25 ec4237_2497_1_571

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_575 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec4237_2497_1_573

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_576 :
    Nat :=
  ec4237_2497_1_6 ec4237_2497_1_572

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_577 :
    Nat :=
  Nat.add ec4237_2497_1_371 ec4237_2497_1_501

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_578 :
    Nat :=
  Nat.add ec4237_2497_1_446 ec4237_2497_1_450

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_579 :
    Nat :=
  ec4237_2497_1_17 ec4237_2497_1_578

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_580 :
    Nat :=
  ec4237_2497_1_28 ec4237_2497_1_577

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_581 :
    Nat :=
  Nat.add ec4237_2497_1_361 ec4237_2497_1_508

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_582 :
    Nat :=
  Nat.add ec4237_2497_1_462 ec4237_2497_1_456

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_584 :
    Nat :=
  Nat.add ec4237_2497_1_503 ec4237_2497_1_433

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_585 :
    Nat :=
  Nat.add ec4237_2497_1_404 ec4237_2497_1_511

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_586 :
    Nat :=
  ec4237_2497_1_6 ec4237_2497_1_582

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_587 :
    Nat :=
  ec4237_2497_1_27 ec4237_2497_1_585

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_588 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec4237_2497_1_584

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_589 :
    Nat :=
  Nat.add ec4237_2497_1_492 ec4237_2497_1_471

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_590 :
    Nat :=
  Nat.add ec4237_2497_1_483 ec4237_2497_1_498

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_591 :
    Nat :=
  Nat.add ec4237_2497_1_367 ec4237_2497_1_545

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_592 :
    Nat :=
  ec4237_2497_1_2 ec4237_2497_1_589

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_593 :
    Nat :=
  Nat.add ec4237_2497_1_427 ec4237_2497_1_530

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_594 :
    Nat :=
  ec4237_2497_1_2 ec4237_2497_1_590

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_595 :
    Nat :=
  ec4237_2497_1_17 ec4237_2497_1_591

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_597 :
    Nat :=
  ec4237_2497_1_3 ec4237_2497_1_593

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_598 :
    Nat :=
  Nat.add ec4237_2497_1_574 ec4237_2497_1_295

omit small cong in
@[reducible] noncomputable def ec4237_2497_1_599 :
    Nat :=
  Nat.add ec4237_2497_1_448 ec4237_2497_1_537

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

@[reducible] noncomputable def ec41470_2000_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_19

@[reducible] noncomputable def ec41470_2000_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_2000_1_19

@[reducible] noncomputable def ec41470_2000_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_2000_1_34

@[reducible] noncomputable def ec41470_2000_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_2000_1_104

@[reducible] noncomputable def ec41470_2444_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2444_1_6

@[reducible] noncomputable def ec41470_2444_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_2444_1_70

@[reducible] noncomputable def ec41470_3400_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6)

@[reducible] noncomputable def ec41470_3400_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_60

@[reducible] noncomputable def ec41470_3400_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1_62

@[reducible] noncomputable def ec41470_3400_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_3400_1_67

@[reducible] noncomputable def ec41470_3400_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1_61

@[reducible] noncomputable def ec41470_3400_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1_58

@[reducible] noncomputable def ec41470_3400_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1_58

@[reducible] noncomputable def ec41470_3400_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_3400_1_59

@[reducible] noncomputable def ec41470_3400_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1_67

@[reducible] noncomputable def ec41470_3400_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1_58

@[reducible] noncomputable def ec41470_3400_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1_58

@[reducible] noncomputable def ec41470_3400_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1_67

@[reducible] noncomputable def ec41470_3400_1_159 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_135

@[reducible] noncomputable def ec41470_3400_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_219 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_220 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 627555) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_146 ec41470_3400_1_59

@[reducible] noncomputable def ec41470_3400_1_338 :
    Real :=
  ec41470_3400_1_159 ec41470_3400_1_61

@[reducible] noncomputable def ec41470_3400_1_725 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1_702

@[reducible] noncomputable def ec41470_3400_1_752 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1_725

@[reducible] noncomputable def ec41470_3400_1g1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6)

@[reducible] noncomputable def ec41470_3400_1g1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56

@[reducible] noncomputable def ec41470_3400_1g1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_57

@[reducible] noncomputable def ec41470_3400_1g1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1g1_61

@[reducible] noncomputable def ec41470_3400_1g1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1g1_65

@[reducible] noncomputable def ec41470_3400_1g1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1g1_61

@[reducible] noncomputable def ec41470_3400_1g1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_65

@[reducible] noncomputable def ec41470_3400_1g1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1g1_61

@[reducible] noncomputable def ec41470_3400_1g1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_58

@[reducible] noncomputable def ec41470_3400_1g1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_3400_1g1_65

@[reducible] noncomputable def ec41470_3400_1g1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_3400_1g1_54

@[reducible] noncomputable def ec41470_3400_1g1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1g1_61

@[reducible] noncomputable def ec41470_3400_1g1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_183 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_184 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_185 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54

@[reducible] noncomputable def ec41470_3400_1g1_286 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57

@[reducible] noncomputable def ec41470_3400_1g1_611 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_594

@[reducible] noncomputable def ec41470_3400_1g1_627 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_611

@[reducible] noncomputable def ec41470_3772_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 7)

@[reducible] noncomputable def ec41470_3772_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec41470_3772_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_63

@[reducible] noncomputable def ec41470_3772_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_63

@[reducible] noncomputable def ec41470_3772_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_3772_1_69

@[reducible] noncomputable def ec41470_3772_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_69

@[reducible] noncomputable def ec41470_3772_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec41470_3772_1_73

@[reducible] noncomputable def ec41470_3772_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_3772_1_62

@[reducible] noncomputable def ec41470_3772_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3772_1_69

@[reducible] noncomputable def ec41470_3772_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3772_1_73

@[reducible] noncomputable def ec41470_3772_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_71

@[reducible] noncomputable def ec41470_3772_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3772_1_73

@[reducible] noncomputable def ec41470_3772_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3772_1_73

@[reducible] noncomputable def ec41470_3772_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 315755264) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_210 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64515) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_220 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_223 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_225 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 146625) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1237515) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_231 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_233 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3772_1_128

@[reducible] noncomputable def ec41470_3772_1_284 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_205

@[reducible] noncomputable def ec41470_3772_1_378 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_153 ec41470_3772_1_69

@[reducible] noncomputable def ec41470_3772_1_390 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_135 ec41470_3772_1_62

@[reducible] noncomputable def ec41470_3772_1_817 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3772_1_797

@[reducible] noncomputable def ec41470_3772_1_844 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_817

@[reducible] noncomputable def ec41470_4531_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec41470_4531_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_4531_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_4531_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_4531_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_4531_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4531_1_22

@[reducible] noncomputable def ec41470_4531_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec41470_4531_1_22

@[reducible] noncomputable def ec41470_4531_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_4531_1_21

@[reducible] noncomputable def ec41470_4531_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4531_1_21

@[reducible] noncomputable def ec41470_4531_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_4531_1_48

@[reducible] noncomputable def ec41470_4531_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_4531_1_48

@[reducible] noncomputable def ec41470_4531_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4531_1_45 ec41470_4531_1_24

@[reducible] noncomputable def ec41470_4531_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4531_1_186

@[reducible] noncomputable def ec41470_4617_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_4617_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_4617_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_4617_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_4617_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec41470_4617_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_4617_1_21

@[reducible] noncomputable def ec41470_4617_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4617_1_21

@[reducible] noncomputable def ec41470_4617_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_4617_1_17

@[reducible] noncomputable def ec41470_4617_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4617_1_17

@[reducible] noncomputable def ec41470_4617_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_4617_1_43

@[reducible] noncomputable def ec41470_4617_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_4617_1_43

@[reducible] noncomputable def ec41470_4617_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4617_1_51 ec41470_4617_1_23

@[reducible] noncomputable def ec41470_4617_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4617_1_184

@[reducible] noncomputable def ec41470_4703_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_4703_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_4703_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_4703_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_4703_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_4703_1_19

@[reducible] noncomputable def ec41470_4703_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4703_1_21

@[reducible] noncomputable def ec41470_4703_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4703_1_19

@[reducible] noncomputable def ec41470_4703_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_4703_1_42

@[reducible] noncomputable def ec41470_4703_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_4703_1_42

@[reducible] noncomputable def ec41470_4703_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4703_1_45 ec41470_4703_1_25

@[reducible] noncomputable def ec41470_4703_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4703_1_179

@[reducible] noncomputable def ec41470_5001_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_5001_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_5001_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_5001_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_5001_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_5001_1_34

@[reducible] noncomputable def ec41470_5001_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_5001_1_34

@[reducible] noncomputable def ec41470_5001_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_5001_1_39

@[reducible] noncomputable def ec41470_5001_1_81 :
    Nat → Real :=
  fun (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_41 d₃)

@[reducible] noncomputable def ec41470_5001_1_83 :
    Nat → Real :=
  fun (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_40 d₂)

@[reducible] noncomputable def ec41470_5001_1_84 :
    Nat → Real :=
  fun (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_36 d₁)

@[reducible] noncomputable def ec41470_5001_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_5001_1_35

@[reducible] noncomputable def ec41470_5001_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_5001_1_37

@[reducible] noncomputable def ec41470_5001_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_113 :
    Nat → Real :=
  fun (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_81 d₃)

@[reducible] noncomputable def ec41470_5001_1_114 :
    Nat → Real :=
  fun (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_81 d₃)

@[reducible] noncomputable def ec41470_5001_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_127 :
    Nat → Real :=
  fun (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_83 d₂)

@[reducible] noncomputable def ec41470_5001_1_129 :
    Nat → Real :=
  fun (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_84 d₁)

@[reducible] noncomputable def ec41470_5001_1_131 :
    Nat → Real :=
  fun (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_84 d₁)

@[reducible] noncomputable def ec41470_5001_1_278 :
    Nat → Nat → Real :=
  fun (d₁ d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_249 d₁ d₂)

@[reducible] noncomputable def ec41470_5001_1_308 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_292 d₁ d₂ d₃)

@[reducible] noncomputable def ec41470_5001_1_326 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_308 d₁ d₂ d₃)

@[reducible] noncomputable def ec41470_5001_1_328 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_310 d₁ d₂ d₃)

@[reducible] noncomputable def ec41470_5001_1_364 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_342 d₁ d₂ d₃)

@[reducible] noncomputable def ec41470_5001_1_420 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_5001_1_407

@[reducible] noncomputable def ec41470_5001_1_431 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_5001_1_420

@[reducible] noncomputable def ec41470_5001_1_1141 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_308 d₁ d₂ d₃

@[reducible] noncomputable def ec41470_6677_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_6677_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_6677_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_6677_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_6677_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_6677_1_40

@[reducible] noncomputable def ec41470_6677_1_74 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6677_1_42 d)

@[reducible] noncomputable def ec41470_6677_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_6677_1_38

@[reducible] noncomputable def ec41470_6677_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_6677_1_37

@[reducible] noncomputable def ec41470_6677_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6677_1_36

@[reducible] noncomputable def ec41470_6677_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6677_1_36

@[reducible] noncomputable def ec41470_6677_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_125 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6677_1_74 d)

@[reducible] noncomputable def ec41470_6677_1_126 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_6677_1_74 d)

@[reducible] noncomputable def ec41470_6677_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_6677_1_76

@[reducible] noncomputable def ec41470_6677_1_308 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec41470_6677_1_65 (@Nat.instNeZeroSucc ec41470_6677_1_55))))

@[reducible] noncomputable def ec41470_6677_1_319 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec41470_6677_1_308

@[reducible] noncomputable def ec41470_6677_1_320 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6677_1_308

@[reducible] noncomputable def ec41470_6677_1_323 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6677_1_308

@[reducible] noncomputable def ec41470_6677_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_6677_1_308

@[reducible] noncomputable def ec41470_6677_1_389 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6677_1_125 d) ec41470_6677_1_324

@[reducible] noncomputable def ec41470_6677_1_391 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_6677_1_127 ec41470_6677_1_319

@[reducible] noncomputable def ec41470_6677_1_426 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6677_1_417

@[reducible] noncomputable def ec41470_6677_1_438 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_6677_1_426

@[reducible] noncomputable def ec41470_6787_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6787_1_7

@[reducible] noncomputable def ec41470_6787_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6787_1_82

@[reducible] noncomputable def ec41470_6787_1g1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1g1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1g1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1g1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1g1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1g1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_6787_1g1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6787_1g1_5

@[reducible] noncomputable def ec41470_6787_1g1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6787_1g1_69

@[reducible] noncomputable def ec41470_6894_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6894_1_5

@[reducible] noncomputable def ec41470_6894_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6894_1_72

@[reducible] noncomputable def ec41470_6894_1g1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1g1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1g1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1g1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1g1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_6894_1g1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6894_1g1_12

@[reducible] noncomputable def ec41470_6894_1g1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6894_1g1_87

@[reducible] noncomputable def ec41470_7091_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_7091_1_41

@[reducible] noncomputable def ec41470_7091_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7091_1_37

@[reducible] noncomputable def ec41470_7091_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7091_1_38

@[reducible] noncomputable def ec41470_7091_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_7091_1_38

@[reducible] noncomputable def ec41470_7091_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7091_1_37

@[reducible] noncomputable def ec41470_7091_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7091_1_45

@[reducible] noncomputable def ec41470_7091_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7091_1_38

@[reducible] noncomputable def ec41470_7091_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7091_1_83 ec41470_7091_1_41

@[reducible] noncomputable def ec41470_7091_1_470 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1_454

@[reducible] noncomputable def ec41470_7091_1_485 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7091_1_470

@[reducible] noncomputable def ec41470_7091_1g1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1g1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1g1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1g1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1g1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1g1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec41470_7091_1g1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7091_1g1_39

@[reducible] noncomputable def ec41470_7091_1g1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7091_1g1_39

@[reducible] noncomputable def ec41470_7091_1g1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7091_1g1_42

@[reducible] noncomputable def ec41470_7091_1g1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec41470_7091_1g1_39

@[reducible] noncomputable def ec41470_7091_1g1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7091_1g1_36

@[reducible] noncomputable def ec41470_7091_1g1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7091_1g1_36

@[reducible] noncomputable def ec41470_7091_1g1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec41470_7091_1g1_37

@[reducible] noncomputable def ec41470_7091_1g1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7091_1g1_98 ec41470_7091_1g1_37

@[reducible] noncomputable def ec41470_7091_1g1_471 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1g1_454

@[reducible] noncomputable def ec41470_7091_1g1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7091_1g1_471

@[reducible] noncomputable def ec41470_7169_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec41470_7169_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec41470_7169_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec41470_7169_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec41470_7169_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec41470_7169_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec41470_7169_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec41470_7169_1_19

@[reducible] noncomputable def ec41470_7169_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_7169_1_19

@[reducible] noncomputable def ec41470_7169_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7169_1_19

@[reducible] noncomputable def ec41470_7169_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_7169_1_38

@[reducible] noncomputable def ec41470_7169_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_7169_1_38

@[reducible] noncomputable def ec41470_7169_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7169_1_154

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end


