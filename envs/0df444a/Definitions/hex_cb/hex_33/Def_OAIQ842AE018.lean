-- Prove2me | Definitions.hex_cb.hex_33.Def_OAIQ842AE018
-- name    : OAIQ842AE018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:15.611906+00:00
-- url     : https://prove2.me/theorems/cb334eca-685c-57b8-9ff3-143122bff0fe
-- title:
--   Definitions bundle OAIQ842AE018 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 46 declarations of OpenAI's Lean: 46 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_198`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_199`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_200`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_201`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_202`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_203`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_204`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_205`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_206`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_207`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_208`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_209`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_210`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_211`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_212`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_213`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_214`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_215`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_216`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_217`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_218`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_219`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_220`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_221`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_222`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_223`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_224`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_225`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_226`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_227`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_228`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_229`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_231`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_244`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_245`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_246`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_26`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_28`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_29`, `OAI.NumberTheory.ABC.Effective.Fold.ec68313_865_1_31` and 6 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_SimultaneousTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/SimultaneousTransport.lean).
--
--   **Imports.** It imports the bundle `OAIQ842AE017` of this split.
--
--   **Imported by** (directly, in this split): the proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`.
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
import Definitions.hex_54.hex_29.Def_OAIQ842AE017

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SimultaneousTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

@[reducible] noncomputable def ec68313_865_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_23

@[reducible] noncomputable def ec68313_865_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_23

@[reducible] noncomputable def ec68313_865_1_29 :
    Nat :=
  ec68313_865_1_28 (nat_lit 1)

@[reducible] noncomputable def ec68313_865_1_31 :
    Nat :=
  ec68313_865_1_26 (nat_lit 1)

@[reducible] noncomputable def ec68313_865_1_35 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec68313_865_1_31

@[reducible] noncomputable def ec68313_865_1_36 :
    Nat :=
  ec68313_865_1_28 ec68313_865_1_2

@[reducible] noncomputable def ec68313_865_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec68313_865_1_29

@[reducible] noncomputable def ec68313_865_1_41 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec68313_865_1_37

@[reducible] noncomputable def ec68313_865_1_53 :
    Nat :=
  Nat.add ec68313_865_1_35 ec68313_865_1_36

@[reducible] noncomputable def ec68313_865_1_198 :
    Nat :=
  ec68313_865_1_5 ec68313_865_1_193

@[reducible] noncomputable def ec68313_865_1_199 :
    Nat :=
  Nat.add ec68313_865_1_146 ec68313_865_1_157

@[reducible] noncomputable def ec68313_865_1_200 :
    Nat :=
  ec68313_865_1_5 ec68313_865_1_199

@[reducible] noncomputable def ec68313_865_1_201 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_45 (ec68313_865_1_70 p) (ec68313_865_1_191 p)

@[reducible] noncomputable def ec68313_865_1_202 :
    Nat :=
  Nat.add ec68313_865_1_156 ec68313_865_1_161

@[reducible] noncomputable def ec68313_865_1_203 :
    Nat :=
  Nat.add ec68313_865_1_163 ec68313_865_1_167

@[reducible] noncomputable def ec68313_865_1_204 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_47 (ec68313_865_1_60 p) (ec68313_865_1_201 p)

@[reducible] noncomputable def ec68313_865_1_205 :
    Nat :=
  Nat.add ec68313_865_1_174 ec68313_865_1_179

@[reducible] noncomputable def ec68313_865_1_206 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_48 ec68313_865_1_10 (ec68313_865_1_204 p)

@[reducible] noncomputable def ec68313_865_1_207 :
    Nat :=
  Nat.add ec68313_865_1_189 ec68313_865_1_160

@[reducible] noncomputable def ec68313_865_1_208 :
    Nat :=
  Nat.add ec68313_865_1_181 ec68313_865_1_182

@[reducible] noncomputable def ec68313_865_1_209 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_52 ec68313_865_1_12 (ec68313_865_1_206 p)

@[reducible] noncomputable def ec68313_865_1_210 :
    Nat :=
  Nat.add ec68313_865_1_168 ec68313_865_1_196

@[reducible] noncomputable def ec68313_865_1_211 :
    Nat :=
  Nat.add ec68313_865_1_155 ec68313_865_1_202

@[reducible] noncomputable def ec68313_865_1_212 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_58 ec68313_865_1_13 (ec68313_865_1_209 p)

@[reducible] noncomputable def ec68313_865_1_213 :
    Nat :=
  Nat.add ec68313_865_1_187 ec68313_865_1_198

@[reducible] noncomputable def ec68313_865_1_214 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_64 (ec68313_865_1_9 p) (ec68313_865_1_212 p)

@[reducible] noncomputable def ec68313_865_1_215 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_71 ec68313_865_1_80 (ec68313_865_1_214 p)

@[reducible] noncomputable def ec68313_865_1_216 :
    Nat :=
  Nat.add ec68313_865_1_184 ec68313_865_1_207

@[reducible] noncomputable def ec68313_865_1_217 :
    Nat :=
  Nat.add ec68313_865_1_175 ec68313_865_1_210

@[reducible] noncomputable def ec68313_865_1_218 :
    Nat :=
  Nat.add ec68313_865_1_197 ec68313_865_1_205

@[reducible] noncomputable def ec68313_865_1_219 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_72 (ec68313_865_1_32 p) (ec68313_865_1_215 p)

@[reducible] noncomputable def ec68313_865_1_220 :
    Nat :=
  Nat.add ec68313_865_1_195 ec68313_865_1_211

@[reducible] noncomputable def ec68313_865_1_221 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_73 (ec68313_865_1_56 p) (ec68313_865_1_219 p)

@[reducible] noncomputable def ec68313_865_1_222 :
    Nat :=
  Nat.add ec68313_865_1_200 ec68313_865_1_213

@[reducible] noncomputable def ec68313_865_1_223 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_75 (ec68313_865_1_57 p) (ec68313_865_1_221 p)

@[reducible] noncomputable def ec68313_865_1_224 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_76 (ec68313_865_1_68 p) (ec68313_865_1_223 p)

@[reducible] noncomputable def ec68313_865_1_225 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_77 (ec68313_865_1_67 p) (ec68313_865_1_224 p)

@[reducible] noncomputable def ec68313_865_1_226 :
    Nat :=
  Nat.add ec68313_865_1_203 ec68313_865_1_218

@[reducible] noncomputable def ec68313_865_1_227 :
    Nat :=
  Nat.add ec68313_865_1_208 ec68313_865_1_216

@[reducible] noncomputable def ec68313_865_1_228 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_79 (ec68313_865_1_33 p) (ec68313_865_1_225 p)

@[reducible] noncomputable def ec68313_865_1_229 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) ec68313_865_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) ec68313_865_1_81 (ec68313_865_1_20 p r) (ec68313_865_1_228 p)

@[reducible] noncomputable def ec68313_865_1_231 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)

@[reducible] noncomputable def ec68313_865_1_244 :
    Nat :=
  Nat.add ec68313_865_1_217 ec68313_865_1_222

@[reducible] noncomputable def ec68313_865_1_245 :
    Nat :=
  Nat.add ec68313_865_1_220 ec68313_865_1_227

@[reducible] noncomputable def ec68313_865_1_246 :
    Nat :=
  Nat.add ec68313_865_1_226 ec68313_865_1_244

@[reducible] noncomputable def ec68313_865_1_422 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_1 p r

end OAI.NumberTheory.ABC.Effective.Fold
end


