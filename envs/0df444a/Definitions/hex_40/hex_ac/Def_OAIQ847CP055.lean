-- Prove2me | Definitions.hex_40.hex_ac.Def_OAIQ847CP055
-- name    : OAIQ847CP055
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T00:46:06.36497+00:00
-- url     : https://prove2.me/theorems/40ac27cc-7de2-5898-9d09-de6f6312f790
-- title:
--   Definitions bundle OAIQ847CP055 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3149 declarations of OpenAI's Lean: 3149 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1003`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1004`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1005`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1006`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1007`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1008`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1009`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1010`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1011`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1012`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1013`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1014`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1016`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1017`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1018`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1019`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1020`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1022`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1023`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1024`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1025`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1026`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1027`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1029`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_103`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1030`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1031`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1032`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1033`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1034`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1035`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1036`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1037`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1038`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1039`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_104`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1041`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1042`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1043`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_1044` and 3109 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean).
--
--   **Imports.** It imports the bundle `OAIQ847CP054` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ847CP056`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_80.hex_fd.Def_OAIQ847CP054

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_4710_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_65

@[reducible] noncomputable def ec60404_4710_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_4

@[reducible] noncomputable def ec60404_4710_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_56

@[reducible] noncomputable def ec60404_4710_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_8

@[reducible] noncomputable def ec60404_4710_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) ec60404_4710_1_7

@[reducible] noncomputable def ec60404_4710_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_4710_1_97

@[reducible] noncomputable def ec60404_4710_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) ec60404_4710_1_25

@[reducible] noncomputable def ec60404_4710_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_81

@[reducible] noncomputable def ec60404_4710_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_82

@[reducible] noncomputable def ec60404_4710_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_4710_1_116

@[reducible] noncomputable def ec60404_4710_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_4710_1_86

@[reducible] noncomputable def ec60404_4710_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) ec60404_4710_1_48

@[reducible] noncomputable def ec60404_4710_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_64

@[reducible] noncomputable def ec60404_4710_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_37

@[reducible] noncomputable def ec60404_4710_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_74

@[reducible] noncomputable def ec60404_4710_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) ec60404_4710_1_126

@[reducible] noncomputable def ec60404_4710_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_112

@[reducible] noncomputable def ec60404_4710_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_66

@[reducible] noncomputable def ec60404_4710_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) ec60404_4710_1_88

@[reducible] noncomputable def ec60404_4710_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_87

@[reducible] noncomputable def ec60404_4710_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_4710_1_41

@[reducible] noncomputable def ec60404_4710_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_28

@[reducible] noncomputable def ec60404_4710_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_29

@[reducible] noncomputable def ec60404_4710_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_104

@[reducible] noncomputable def ec60404_4710_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_72

@[reducible] noncomputable def ec60404_4710_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_46

@[reducible] noncomputable def ec60404_4710_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_123

@[reducible] noncomputable def ec60404_4710_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) ec60404_4710_1_118

@[reducible] noncomputable def ec60404_4710_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) ec60404_4710_1_99

@[reducible] noncomputable def ec60404_4710_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) ec60404_4710_1_110

@[reducible] noncomputable def ec60404_4710_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) ec60404_4710_1_103

@[reducible] noncomputable def ec60404_4710_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_50

@[reducible] noncomputable def ec60404_4710_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_4710_1_0

@[reducible] noncomputable def ec60404_4710_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) ec60404_4710_1_58

@[reducible] noncomputable def ec60404_4710_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_4710_1_106

@[reducible] noncomputable def ec60404_4710_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_63

@[reducible] noncomputable def ec60404_4710_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_196

@[reducible] noncomputable def ec60404_4710_1_225 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_150

@[reducible] noncomputable def ec60404_4710_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_214

@[reducible] noncomputable def ec60404_4710_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_233 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_240 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172

@[reducible] noncomputable def ec60404_4710_1_241 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_242 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_150

@[reducible] noncomputable def ec60404_4710_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175

@[reducible] noncomputable def ec60404_4710_1_245 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172

@[reducible] noncomputable def ec60404_4710_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175

@[reducible] noncomputable def ec60404_4710_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_214

@[reducible] noncomputable def ec60404_4710_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168

@[reducible] noncomputable def ec60404_4710_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168

@[reducible] noncomputable def ec60404_4710_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_196

@[reducible] noncomputable def ec60404_4710_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_190

@[reducible] noncomputable def ec60404_4710_1_262 :
    Nat :=
  ec60404_4710_1_253 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_201

@[reducible] noncomputable def ec60404_4710_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_147

@[reducible] noncomputable def ec60404_4710_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_218

@[reducible] noncomputable def ec60404_4710_1_268 :
    Nat :=
  ec60404_4710_1_257 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_204

@[reducible] noncomputable def ec60404_4710_1_271 :
    Nat :=
  ec60404_4710_1_243 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_272 :
    Nat :=
  ec60404_4710_1_254 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_187

@[reducible] noncomputable def ec60404_4710_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_203

@[reducible] noncomputable def ec60404_4710_1_279 :
    Nat :=
  ec60404_4710_1_247 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_280 :
    Nat :=
  ec60404_4710_1_249 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_283 :
    Nat :=
  ec60404_4710_1_230 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_285 :
    Nat :=
  ec60404_4710_1_241 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_202

@[reducible] noncomputable def ec60404_4710_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_183

@[reducible] noncomputable def ec60404_4710_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) ec60404_4710_1_153

@[reducible] noncomputable def ec60404_4710_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) ec60404_4710_1_209

@[reducible] noncomputable def ec60404_4710_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_213

@[reducible] noncomputable def ec60404_4710_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) ec60404_4710_1_206

@[reducible] noncomputable def ec60404_4710_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) ec60404_4710_1_215

@[reducible] noncomputable def ec60404_4710_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) ec60404_4710_1_208

@[reducible] noncomputable def ec60404_4710_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) ec60404_4710_1_192

@[reducible] noncomputable def ec60404_4710_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_149

@[reducible] noncomputable def ec60404_4710_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) ec60404_4710_1_171

@[reducible] noncomputable def ec60404_4710_1_304 :
    Nat :=
  ec60404_4710_1_226 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_151

@[reducible] noncomputable def ec60404_4710_1_306 :
    Nat :=
  ec60404_4710_1_233 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) ec60404_4710_1_185

@[reducible] noncomputable def ec60404_4710_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_200

@[reducible] noncomputable def ec60404_4710_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) ec60404_4710_1_211

@[reducible] noncomputable def ec60404_4710_1_314 :
    Nat :=
  ec60404_4710_1_245 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_4710_1_216

@[reducible] noncomputable def ec60404_4710_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_4710_1_170

@[reducible] noncomputable def ec60404_4710_1_320 :
    Nat :=
  ec60404_4710_1_240 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_179

@[reducible] noncomputable def ec60404_4710_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_181

@[reducible] noncomputable def ec60404_4710_1_329 :
    Nat :=
  ec60404_4710_1_225 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_330 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) ec60404_4710_1_155

@[reducible] noncomputable def ec60404_4710_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_195

@[reducible] noncomputable def ec60404_4710_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_161

@[reducible] noncomputable def ec60404_4710_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_205

@[reducible] noncomputable def ec60404_4710_1_338 :
    Nat :=
  ec60404_4710_1_242 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_339 :
    Nat :=
  ec60404_4710_1_251 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_162

@[reducible] noncomputable def ec60404_4710_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_4710_1_154

@[reducible] noncomputable def ec60404_4710_1_344 :
    Nat :=
  ec60404_4710_1_246 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_347 :
    Nat :=
  ec60404_4710_1_229 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_354 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_292

@[reducible] noncomputable def ec60404_4710_1_355 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_312

@[reducible] noncomputable def ec60404_4710_1_356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_341

@[reducible] noncomputable def ec60404_4710_1_361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_295

@[reducible] noncomputable def ec60404_4710_1_362 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_312

@[reducible] noncomputable def ec60404_4710_1_363 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_330

@[reducible] noncomputable def ec60404_4710_1_367 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259

@[reducible] noncomputable def ec60404_4710_1_369 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_371 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_289

@[reducible] noncomputable def ec60404_4710_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_319

@[reducible] noncomputable def ec60404_4710_1_374 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_289

@[reducible] noncomputable def ec60404_4710_1_377 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_267

@[reducible] noncomputable def ec60404_4710_1_381 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259

@[reducible] noncomputable def ec60404_4710_1_383 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_330

@[reducible] noncomputable def ec60404_4710_1_386 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_388 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_319

@[reducible] noncomputable def ec60404_4710_1_389 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_288

@[reducible] noncomputable def ec60404_4710_1_391 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_341

@[reducible] noncomputable def ec60404_4710_1_392 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_288

@[reducible] noncomputable def ec60404_4710_1_396 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273

@[reducible] noncomputable def ec60404_4710_1_398 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273

@[reducible] noncomputable def ec60404_4710_1_401 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267

@[reducible] noncomputable def ec60404_4710_1_404 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_292

@[reducible] noncomputable def ec60404_4710_1_407 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_295

@[reducible] noncomputable def ec60404_4710_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_265

@[reducible] noncomputable def ec60404_4710_1_410 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_344

@[reducible] noncomputable def ec60404_4710_1_411 :
    Nat :=
  ec60404_4710_1_374 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_413 :
    Nat :=
  ec60404_4710_1_241 ec60404_4710_1_79

@[reducible] noncomputable def ec60404_4710_1_414 :
    Nat :=
  ec60404_4710_1_396 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_416 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_271

@[reducible] noncomputable def ec60404_4710_1_417 :
    Nat :=
  ec60404_4710_1_230 ec60404_4710_1_89

@[reducible] noncomputable def ec60404_4710_1_418 :
    Nat :=
  ec60404_4710_1_246 ec60404_4710_1_100

@[reducible] noncomputable def ec60404_4710_1_423 :
    Nat :=
  ec60404_4710_1_363 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_424 :
    Nat :=
  ec60404_4710_1_367 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_425 :
    Nat :=
  ec60404_4710_1_377 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_337

@[reducible] noncomputable def ec60404_4710_1_428 :
    Nat :=
  ec60404_4710_1_392 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_435 :
    Nat :=
  ec60404_4710_1_407 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_436 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_306

@[reducible] noncomputable def ec60404_4710_1_439 :
    Nat :=
  ec60404_4710_1_243 ec60404_4710_1_100

@[reducible] noncomputable def ec60404_4710_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) ec60404_4710_1_300

@[reducible] noncomputable def ec60404_4710_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_305

@[reducible] noncomputable def ec60404_4710_1_445 :
    Nat :=
  ec60404_4710_1_240 ec60404_4710_1_19

@[reducible] noncomputable def ec60404_4710_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_327

@[reducible] noncomputable def ec60404_4710_1_450 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_285

@[reducible] noncomputable def ec60404_4710_1_453 :
    Nat :=
  ec60404_4710_1_369 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_455 :
    Nat :=
  ec60404_4710_1_404 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_457 :
    Nat :=
  ec60404_4710_1_254 ec60404_4710_1_116

@[reducible] noncomputable def ec60404_4710_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_4710_1_318

@[reducible] noncomputable def ec60404_4710_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_258

@[reducible] noncomputable def ec60404_4710_1_467 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_320

@[reducible] noncomputable def ec60404_4710_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_335

@[reducible] noncomputable def ec60404_4710_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_340

@[reducible] noncomputable def ec60404_4710_1_471 :
    Nat :=
  ec60404_4710_1_362 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_473 :
    Nat :=
  ec60404_4710_1_356 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_278

@[reducible] noncomputable def ec60404_4710_1_476 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_4710_1_314

@[reducible] noncomputable def ec60404_4710_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) ec60404_4710_1_293

@[reducible] noncomputable def ec60404_4710_1_480 :
    Nat :=
  ec60404_4710_1_389 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_481 :
    Nat :=
  ec60404_4710_1_391 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_482 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_329

@[reducible] noncomputable def ec60404_4710_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_275

@[reducible] noncomputable def ec60404_4710_1_484 :
    Nat :=
  ec60404_4710_1_354 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_297

@[reducible] noncomputable def ec60404_4710_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_325

@[reducible] noncomputable def ec60404_4710_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) ec60404_4710_1_308

@[reducible] noncomputable def ec60404_4710_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) ec60404_4710_1_294

@[reducible] noncomputable def ec60404_4710_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_287

@[reducible] noncomputable def ec60404_4710_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_290

@[reducible] noncomputable def ec60404_4710_1_500 :
    Nat :=
  ec60404_4710_1_381 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_286

@[reducible] noncomputable def ec60404_4710_1_506 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_4710_1_280

@[reducible] noncomputable def ec60404_4710_1_507 :
    Nat :=
  ec60404_4710_1_388 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_508 :
    Nat :=
  ec60404_4710_1_361 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_311

@[reducible] noncomputable def ec60404_4710_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_264

@[reducible] noncomputable def ec60404_4710_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_270

@[reducible] noncomputable def ec60404_4710_1_517 :
    Nat :=
  ec60404_4710_1_401 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_331

@[reducible] noncomputable def ec60404_4710_1_522 :
    Nat :=
  ec60404_4710_1_233 ec60404_4710_1_89

@[reducible] noncomputable def ec60404_4710_1_523 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_459

@[reducible] noncomputable def ec60404_4710_1_524 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466

@[reducible] noncomputable def ec60404_4710_1_526 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_495

@[reducible] noncomputable def ec60404_4710_1_527 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_441

@[reducible] noncomputable def ec60404_4710_1_529 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_491

@[reducible] noncomputable def ec60404_4710_1_530 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_459

@[reducible] noncomputable def ec60404_4710_1_533 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_453

@[reducible] noncomputable def ec60404_4710_1_534 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491

@[reducible] noncomputable def ec60404_4710_1_535 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449

@[reducible] noncomputable def ec60404_4710_1_536 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_441

@[reducible] noncomputable def ec60404_4710_1_537 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_500

@[reducible] noncomputable def ec60404_4710_1_538 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466

@[reducible] noncomputable def ec60404_4710_1_540 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474

@[reducible] noncomputable def ec60404_4710_1_541 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_474

@[reducible] noncomputable def ec60404_4710_1_542 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449

@[reducible] noncomputable def ec60404_4710_1_543 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_495

@[reducible] noncomputable def ec60404_4710_1_546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) ec60404_4710_1_478

@[reducible] noncomputable def ec60404_4710_1_548 :
    Nat :=
  ec60404_4710_1_392 ec60404_4710_1_7

@[reducible] noncomputable def ec60404_4710_1_551 :
    Nat :=
  ec60404_4710_1_367 ec60404_4710_1_79

@[reducible] noncomputable def ec60404_4710_1_555 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_522

@[reducible] noncomputable def ec60404_4710_1_557 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_439

@[reducible] noncomputable def ec60404_4710_1_558 :
    Nat :=
  ec60404_4710_1_388 ec60404_4710_1_86

@[reducible] noncomputable def ec60404_4710_1_559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) ec60404_4710_1_493

@[reducible] noncomputable def ec60404_4710_1_560 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_428

@[reducible] noncomputable def ec60404_4710_1_562 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_4710_1_507

@[reducible] noncomputable def ec60404_4710_1_563 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_457

@[reducible] noncomputable def ec60404_4710_1_566 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_424

@[reducible] noncomputable def ec60404_4710_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_442

@[reducible] noncomputable def ec60404_4710_1_569 :
    Nat :=
  ec60404_4710_1_396 ec60404_4710_1_36

@[reducible] noncomputable def ec60404_4710_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_499

@[reducible] noncomputable def ec60404_4710_1_575 :
    Nat :=
  Nat.mul (nat_lit 26667689932512622026432708608) ec60404_4710_1_425

@[reducible] noncomputable def ec60404_4710_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_461

@[reducible] noncomputable def ec60404_4710_1_578 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_517

@[reducible] noncomputable def ec60404_4710_1_579 :
    Nat :=
  ec60404_4710_1_369 ec60404_4710_1_84

@[reducible] noncomputable def ec60404_4710_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_516

@[reducible] noncomputable def ec60404_4710_1_582 :
    Nat :=
  Nat.mul (nat_lit 6196951987750174720) ec60404_4710_1_480

@[reducible] noncomputable def ec60404_4710_1_583 :
    Nat :=
  ec60404_4710_1_534 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_458

@[reducible] noncomputable def ec60404_4710_1_589 :
    Nat :=
  ec60404_4710_1_543 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_469

@[reducible] noncomputable def ec60404_4710_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_470

@[reducible] noncomputable def ec60404_4710_1_592 :
    Nat :=
  ec60404_4710_1_398 ec60404_4710_1_36

@[reducible] noncomputable def ec60404_4710_1_595 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_508

@[reducible] noncomputable def ec60404_4710_1_600 :
    Nat :=
  ec60404_4710_1_536 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_503

@[reducible] noncomputable def ec60404_4710_1_606 :
    Nat :=
  ec60404_4710_1_383 ec60404_4710_1_25

@[reducible] noncomputable def ec60404_4710_1_608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_475

@[reducible] noncomputable def ec60404_4710_1_615 :
    Nat :=
  ec60404_4710_1_386 ec60404_4710_1_84

@[reducible] noncomputable def ec60404_4710_1_618 :
    Nat :=
  Nat.mul (nat_lit 406123445469195449401344) ec60404_4710_1_455

@[reducible] noncomputable def ec60404_4710_1_619 :
    Nat :=
  ec60404_4710_1_381 ec60404_4710_1_79

@[reducible] noncomputable def ec60404_4710_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_466

@[reducible] noncomputable def ec60404_4710_1_622 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_481

@[reducible] noncomputable def ec60404_4710_1_623 :
    Nat :=
  ec60404_4710_1_356 ec60404_4710_1_97

@[reducible] noncomputable def ec60404_4710_1_624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_409

@[reducible] noncomputable def ec60404_4710_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_513

@[reducible] noncomputable def ec60404_4710_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_514

@[reducible] noncomputable def ec60404_4710_1_627 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_426

@[reducible] noncomputable def ec60404_4710_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_519

@[reducible] noncomputable def ec60404_4710_1_638 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_473

@[reducible] noncomputable def ec60404_4710_1_639 :
    Nat :=
  ec60404_4710_1_523 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_496

@[reducible] noncomputable def ec60404_4710_1_644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_489

@[reducible] noncomputable def ec60404_4710_1_645 :
    Nat :=
  ec60404_4710_1_535 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_652 :
    Nat :=
  ec60404_4710_1_354 ec60404_4710_1_118

@[reducible] noncomputable def ec60404_4710_1_653 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec60404_4710_1_471

@[reducible] noncomputable def ec60404_4710_1_655 :
    Nat :=
  ec60404_4710_1_355 ec60404_4710_1_103

@[reducible] noncomputable def ec60404_4710_1_656 :
    Nat :=
  ec60404_4710_1_371 ec60404_4710_1_110

@[reducible] noncomputable def ec60404_4710_1_657 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_414

@[reducible] noncomputable def ec60404_4710_1_660 :
    Nat :=
  ec60404_4710_1_361 ec60404_4710_1_88

@[reducible] noncomputable def ec60404_4710_1_661 :
    Nat :=
  ec60404_4710_1_524 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_448

@[reducible] noncomputable def ec60404_4710_1_667 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_484

@[reducible] noncomputable def ec60404_4710_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_483

@[reducible] noncomputable def ec60404_4710_1_670 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_418

@[reducible] noncomputable def ec60404_4710_1_676 :
    Nat :=
  ec60404_4710_1_377 ec60404_4710_1_63

@[reducible] noncomputable def ec60404_4710_1_679 :
    Nat :=
  ec60404_4710_1_372 ec60404_4710_1_86

@[reducible] noncomputable def ec60404_4710_1_680 :
    Nat :=
  Nat.mul (nat_lit 5909873950720) ec60404_4710_1_411

@[reducible] noncomputable def ec60404_4710_1_681 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec60404_4710_1_423

@[reducible] noncomputable def ec60404_4710_1_682 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_413

@[reducible] noncomputable def ec60404_4710_1_684 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_488

@[reducible] noncomputable def ec60404_4710_1_687 :
    Nat :=
  Nat.mul (nat_lit 90177536) ec60404_4710_1_435

@[reducible] noncomputable def ec60404_4710_1_688 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_445

@[reducible] noncomputable def ec60404_4710_1_690 :
    Nat :=
  ec60404_4710_1_540 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_692 :
    Nat :=
  ec60404_4710_1_542 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_695 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_661

@[reducible] noncomputable def ec60404_4710_1_699 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_690

@[reducible] noncomputable def ec60404_4710_1_702 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_546

@[reducible] noncomputable def ec60404_4710_1_703 :
    Nat :=
  ec60404_4710_1_95 ec60404_4710_1_410

@[reducible] noncomputable def ec60404_4710_1_705 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546

@[reducible] noncomputable def ec60404_4710_1_706 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_621

@[reducible] noncomputable def ec60404_4710_1_707 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_619

@[reducible] noncomputable def ec60404_4710_1_708 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37)) ec60404_4710_1_467

@[reducible] noncomputable def ec60404_4710_1_710 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_621

@[reducible] noncomputable def ec60404_4710_1_712 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_566

@[reducible] noncomputable def ec60404_4710_1_713 :
    Nat :=
  ec60404_4710_1_121 ec60404_4710_1_450

@[reducible] noncomputable def ec60404_4710_1_716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_572

@[reducible] noncomputable def ec60404_4710_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_624

@[reducible] noncomputable def ec60404_4710_1_718 :
    Nat :=
  ec60404_4710_1_381 ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_719 :
    Nat :=
  ec60404_4710_1_398 ec60404_4710_1_221

@[reducible] noncomputable def ec60404_4710_1_721 :
    Nat :=
  Nat.mul (nat_lit 26615706122269192971965431808) ec60404_4710_1_583

@[reducible] noncomputable def ec60404_4710_1_722 :
    Nat :=
  ec60404_4710_1_705 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_601

@[reducible] noncomputable def ec60404_4710_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_627

@[reducible] noncomputable def ec60404_4710_1_726 :
    Nat :=
  ec60404_4710_1_401 ec60404_4710_1_218

@[reducible] noncomputable def ec60404_4710_1_727 :
    Nat :=
  ec60404_4710_1_536 ec60404_4710_1_48

@[reducible] noncomputable def ec60404_4710_1_728 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_628

@[reducible] noncomputable def ec60404_4710_1_729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_684

@[reducible] noncomputable def ec60404_4710_1_732 :
    Nat :=
  ec60404_4710_1_538 ec60404_4710_1_89

@[reducible] noncomputable def ec60404_4710_1_734 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_551

@[reducible] noncomputable def ec60404_4710_1_735 :
    Nat :=
  ec60404_4710_1_377 ec60404_4710_1_218

@[reducible] noncomputable def ec60404_4710_1_736 :
    Nat :=
  Nat.mul (nat_lit 51983810243429054467276800) ec60404_4710_1_583

@[reducible] noncomputable def ec60404_4710_1_737 :
    Nat :=
  ec60404_4710_1_391 ec60404_4710_1_154

@[reducible] noncomputable def ec60404_4710_1_738 :
    Nat :=
  ec60404_4710_1_386 ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_739 :
    Nat :=
  ec60404_4710_1_354 ec60404_4710_1_206

@[reducible] noncomputable def ec60404_4710_1_741 :
    Nat :=
  ec60404_4710_1_356 ec60404_4710_1_154

@[reducible] noncomputable def ec60404_4710_1_743 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_641

@[reducible] noncomputable def ec60404_4710_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) ec60404_4710_1_559

@[reducible] noncomputable def ec60404_4710_1_745 :
    Nat :=
  ec60404_4710_1_404 ec60404_4710_1_206

@[reducible] noncomputable def ec60404_4710_1_747 :
    Nat :=
  ec60404_4710_1_706 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_748 :
    Nat :=
  ec60404_4710_1_535 ec60404_4710_1_117

@[reducible] noncomputable def ec60404_4710_1_750 :
    Nat :=
  ec60404_4710_1_374 ec60404_4710_1_209

@[reducible] noncomputable def ec60404_4710_1_751 :
    Nat :=
  ec60404_4710_1_526 ec60404_4710_1_101

@[reducible] noncomputable def ec60404_4710_1_752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_608

@[reducible] noncomputable def ec60404_4710_1_753 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_679

@[reducible] noncomputable def ec60404_4710_1_754 :
    Nat :=
  ec60404_4710_1_710 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_755 :
    Nat :=
  ec60404_4710_1_392 ec60404_4710_1_153

@[reducible] noncomputable def ec60404_4710_1_756 :
    Nat :=
  ec60404_4710_1_542 ec60404_4710_1_117

@[reducible] noncomputable def ec60404_4710_1_757 :
    Nat :=
  ec60404_4710_1_527 ec60404_4710_1_48

@[reducible] noncomputable def ec60404_4710_1_758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_580

@[reducible] noncomputable def ec60404_4710_1_759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_577

@[reducible] noncomputable def ec60404_4710_1_760 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec60404_4710_1_692

@[reducible] noncomputable def ec60404_4710_1_761 :
    Nat :=
  ec60404_4710_1_534 ec60404_4710_1_126

@[reducible] noncomputable def ec60404_4710_1_762 :
    Nat :=
  ec60404_4710_1_541 ec60404_4710_1_84

@[reducible] noncomputable def ec60404_4710_1_763 :
    Nat :=
  ec60404_4710_1_363 ec60404_4710_1_155

@[reducible] noncomputable def ec60404_4710_1_764 :
    Nat :=
  ec60404_4710_1_371 ec60404_4710_1_209

@[reducible] noncomputable def ec60404_4710_1_765 :
    Nat :=
  Nat.mul (nat_lit 26615706122269192971965431808) ec60404_4710_1_600

@[reducible] noncomputable def ec60404_4710_1_766 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_639

@[reducible] noncomputable def ec60404_4710_1_767 :
    Nat :=
  ec60404_4710_1_529 ec60404_4710_1_126

@[reducible] noncomputable def ec60404_4710_1_768 :
    Nat :=
  ec60404_4710_1_372 ec60404_4710_1_170

@[reducible] noncomputable def ec60404_4710_1_769 :
    Nat :=
  ec60404_4710_1_362 ec60404_4710_1_211

@[reducible] noncomputable def ec60404_4710_1_770 :
    Nat :=
  ec60404_4710_1_543 ec60404_4710_1_101

@[reducible] noncomputable def ec60404_4710_1_771 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_568

@[reducible] noncomputable def ec60404_4710_1_772 :
    Nat :=
  ec60404_4710_1_367 ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_774 :
    Nat :=
  ec60404_4710_1_389 ec60404_4710_1_153

@[reducible] noncomputable def ec60404_4710_1_775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_666

@[reducible] noncomputable def ec60404_4710_1_777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_590

@[reducible] noncomputable def ec60404_4710_1_778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_591

@[reducible] noncomputable def ec60404_4710_1_780 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_645

@[reducible] noncomputable def ec60404_4710_1_781 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_625

@[reducible] noncomputable def ec60404_4710_1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_626

@[reducible] noncomputable def ec60404_4710_1_783 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_4710_1_645

@[reducible] noncomputable def ec60404_4710_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_669

@[reducible] noncomputable def ec60404_4710_1_785 :
    Nat :=
  ec60404_4710_1_355 ec60404_4710_1_211

@[reducible] noncomputable def ec60404_4710_1_786 :
    Nat :=
  ec60404_4710_1_530 ec60404_4710_1_106

@[reducible] noncomputable def ec60404_4710_1_787 :
    Nat :=
  ec60404_4710_1_540 ec60404_4710_1_84

@[reducible] noncomputable def ec60404_4710_1_789 :
    Nat :=
  ec60404_4710_1_407 ec60404_4710_1_192

@[reducible] noncomputable def ec60404_4710_1_790 :
    Nat :=
  ec60404_4710_1_369 ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_791 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_588

@[reducible] noncomputable def ec60404_4710_1_793 :
    Nat :=
  ec60404_4710_1_702 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_794 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_569

@[reducible] noncomputable def ec60404_4710_1_795 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_644

@[reducible] noncomputable def ec60404_4710_1_796 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_4710_1_589

@[reducible] noncomputable def ec60404_4710_1_797 :
    Nat :=
  ec60404_4710_1_383 ec60404_4710_1_155

@[reducible] noncomputable def ec60404_4710_1_798 :
    Nat :=
  ec60404_4710_1_361 ec60404_4710_1_192

@[reducible] noncomputable def ec60404_4710_1_799 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_718

@[reducible] noncomputable def ec60404_4710_1_801 :
    Nat :=
  ec60404_4710_1_95 ec60404_4710_1_670

@[reducible] noncomputable def ec60404_4710_1_805 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_796

@[reducible] noncomputable def ec60404_4710_1_806 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_734

@[reducible] noncomputable def ec60404_4710_1_809 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_748

@[reducible] noncomputable def ec60404_4710_1_810 :
    Nat :=
  ec60404_4710_1_542 ec60404_4710_1_188

@[reducible] noncomputable def ec60404_4710_1_811 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_774

@[reducible] noncomputable def ec60404_4710_1_812 :
    Nat :=
  ec60404_4710_1_535 ec60404_4710_1_188

@[reducible] noncomputable def ec60404_4710_1_815 :
    Nat :=
  ec60404_4710_1_527 ec60404_4710_1_171

@[reducible] noncomputable def ec60404_4710_1_816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_717

@[reducible] noncomputable def ec60404_4710_1_817 :
    Nat :=
  ec60404_4710_1_538 ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_818 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_4710_1_748

@[reducible] noncomputable def ec60404_4710_1_819 :
    Nat :=
  ec60404_4710_1_524 ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_820 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_745

@[reducible] noncomputable def ec60404_4710_1_821 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_728

@[reducible] noncomputable def ec60404_4710_1_822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_729

@[reducible] noncomputable def ec60404_4710_1_823 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_737

@[reducible] noncomputable def ec60404_4710_1_825 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_775

@[reducible] noncomputable def ec60404_4710_1_826 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_759

@[reducible] noncomputable def ec60404_4710_1_827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_758

@[reducible] noncomputable def ec60404_4710_1_828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_771

@[reducible] noncomputable def ec60404_4710_1_829 :
    Nat :=
  ec60404_4710_1_702 ec60404_4710_1_58

@[reducible] noncomputable def ec60404_4710_1_830 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_793

@[reducible] noncomputable def ec60404_4710_1_831 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_769

@[reducible] noncomputable def ec60404_4710_1_832 :
    Nat :=
  ec60404_4710_1_529 ec60404_4710_1_185

@[reducible] noncomputable def ec60404_4710_1_833 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_735

@[reducible] noncomputable def ec60404_4710_1_834 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_751

@[reducible] noncomputable def ec60404_4710_1_835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_781

@[reducible] noncomputable def ec60404_4710_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_782

@[reducible] noncomputable def ec60404_4710_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_716

@[reducible] noncomputable def ec60404_4710_1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_784

@[reducible] noncomputable def ec60404_4710_1_839 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_722

@[reducible] noncomputable def ec60404_4710_1_840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_752

@[reducible] noncomputable def ec60404_4710_1_841 :
    Nat :=
  ec60404_4710_1_523 ec60404_4710_1_216

@[reducible] noncomputable def ec60404_4710_1_842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_725

@[reducible] noncomputable def ec60404_4710_1_843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_795

@[reducible] noncomputable def ec60404_4710_1_844 :
    Nat :=
  ec60404_4710_1_710 ec60404_4710_1_89

@[reducible] noncomputable def ec60404_4710_1_845 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_722

@[reducible] noncomputable def ec60404_4710_1_846 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_747

@[reducible] noncomputable def ec60404_4710_1_848 :
    Nat :=
  ec60404_4710_1_541 ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_777

@[reducible] noncomputable def ec60404_4710_1_851 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_718

@[reducible] noncomputable def ec60404_4710_1_852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_743

@[reducible] noncomputable def ec60404_4710_1_853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) ec60404_4710_1_744

@[reducible] noncomputable def ec60404_4710_1_854 :
    Nat :=
  ec60404_4710_1_526 ec60404_4710_1_186

@[reducible] noncomputable def ec60404_4710_1_855 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_772

@[reducible] noncomputable def ec60404_4710_1_856 :
    Nat :=
  ec60404_4710_1_540 ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_857 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_724

@[reducible] noncomputable def ec60404_4710_1_859 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec60404_4710_1_756

@[reducible] noncomputable def ec60404_4710_1_860 :
    Nat :=
  ec60404_4710_1_530 ec60404_4710_1_216

@[reducible] noncomputable def ec60404_4710_1_861 :
    Nat :=
  ec60404_4710_1_534 ec60404_4710_1_185

@[reducible] noncomputable def ec60404_4710_1_862 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_778

@[reducible] noncomputable def ec60404_4710_1_865 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_789

@[reducible] noncomputable def ec60404_4710_1_867 :
    Nat :=
  ec60404_4710_1_543 ec60404_4710_1_186

@[reducible] noncomputable def ec60404_4710_1_869 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_750

@[reducible] noncomputable def ec60404_4710_1_870 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_763

@[reducible] noncomputable def ec60404_4710_1_871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_791

@[reducible] noncomputable def ec60404_4710_1_873 :
    Nat :=
  Nat.add ec60404_4710_1_756 (nat_lit 0)

@[reducible] noncomputable def ec60404_4710_1_875 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_722

@[reducible] noncomputable def ec60404_4710_1_876 :
    Nat :=
  ec60404_4710_1_119 ec60404_4710_1_780

@[reducible] noncomputable def ec60404_4710_1_879 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_853

@[reducible] noncomputable def ec60404_4710_1_881 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_855

@[reducible] noncomputable def ec60404_4710_1_882 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_853

@[reducible] noncomputable def ec60404_4710_1_883 :
    Nat :=
  ec60404_4710_1_705 ec60404_4710_1_215

@[reducible] noncomputable def ec60404_4710_1_885 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_871

@[reducible] noncomputable def ec60404_4710_1_886 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_821

@[reducible] noncomputable def ec60404_4710_1_887 :
    Nat :=
  ec60404_4710_1_538 ec60404_4710_1_350

@[reducible] noncomputable def ec60404_4710_1_888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_840

@[reducible] noncomputable def ec60404_4710_1_889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_835

@[reducible] noncomputable def ec60404_4710_1_890 :
    Nat :=
  ec60404_4710_1_879 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_891 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_854

@[reducible] noncomputable def ec60404_4710_1_892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_836

@[reducible] noncomputable def ec60404_4710_1_893 :
    Nat :=
  ec60404_4710_1_530 ec60404_4710_1_318

@[reducible] noncomputable def ec60404_4710_1_895 :
    Nat :=
  ec60404_4710_1_706 ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_857

@[reducible] noncomputable def ec60404_4710_1_897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_862

@[reducible] noncomputable def ec60404_4710_1_899 :
    Nat :=
  ec60404_4710_1_529 ec60404_4710_1_308

@[reducible] noncomputable def ec60404_4710_1_900 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_816

@[reducible] noncomputable def ec60404_4710_1_901 :
    Nat :=
  ec60404_4710_1_543 ec60404_4710_1_309

@[reducible] noncomputable def ec60404_4710_1_902 :
    Nat :=
  ec60404_4710_1_882 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_904 :
    Nat :=
  ec60404_4710_1_535 ec60404_4710_1_298

@[reducible] noncomputable def ec60404_4710_1_906 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_837

@[reducible] noncomputable def ec60404_4710_1_907 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_826

@[reducible] noncomputable def ec60404_4710_1_908 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_827

@[reducible] noncomputable def ec60404_4710_1_909 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_843

@[reducible] noncomputable def ec60404_4710_1_910 :
    Nat :=
  ec60404_4710_1_526 ec60404_4710_1_309

@[reducible] noncomputable def ec60404_4710_1_911 :
    Nat :=
  ec60404_4710_1_542 ec60404_4710_1_298

@[reducible] noncomputable def ec60404_4710_1_913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_828

@[reducible] noncomputable def ec60404_4710_1_914 :
    Nat :=
  ec60404_4710_1_541 ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_916 :
    Nat :=
  ec60404_4710_1_524 ec60404_4710_1_350

@[reducible] noncomputable def ec60404_4710_1_917 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_4710_1_810

@[reducible] noncomputable def ec60404_4710_1_919 :
    Nat :=
  ec60404_4710_1_523 ec60404_4710_1_318

@[reducible] noncomputable def ec60404_4710_1_921 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_842

@[reducible] noncomputable def ec60404_4710_1_922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_825

@[reducible] noncomputable def ec60404_4710_1_924 :
    Nat :=
  ec60404_4710_1_536 ec60404_4710_1_300

@[reducible] noncomputable def ec60404_4710_1_925 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_822

@[reducible] noncomputable def ec60404_4710_1_926 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_838

@[reducible] noncomputable def ec60404_4710_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_852

@[reducible] noncomputable def ec60404_4710_1_928 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_854

@[reducible] noncomputable def ec60404_4710_1_929 :
    Nat :=
  ec60404_4710_1_527 ec60404_4710_1_300

@[reducible] noncomputable def ec60404_4710_1_930 :
    Nat :=
  Nat.add ec60404_4710_1_810 (nat_lit 0)

@[reducible] noncomputable def ec60404_4710_1_931 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_829

@[reducible] noncomputable def ec60404_4710_1_933 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_849

@[reducible] noncomputable def ec60404_4710_1_935 :
    Nat :=
  ec60404_4710_1_540 ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_937 :
    Nat :=
  ec60404_4710_1_119 ec60404_4710_1_809

@[reducible] noncomputable def ec60404_4710_1_938 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_834

@[reducible] noncomputable def ec60404_4710_1_941 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1269372110595360632340479859)) ec60404_4710_1_875

@[reducible] noncomputable def ec60404_4710_1_942 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_873

@[reducible] noncomputable def ec60404_4710_1_943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_909

@[reducible] noncomputable def ec60404_4710_1_944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_927

@[reducible] noncomputable def ec60404_4710_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_888

@[reducible] noncomputable def ec60404_4710_1_946 :
    Nat :=
  Nat.add ec60404_4710_1_417 ec60404_4710_1_436

@[reducible] noncomputable def ec60404_4710_1_947 :
    Nat :=
  ec60404_4710_1_710 ec60404_4710_1_350

@[reducible] noncomputable def ec60404_4710_1_948 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_902

@[reducible] noncomputable def ec60404_4710_1_949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_907

@[reducible] noncomputable def ec60404_4710_1_950 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_890

@[reducible] noncomputable def ec60404_4710_1_951 :
    Nat :=
  Nat.add ec60404_4710_1_329 ec60404_4710_1_682

@[reducible] noncomputable def ec60404_4710_1_952 :
    Nat :=
  ec60404_4710_1_705 ec60404_4710_1_293

@[reducible] noncomputable def ec60404_4710_1_953 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_910

@[reducible] noncomputable def ec60404_4710_1_954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_889

@[reducible] noncomputable def ec60404_4710_1_955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_892

@[reducible] noncomputable def ec60404_4710_1_956 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_886

@[reducible] noncomputable def ec60404_4710_1_957 :
    Nat :=
  Nat.add ec60404_4710_1_482 ec60404_4710_1_413

@[reducible] noncomputable def ec60404_4710_1_959 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_921

@[reducible] noncomputable def ec60404_4710_1_962 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_896

@[reducible] noncomputable def ec60404_4710_1_963 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_900

@[reducible] noncomputable def ec60404_4710_1_964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_926

@[reducible] noncomputable def ec60404_4710_1_965 :
    Nat :=
  ec60404_4710_1_706 ec60404_4710_1_350

@[reducible] noncomputable def ec60404_4710_1_966 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_913

@[reducible] noncomputable def ec60404_4710_1_969 :
    Nat :=
  Nat.add ec60404_4710_1_416 ec60404_4710_1_418

@[reducible] noncomputable def ec60404_4710_1_970 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_4710_1_911

@[reducible] noncomputable def ec60404_4710_1_972 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_906

@[reducible] noncomputable def ec60404_4710_1_973 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_925

@[reducible] noncomputable def ec60404_4710_1_974 :
    Nat :=
  Nat.add ec60404_4710_1_557 ec60404_4710_1_344

@[reducible] noncomputable def ec60404_4710_1_975 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_908

@[reducible] noncomputable def ec60404_4710_1_976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_885

@[reducible] noncomputable def ec60404_4710_1_977 :
    Nat :=
  ec60404_4710_1_702 ec60404_4710_1_293

@[reducible] noncomputable def ec60404_4710_1_978 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_929

@[reducible] noncomputable def ec60404_4710_1_979 :
    Nat :=
  ec60404_4710_1_882 ec60404_4710_1_99

@[reducible] noncomputable def ec60404_4710_1_981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_933

@[reducible] noncomputable def ec60404_4710_1_982 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_922

@[reducible] noncomputable def ec60404_4710_1_983 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_890

@[reducible] noncomputable def ec60404_4710_1_986 :
    Nat :=
  Nat.mul (nat_lit 64) ec60404_4710_1_904

@[reducible] noncomputable def ec60404_4710_1_990 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_890

@[reducible] noncomputable def ec60404_4710_1_991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_897

@[reducible] noncomputable def ec60404_4710_1_993 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_891

@[reducible] noncomputable def ec60404_4710_1_994 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_930

@[reducible] noncomputable def ec60404_4710_1_999 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_952

@[reducible] noncomputable def ec60404_4710_1_1003 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_976

@[reducible] noncomputable def ec60404_4710_1_1004 :
    Nat :=
  ec60404_4710_1_710 ec60404_4710_1_466

@[reducible] noncomputable def ec60404_4710_1_1005 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_963

@[reducible] noncomputable def ec60404_4710_1_1006 :
    Nat :=
  Nat.add ec60404_4710_1_551 ec60404_4710_1_500

@[reducible] noncomputable def ec60404_4710_1_1007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_943

@[reducible] noncomputable def ec60404_4710_1_1008 :
    Nat :=
  ec60404_4710_1_705 ec60404_4710_1_478

@[reducible] noncomputable def ec60404_4710_1_1009 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_956

@[reducible] noncomputable def ec60404_4710_1_1010 :
    Nat :=
  ec60404_4710_1_882 ec60404_4710_1_208

@[reducible] noncomputable def ec60404_4710_1_1011 :
    Nat :=
  Nat.add ec60404_4710_1_476 ec60404_4710_1_688

@[reducible] noncomputable def ec60404_4710_1_1012 :
    Nat :=
  ec60404_4710_1_706 ec60404_4710_1_466

@[reducible] noncomputable def ec60404_4710_1_1013 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (j : Nat) ↦ ec60404_4710_1_90 (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_1014 :
    Nat :=
  ec60404_4710_1_707 ec60404_4710_1_500

@[reducible] noncomputable def ec60404_4710_1_1016 :
    Nat :=
  Nat.add ec60404_4710_1_506 ec60404_4710_1_563

@[reducible] noncomputable def ec60404_4710_1_1017 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_945

@[reducible] noncomputable def ec60404_4710_1_1018 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (j : Nat) ↦ ec60404_4710_1_108 (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_4710_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_954

@[reducible] noncomputable def ec60404_4710_1_1020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) ec60404_4710_1_962

@[reducible] noncomputable def ec60404_4710_1_1022 :
    Nat :=
  ec60404_4710_1_702 ec60404_4710_1_478

@[reducible] noncomputable def ec60404_4710_1_1023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_972

@[reducible] noncomputable def ec60404_4710_1_1024 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_981

@[reducible] noncomputable def ec60404_4710_1_1025 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_991

@[reducible] noncomputable def ec60404_4710_1_1026 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_955

@[reducible] noncomputable def ec60404_4710_1_1027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_973

@[reducible] noncomputable def ec60404_4710_1_1029 :
    Nat :=
  Nat.add ec60404_4710_1_424 ec60404_4710_1_551

@[reducible] noncomputable def ec60404_4710_1_1030 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_966

@[reducible] noncomputable def ec60404_4710_1_1031 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_944

@[reducible] noncomputable def ec60404_4710_1_1032 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_949

@[reducible] noncomputable def ec60404_4710_1_1033 :
    Nat :=
  ec60404_4710_1_537 ec60404_4710_1_619

@[reducible] noncomputable def ec60404_4710_1_1034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_964

@[reducible] noncomputable def ec60404_4710_1_1035 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_982

@[reducible] noncomputable def ec60404_4710_1_1036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_975

@[reducible] noncomputable def ec60404_4710_1_1037 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_977

@[reducible] noncomputable def ec60404_4710_1_1038 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_959

@[reducible] noncomputable def ec60404_4710_1_1039 :
    Nat :=
  ec60404_4710_1_879 ec60404_4710_1_208

@[reducible] noncomputable def ec60404_4710_1_1041 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1020

@[reducible] noncomputable def ec60404_4710_1_1042 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1020

@[reducible] noncomputable def ec60404_4710_1_1043 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (j : Nat) ↦ ec60404_4710_1_434 j ec60404_4710_1_776

@[reducible] noncomputable def ec60404_4710_1_1044 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1299595256085726361681919859)) ec60404_4710_1_990

@[reducible] noncomputable def ec60404_4710_1_1047 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_101) :=
  fun (D : Nat) ↦ ec60404_4710_1_189 (ec60404_4710_1_244 D) ec60404_4710_1_629

@[reducible] noncomputable def ec60404_4710_1_1048 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1023

@[reducible] noncomputable def ec60404_4710_1_1049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1025

@[reducible] noncomputable def ec60404_4710_1_1050 :
    Nat :=
  Nat.add ec60404_4710_1_652 ec60404_4710_1_667

@[reducible] noncomputable def ec60404_4710_1_1051 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1036

@[reducible] noncomputable def ec60404_4710_1_1052 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1007

@[reducible] noncomputable def ec60404_4710_1_1053 :
    Nat :=
  Nat.add ec60404_4710_1_548 ec60404_4710_1_560

@[reducible] noncomputable def ec60404_4710_1_1054 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_1039

@[reducible] noncomputable def ec60404_4710_1_1056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1017

@[reducible] noncomputable def ec60404_4710_1_1058 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1010

@[reducible] noncomputable def ec60404_4710_1_1060 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1009

@[reducible] noncomputable def ec60404_4710_1_1061 :
    Nat :=
  Nat.add ec60404_4710_1_676 ec60404_4710_1_578

@[reducible] noncomputable def ec60404_4710_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1027

@[reducible] noncomputable def ec60404_4710_1_1064 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1005

@[reducible] noncomputable def ec60404_4710_1_1066 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1022

@[reducible] noncomputable def ec60404_4710_1_1067 :
    Nat :=
  ec60404_4710_1_879 ec60404_4710_1_294

@[reducible] noncomputable def ec60404_4710_1_1068 :
    Nat :=
  Nat.add ec60404_4710_1_660 ec60404_4710_1_595

@[reducible] noncomputable def ec60404_4710_1_1070 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1024

@[reducible] noncomputable def ec60404_4710_1_1071 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_4710_1_1038

@[reducible] noncomputable def ec60404_4710_1_1072 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1002

@[reducible] noncomputable def ec60404_4710_1_1073 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (R : Real) ↦ ec60404_4710_1_90 (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_1074 :
    Nat :=
  Nat.add ec60404_4710_1_623 ec60404_4710_1_638

@[reducible] noncomputable def ec60404_4710_1_1075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_1031

@[reducible] noncomputable def ec60404_4710_1_1076 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1019

@[reducible] noncomputable def ec60404_4710_1_1077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1026

@[reducible] noncomputable def ec60404_4710_1_1078 :
    Nat :=
  ec60404_4710_1_882 ec60404_4710_1_294

@[reducible] noncomputable def ec60404_4710_1_1081 :
    Nat :=
  Nat.add ec60404_4710_1_657 ec60404_4710_1_592

@[reducible] noncomputable def ec60404_4710_1_1083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1035

@[reducible] noncomputable def ec60404_4710_1_1084 :
    Nat :=
  ec60404_4710_1_1041 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1085 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1003

@[reducible] noncomputable def ec60404_4710_1_1087 :
    Nat :=
  ec60404_4710_1_1042 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec60404_4710_1_1032

@[reducible] noncomputable def ec60404_4710_1_1089 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1030

@[reducible] noncomputable def ec60404_4710_1_1090 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1034

@[reducible] noncomputable def ec60404_4710_1_1092 :
    Nat :=
  ec60404_4710_1_121 ec60404_4710_1_1011

@[reducible] noncomputable def ec60404_4710_1_1093 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_117) :=
  ec60404_4710_1_212 ec60404_4710_1_364 ec60404_4710_1_693

@[reducible] noncomputable def ec60404_4710_1_1094 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_84) :=
  ec60404_4710_1_210 ec60404_4710_1_365 ec60404_4710_1_640

@[reducible] noncomputable def ec60404_4710_1_1095 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_8 ec60404_4710_1_364 ec60404_4710_1_576

@[reducible] noncomputable def ec60404_4710_1_1096 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39231885846166754776100481140656256640673403620977088922200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_44 ec60404_4710_1_364 ec60404_4710_1_545

@[reducible] noncomputable def ec60404_4710_1_1097 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_87 ec60404_4710_1_364 ec60404_4710_1_689

@[reducible] noncomputable def ec60404_4710_1_1098 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1071

@[reducible] noncomputable def ec60404_4710_1_1099 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1088

@[reducible] noncomputable def ec60404_4710_1_1100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1071

@[reducible] noncomputable def ec60404_4710_1_1101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1088

@[reducible] noncomputable def ec60404_4710_1_1102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_50 ec60404_4710_1_364 ec60404_4710_1_599

@[reducible] noncomputable def ec60404_4710_1_1103 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (D : Nat) ↦ ec60404_4710_1_90 (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_1104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  ec60404_4710_1_742 ec60404_4710_1_648

@[reducible] noncomputable def ec60404_4710_1_1106 :
    Nat :=
  ec60404_4710_1_879 ec60404_4710_1_493

@[reducible] noncomputable def ec60404_4710_1_1108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1062

@[reducible] noncomputable def ec60404_4710_1_1109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1051

@[reducible] noncomputable def ec60404_4710_1_1110 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1087

@[reducible] noncomputable def ec60404_4710_1_1111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1052

@[reducible] noncomputable def ec60404_4710_1_1112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1060

@[reducible] noncomputable def ec60404_4710_1_1113 :
    Nat :=
  Nat.add ec60404_4710_1_681 ec60404_4710_1_797

@[reducible] noncomputable def ec60404_4710_1_1114 :
    Nat :=
  Nat.add ec60404_4710_1_575 ec60404_4710_1_726

@[reducible] noncomputable def ec60404_4710_1_1115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1083

@[reducible] noncomputable def ec60404_4710_1_1116 :
    Nat :=
  Nat.add ec60404_4710_1_562 ec60404_4710_1_753

@[reducible] noncomputable def ec60404_4710_1_1117 :
    Nat :=
  Nat.add ec60404_4710_1_738 ec60404_4710_1_615

@[reducible] noncomputable def ec60404_4710_1_1118 :
    Nat :=
  Nat.add ec60404_4710_1_579 ec60404_4710_1_738

@[reducible] noncomputable def ec60404_4710_1_1119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1089

@[reducible] noncomputable def ec60404_4710_1_1120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1048

@[reducible] noncomputable def ec60404_4710_1_1121 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_104

@[reducible] noncomputable def ec60404_4710_1_1122 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1087

@[reducible] noncomputable def ec60404_4710_1_1123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1064

@[reducible] noncomputable def ec60404_4710_1_1124 :
    Nat :=
  Nat.add ec60404_4710_1_615 ec60404_4710_1_738

@[reducible] noncomputable def ec60404_4710_1_1125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1085

@[reducible] noncomputable def ec60404_4710_1_1126 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1087

@[reducible] noncomputable def ec60404_4710_1_1127 :
    Nat :=
  Nat.add ec60404_4710_1_618 ec60404_4710_1_739

@[reducible] noncomputable def ec60404_4710_1_1128 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_104

@[reducible] noncomputable def ec60404_4710_1_1129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1056

@[reducible] noncomputable def ec60404_4710_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1076

@[reducible] noncomputable def ec60404_4710_1_1131 :
    Nat :=
  Nat.add ec60404_4710_1_653 ec60404_4710_1_785

@[reducible] noncomputable def ec60404_4710_1_1133 :
    Nat :=
  Nat.add ec60404_4710_1_558 ec60404_4710_1_768

@[reducible] noncomputable def ec60404_4710_1_1134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1077

@[reducible] noncomputable def ec60404_4710_1_1135 :
    Nat :=
  Nat.add ec60404_4710_1_790 ec60404_4710_1_615

@[reducible] noncomputable def ec60404_4710_1_1136 :
    Nat :=
  Nat.add ec60404_4710_1_680 ec60404_4710_1_764

@[reducible] noncomputable def ec60404_4710_1_1137 :
    Nat :=
  ec60404_4710_1_1099 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1138 :
    Nat :=
  ec60404_4710_1_799 ec60404_4710_1_619

@[reducible] noncomputable def ec60404_4710_1_1140 :
    Nat :=
  Nat.add ec60404_4710_1_622 ec60404_4710_1_741

@[reducible] noncomputable def ec60404_4710_1_1141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_1075

@[reducible] noncomputable def ec60404_4710_1_1142 :
    Nat :=
  ec60404_4710_1_1100 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1143 :
    Nat :=
  Nat.add ec60404_4710_1_772 ec60404_4710_1_619

@[reducible] noncomputable def ec60404_4710_1_1144 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1084

@[reducible] noncomputable def ec60404_4710_1_1145 :
    Nat :=
  ec60404_4710_1_537 ec60404_4710_1_851

@[reducible] noncomputable def ec60404_4710_1_1146 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (R : Real) ↦ ec60404_4710_1_277 (ec60404_4710_1_939 R)

@[reducible] noncomputable def ec60404_4710_1_1147 :
    Nat :=
  ec60404_4710_1_707 ec60404_4710_1_718

@[reducible] noncomputable def ec60404_4710_1_1148 :
    Nat :=
  Nat.add ec60404_4710_1_582 ec60404_4710_1_755

@[reducible] noncomputable def ec60404_4710_1_1149 :
    Nat :=
  ec60404_4710_1_1098 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1150 :
    Nat :=
  Nat.add ec60404_4710_1_687 ec60404_4710_1_798

@[reducible] noncomputable def ec60404_4710_1_1151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1090

@[reducible] noncomputable def ec60404_4710_1_1152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1070

@[reducible] noncomputable def ec60404_4710_1_1153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1049

@[reducible] noncomputable def ec60404_4710_1_1154 :
    Nat :=
  ec60404_4710_1_882 ec60404_4710_1_493

@[reducible] noncomputable def ec60404_4710_1_1156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1072

@[reducible] noncomputable def ec60404_4710_1_1157 :
    Nat :=
  ec60404_4710_1_1101 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1158 :
    Nat :=
  ec60404_4710_1_95 ec60404_4710_1_1081

@[reducible] noncomputable def ec60404_4710_1_1159 :
    Nat :=
  Nat.add ec60404_4710_1_765 ec60404_4710_1_757

@[reducible] noncomputable def ec60404_4710_1_1161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1134

@[reducible] noncomputable def ec60404_4710_1_1162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1112

@[reducible] noncomputable def ec60404_4710_1_1163 :
    Nat :=
  Nat.add ec60404_4710_1_736 ec60404_4710_1_767

@[reducible] noncomputable def ec60404_4710_1_1164 :
    Nat :=
  ec60404_4710_1_695 ec60404_4710_1_817

@[reducible] noncomputable def ec60404_4710_1_1165 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_66

@[reducible] noncomputable def ec60404_4710_1_1166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1119

@[reducible] noncomputable def ec60404_4710_1_1167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1115

@[reducible] noncomputable def ec60404_4710_1_1168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1109

@[reducible] noncomputable def ec60404_4710_1_1169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1156

@[reducible] noncomputable def ec60404_4710_1_1170 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (R : Real) ↦ ec60404_4710_1_163 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R)

@[reducible] noncomputable def ec60404_4710_1_1171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1120

@[reducible] noncomputable def ec60404_4710_1_1172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1152

@[reducible] noncomputable def ec60404_4710_1_1173 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_123

@[reducible] noncomputable def ec60404_4710_1_1174 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309) :=
  fun (R : Real) ↦ ec60404_4710_1_515 (ec60404_4710_1_939 R)

@[reducible] noncomputable def ec60404_4710_1_1175 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_202

@[reducible] noncomputable def ec60404_4710_1_1176 :
    Nat :=
  ec60404_4710_1_879 ec60404_4710_1_559

@[reducible] noncomputable def ec60404_4710_1_1177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1123

@[reducible] noncomputable def ec60404_4710_1_1178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1108

@[reducible] noncomputable def ec60404_4710_1_1179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1130

@[reducible] noncomputable def ec60404_4710_1_1180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1125

@[reducible] noncomputable def ec60404_4710_1_1181 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_1154

@[reducible] noncomputable def ec60404_4710_1_1182 :
    Nat :=
  Nat.add ec60404_4710_1_870 ec60404_4710_1_606

@[reducible] noncomputable def ec60404_4710_1_1183 :
    Nat :=
  Nat.add ec60404_4710_1_831 ec60404_4710_1_655

@[reducible] noncomputable def ec60404_4710_1_1184 :
    Nat :=
  ec60404_4710_1_699 ec60404_4710_1_848

@[reducible] noncomputable def ec60404_4710_1_1185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1151

@[reducible] noncomputable def ec60404_4710_1_1186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) ec60404_4710_1_1141

@[reducible] noncomputable def ec60404_4710_1_1187 :
    Nat :=
  Nat.add ec60404_4710_1_794 ec60404_4710_1_719

@[reducible] noncomputable def ec60404_4710_1_1188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1111

@[reducible] noncomputable def ec60404_4710_1_1189 :
    Nat :=
  Nat.add ec60404_4710_1_859 ec60404_4710_1_645

@[reducible] noncomputable def ec60404_4710_1_1190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1129

@[reducible] noncomputable def ec60404_4710_1_1191 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_66

@[reducible] noncomputable def ec60404_4710_1_1192 :
    Nat :=
  Nat.add ec60404_4710_1_639 ec60404_4710_1_860

@[reducible] noncomputable def ec60404_4710_1_1193 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_202

@[reducible] noncomputable def ec60404_4710_1_1194 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_123

@[reducible] noncomputable def ec60404_4710_1_1195 :
    Nat :=
  Nat.add ec60404_4710_1_869 ec60404_4710_1_656

@[reducible] noncomputable def ec60404_4710_1_1196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1153

@[reducible] noncomputable def ec60404_4710_1_1198 :
    Nat :=
  ec60404_4710_1_76 ec60404_4710_1_1131

@[reducible] noncomputable def ec60404_4710_1_1199 :
    Nat :=
  ec60404_4710_1_95 ec60404_4710_1_1136

@[reducible] noncomputable def ec60404_4710_1_1200 :
    Nat :=
  ec60404_4710_1_59 ec60404_4710_1_1127

@[reducible] noncomputable def ec60404_4710_1_1201 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_1133

@[reducible] noncomputable def ec60404_4710_1_1202 :
    Nat :=
  ec60404_4710_1_59 ec60404_4710_1_1150

@[reducible] noncomputable def ec60404_4710_1_1203 :
    Nat :=
  ec60404_4710_1_59 ec60404_4710_1_1140

@[reducible] noncomputable def ec60404_4710_1_1204 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1186

@[reducible] noncomputable def ec60404_4710_1_1205 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 120892581961462917365759369)) ec60404_4710_1_1122

@[reducible] noncomputable def ec60404_4710_1_1206 :
    Nat :=
  ec60404_4710_1_59 ec60404_4710_1_1148

@[reducible] noncomputable def ec60404_4710_1_1207 :
    Nat :=
  ec60404_4710_1_76 ec60404_4710_1_1113

@[reducible] noncomputable def ec60404_4710_1_1208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1186

@[reducible] noncomputable def ec60404_4710_1_1209 :
    Nat :=
  ec60404_4710_1_59 ec60404_4710_1_1114

@[reducible] noncomputable def ec60404_4710_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1168

@[reducible] noncomputable def ec60404_4710_1_1211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1171

@[reducible] noncomputable def ec60404_4710_1_1212 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_205

@[reducible] noncomputable def ec60404_4710_1_1214 :
    Nat :=
  Nat.add ec60404_4710_1_848 ec60404_4710_1_787

@[reducible] noncomputable def ec60404_4710_1_1215 :
    Nat :=
  Nat.add ec60404_4710_1_787 ec60404_4710_1_856

@[reducible] noncomputable def ec60404_4710_1_1217 :
    Nat :=
  Nat.add ec60404_4710_1_770 ec60404_4710_1_867

@[reducible] noncomputable def ec60404_4710_1_1218 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_205

@[reducible] noncomputable def ec60404_4710_1_1220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1185

@[reducible] noncomputable def ec60404_4710_1_1221 :
    Nat :=
  ec60404_4710_1_879 ec60404_4710_1_744

@[reducible] noncomputable def ec60404_4710_1_1222 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_190

@[reducible] noncomputable def ec60404_4710_1_1224 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_190

@[reducible] noncomputable def ec60404_4710_1_1225 :
    Nat :=
  ec60404_4710_1_1208 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1169

@[reducible] noncomputable def ec60404_4710_1_1227 :
    Nat :=
  Nat.add ec60404_4710_1_761 ec60404_4710_1_861

@[reducible] noncomputable def ec60404_4710_1_1228 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1175

@[reducible] noncomputable def ec60404_4710_1_1229 :
    Nat :=
  Nat.add ec60404_4710_1_450 ec60404_4710_1_951

@[reducible] noncomputable def ec60404_4710_1_1230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1172

@[reducible] noncomputable def ec60404_4710_1_1231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1196

@[reducible] noncomputable def ec60404_4710_1_1232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1162

@[reducible] noncomputable def ec60404_4710_1_1233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1188

@[reducible] noncomputable def ec60404_4710_1_1234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1180

@[reducible] noncomputable def ec60404_4710_1_1235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1166

@[reducible] noncomputable def ec60404_4710_1_1236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1167

@[reducible] noncomputable def ec60404_4710_1_1237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1179

@[reducible] noncomputable def ec60404_4710_1_1238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1161

@[reducible] noncomputable def ec60404_4710_1_1239 :
    Nat :=
  ec60404_4710_1_699 ec60404_4710_1_914

@[reducible] noncomputable def ec60404_4710_1_1240 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_286

@[reducible] noncomputable def ec60404_4710_1_1242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1190

@[reducible] noncomputable def ec60404_4710_1_1243 :
    Nat :=
  ec60404_4710_1_1204 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1177

@[reducible] noncomputable def ec60404_4710_1_1245 :
    Nat :=
  ec60404_4710_1_695 ec60404_4710_1_887

@[reducible] noncomputable def ec60404_4710_1_1246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1178

@[reducible] noncomputable def ec60404_4710_1_1247 :
    Nat :=
  ec60404_4710_1_882 ec60404_4710_1_744

@[reducible] noncomputable def ec60404_4710_1_1248 :
    Nat :=
  Nat.add ec60404_4710_1_721 ec60404_4710_1_832

@[reducible] noncomputable def ec60404_4710_1_1250 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (j : Nat) ↦ ec60404_4710_1_434 j (ec60404_4710_1_1013 j)

@[reducible] noncomputable def ec60404_4710_1_1251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_298 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_298) :=
  ec60404_4710_1_430 ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1252 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_1189

@[reducible] noncomputable def ec60404_4710_1_1253 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_186) :=
  fun (R : Real) ↦ ec60404_4710_1_296 ec60404_4710_1_130 (ec60404_4710_1_989 R)

@[reducible] noncomputable def ec60404_4710_1_1254 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_84) :=
  fun (j : Nat) ↦ ec60404_4710_1_210 (ec60404_4710_1_133 j) (ec60404_4710_1_1018 j)

@[reducible] noncomputable def ec60404_4710_1_1255 :
    Nat :=
  Nat.add ec60404_4710_1_917 ec60404_4710_1_783

@[reducible] noncomputable def ec60404_4710_1_1256 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_337

@[reducible] noncomputable def ec60404_4710_1_1257 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_74

@[reducible] noncomputable def ec60404_4710_1_1258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1210

@[reducible] noncomputable def ec60404_4710_1_1259 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1243

@[reducible] noncomputable def ec60404_4710_1_1260 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_258

@[reducible] noncomputable def ec60404_4710_1_1261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1236

@[reducible] noncomputable def ec60404_4710_1_1262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1211

@[reducible] noncomputable def ec60404_4710_1_1263 :
    Nat :=
  Nat.add ec60404_4710_1_727 ec60404_4710_1_924

@[reducible] noncomputable def ec60404_4710_1_1264 :
    Nat :=
  Nat.add ec60404_4710_1_766 ec60404_4710_1_893

@[reducible] noncomputable def ec60404_4710_1_1265 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1247

@[reducible] noncomputable def ec60404_4710_1_1266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1230

@[reducible] noncomputable def ec60404_4710_1_1267 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_258

@[reducible] noncomputable def ec60404_4710_1_1269 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_503

@[reducible] noncomputable def ec60404_4710_1_1270 :
    Nat :=
  Nat.add ec60404_4710_1_760 ec60404_4710_1_904

@[reducible] noncomputable def ec60404_4710_1_1271 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1243

@[reducible] noncomputable def ec60404_4710_1_1272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1237

@[reducible] noncomputable def ec60404_4710_1_1273 :
    Nat :=
  Nat.add ec60404_4710_1_555 ec60404_4710_1_946

@[reducible] noncomputable def ec60404_4710_1_1274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1244

@[reducible] noncomputable def ec60404_4710_1_1275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1226

@[reducible] noncomputable def ec60404_4710_1_1277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1238

@[reducible] noncomputable def ec60404_4710_1_1278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1220

@[reducible] noncomputable def ec60404_4710_1_1279 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (R : Real) ↦ ec60404_4710_1_163 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R)

@[reducible] noncomputable def ec60404_4710_1_1280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1242

@[reducible] noncomputable def ec60404_4710_1_1281 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_337

@[reducible] noncomputable def ec60404_4710_1_1282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1235

@[reducible] noncomputable def ec60404_4710_1_1283 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1243

@[reducible] noncomputable def ec60404_4710_1_1284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1232

@[reducible] noncomputable def ec60404_4710_1_1285 :
    Nat :=
  ec60404_4710_1_805 ec60404_4710_1_928

@[reducible] noncomputable def ec60404_4710_1_1286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1246

@[reducible] noncomputable def ec60404_4710_1_1287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1233

@[reducible] noncomputable def ec60404_4710_1_1289 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_503

@[reducible] noncomputable def ec60404_4710_1_1291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1234

@[reducible] noncomputable def ec60404_4710_1_1292 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_74

@[reducible] noncomputable def ec60404_4710_1_1293 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1225

@[reducible] noncomputable def ec60404_4710_1_1294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1231

@[reducible] noncomputable def ec60404_4710_1_1297 :
    Nat :=
  Nat.add ec60404_4710_1_703 ec60404_4710_1_969

@[reducible] noncomputable def ec60404_4710_1_1298 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_1228

@[reducible] noncomputable def ec60404_4710_1_1299 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1280

@[reducible] noncomputable def ec60404_4710_1_1300 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1280

@[reducible] noncomputable def ec60404_4710_1_1302 :
    Nat :=
  Nat.add ec60404_4710_1_713 ec60404_4710_1_957

@[reducible] noncomputable def ec60404_4710_1_1304 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_84) :=
  fun (j : Nat) ↦ ec60404_4710_1_210 (ec60404_4710_1_880 j) ec60404_4710_1_640

@[reducible] noncomputable def ec60404_4710_1_1308 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_89) :=
  fun (j : Nat) ↦ ec60404_4710_1_142 (ec60404_4710_1_880 j) ec60404_4710_1_609

@[reducible] noncomputable def ec60404_4710_1_1310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1266

@[reducible] noncomputable def ec60404_4710_1_1311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1272

@[reducible] noncomputable def ec60404_4710_1_1312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1278

@[reducible] noncomputable def ec60404_4710_1_1313 :
    Nat :=
  Nat.add ec60404_4710_1_867 ec60404_4710_1_901

@[reducible] noncomputable def ec60404_4710_1_1314 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_183

@[reducible] noncomputable def ec60404_4710_1_1315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1277

@[reducible] noncomputable def ec60404_4710_1_1316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1258

@[reducible] noncomputable def ec60404_4710_1_1317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1274

@[reducible] noncomputable def ec60404_4710_1_1318 :
    Nat :=
  ec60404_4710_1_1300 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1319 :
    Nat :=
  Nat.add ec60404_4710_1_819 ec60404_4710_1_916

@[reducible] noncomputable def ec60404_4710_1_1320 :
    Nat :=
  Nat.add ec60404_4710_1_931 ec60404_4710_1_845

@[reducible] noncomputable def ec60404_4710_1_1321 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_601

@[reducible] noncomputable def ec60404_4710_1_1322 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_426

@[reducible] noncomputable def ec60404_4710_1_1323 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1281

@[reducible] noncomputable def ec60404_4710_1_1326 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_461

@[reducible] noncomputable def ec60404_4710_1_1327 :
    Nat :=
  Nat.add ec60404_4710_1_841 ec60404_4710_1_919

@[reducible] noncomputable def ec60404_4710_1_1328 :
    Nat :=
  ec60404_4710_1_1299 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1331 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_183

@[reducible] noncomputable def ec60404_4710_1_1332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1294

@[reducible] noncomputable def ec60404_4710_1_1333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1286

@[reducible] noncomputable def ec60404_4710_1_1334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1282

@[reducible] noncomputable def ec60404_4710_1_1335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1291

@[reducible] noncomputable def ec60404_4710_1_1336 :
    Nat :=
  ec60404_4710_1_805 ec60404_4710_1_953

@[reducible] noncomputable def ec60404_4710_1_1337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1261

@[reducible] noncomputable def ec60404_4710_1_1338 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_601

@[reducible] noncomputable def ec60404_4710_1_1339 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_426

@[reducible] noncomputable def ec60404_4710_1_1340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1287

@[reducible] noncomputable def ec60404_4710_1_1341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1284

@[reducible] noncomputable def ec60404_4710_1_1342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1275

@[reducible] noncomputable def ec60404_4710_1_1343 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_461

@[reducible] noncomputable def ec60404_4710_1_1344 :
    Nat :=
  Nat.add ec60404_4710_1_754 ec60404_4710_1_965

@[reducible] noncomputable def ec60404_4710_1_1346 :
    Nat :=
  Nat.add ec60404_4710_1_856 ec60404_4710_1_935

@[reducible] noncomputable def ec60404_4710_1_1347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1262

@[reducible] noncomputable def ec60404_4710_1_1348 :
    Nat :=
  ec60404_4710_1_71 ec60404_4710_1_1255

@[reducible] noncomputable def ec60404_4710_1_1349 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12089258196146291736575929)) ec60404_4710_1_1283

@[reducible] noncomputable def ec60404_4710_1_1353 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_101) :=
  fun (R : Real) ↦ ec60404_4710_1_189 (ec60404_4710_1_939 R) ec60404_4710_1_629

@[reducible] noncomputable def ec60404_4710_1_1354 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_163 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D)

@[reducible] noncomputable def ec60404_4710_1_1355 :
    Nat :=
  Nat.add ec60404_4710_1_801 ec60404_4710_1_974

@[reducible] noncomputable def ec60404_4710_1_1357 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec60404_4710_1_351 (ec60404_4710_1_1170 R)

@[reducible] noncomputable def ec60404_4710_1_1358 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_90 (ec60404_4710_1_1241 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_1359 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_1270

@[reducible] noncomputable def ec60404_4710_1_1360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1347

@[reducible] noncomputable def ec60404_4710_1_1361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1341

@[reducible] noncomputable def ec60404_4710_1_1362 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_72

@[reducible] noncomputable def ec60404_4710_1_1363 :
    Nat :=
  Nat.add ec60404_4710_1_1147 ec60404_4710_1_424

@[reducible] noncomputable def ec60404_4710_1_1364 :
    Nat :=
  ec60404_4710_1_533 ec60404_4710_1_1124

@[reducible] noncomputable def ec60404_4710_1_1365 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_724

@[reducible] noncomputable def ec60404_4710_1_1366 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_577

@[reducible] noncomputable def ec60404_4710_1_1367 :
    Nat :=
  ec60404_4710_1_799 ec60404_4710_1_1029

@[reducible] noncomputable def ec60404_4710_1_1368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544

@[reducible] noncomputable def ec60404_4710_1_1369 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (j : Nat) ↦ ec60404_4710_1_277 (ec60404_4710_1_133 j) ec60404_4710_1_1104

@[reducible] noncomputable def ec60404_4710_1_1370 :
    Nat :=
  ec60404_4710_1_537 ec60404_4710_1_1143

@[reducible] noncomputable def ec60404_4710_1_1371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1333

@[reducible] noncomputable def ec60404_4710_1_1372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1312

@[reducible] noncomputable def ec60404_4710_1_1374 :
    Nat :=
  Nat.add ec60404_4710_1_1138 ec60404_4710_1_424

@[reducible] noncomputable def ec60404_4710_1_1375 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_577

@[reducible] noncomputable def ec60404_4710_1_1376 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_724

@[reducible] noncomputable def ec60404_4710_1_1377 :
    Nat :=
  ec60404_4710_1_533 ec60404_4710_1_1117

@[reducible] noncomputable def ec60404_4710_1_1378 :
    Nat :=
  Nat.add ec60404_4710_1_1014 ec60404_4710_1_772

@[reducible] noncomputable def ec60404_4710_1_1379 :
    Nat :=
  Nat.add ec60404_4710_1_812 ec60404_4710_1_986

@[reducible] noncomputable def ec60404_4710_1_1380 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_72

@[reducible] noncomputable def ec60404_4710_1_1381 :
    Nat :=
  ec60404_4710_1_799 ec60404_4710_1_1006

@[reducible] noncomputable def ec60404_4710_1_1382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1342

@[reducible] noncomputable def ec60404_4710_1_1383 :
    Nat :=
  ec60404_4710_1_999 ec60404_4710_1_839

@[reducible] noncomputable def ec60404_4710_1_1384 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_627

@[reducible] noncomputable def ec60404_4710_1_1385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1335

@[reducible] noncomputable def ec60404_4710_1_1386 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_287

@[reducible] noncomputable def ec60404_4710_1_1387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_4710_1_9 ec60404_4710_1_1249 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_4710_1_1388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1340

@[reducible] noncomputable def ec60404_4710_1_1389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1337

@[reducible] noncomputable def ec60404_4710_1_1390 :
    Nat :=
  Nat.add ec60404_4710_1_1033 ec60404_4710_1_772

@[reducible] noncomputable def ec60404_4710_1_1391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1334

@[reducible] noncomputable def ec60404_4710_1_1392 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_627

@[reducible] noncomputable def ec60404_4710_1_1393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1317

@[reducible] noncomputable def ec60404_4710_1_1394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1316

@[reducible] noncomputable def ec60404_4710_1_1395 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_287

@[reducible] noncomputable def ec60404_4710_1_1396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1311

@[reducible] noncomputable def ec60404_4710_1_1397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1310

@[reducible] noncomputable def ec60404_4710_1_1398 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219) :=
  fun (j : Nat) ↦ ec60404_4710_1_646 j ec60404_4710_1_1094

@[reducible] noncomputable def ec60404_4710_1_1399 :
    Nat :=
  Nat.add ec60404_4710_1_970 ec60404_4710_1_818

@[reducible] noncomputable def ec60404_4710_1_1400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1315

@[reducible] noncomputable def ec60404_4710_1_1401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1332

@[reducible] noncomputable def ec60404_4710_1_1402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  ec60404_4710_1_163 ec60404_4710_1_980 ec60404_4710_1_648

@[reducible] noncomputable def ec60404_4710_1_1403 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (nat_lit 1)) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (nat_lit 1) (ec60404_4710_1_1290 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573355494191607730342511608467286268922366779224288545986497331500))

@[reducible] noncomputable def ec60404_4710_1_1405 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1225996432692711086753140035645447601285111450516966604800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) (nat_lit 1)) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1225996432692711086753140035645447601285111450516966604800) (nat_lit 1) (ec60404_4710_1_1290 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1225996432692711086753140035645447601285111450516966604800))

@[reducible] noncomputable def ec60404_4710_1_1406 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1394

@[reducible] noncomputable def ec60404_4710_1_1407 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394

@[reducible] noncomputable def ec60404_4710_1_1409 :
    Nat :=
  ec60404_4710_1_121 ec60404_4710_1_1320

@[reducible] noncomputable def ec60404_4710_1_1410 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (nat_lit 1)) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (nat_lit 1) (ec60404_4710_1_1290 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573355494191607730342511608467286268922366779224288545986077901100))

@[reducible] noncomputable def ec60404_4710_1_1413 :
    Nat :=
  Nat.add ec60404_4710_1_1092 ec60404_4710_1_708

@[reducible] noncomputable def ec60404_4710_1_1414 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_857

@[reducible] noncomputable def ec60404_4710_1_1415 :
    Nat :=
  Nat.add ec60404_4710_1_1145 ec60404_4710_1_551

@[reducible] noncomputable def ec60404_4710_1_1416 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1376

@[reducible] noncomputable def ec60404_4710_1_1417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_4710_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_4710_1_86 ec60404_4710_1_1001 ec60404_4710_1_596

@[reducible] noncomputable def ec60404_4710_1_1418 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1362

@[reducible] noncomputable def ec60404_4710_1_1419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_65 ec60404_4710_1_1001 ec60404_4710_1_605

@[reducible] noncomputable def ec60404_4710_1_1420 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_857

@[reducible] noncomputable def ec60404_4710_1_1421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_4710_1_116) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631

@[reducible] noncomputable def ec60404_4710_1_1422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1382

@[reducible] noncomputable def ec60404_4710_1_1423 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_203

@[reducible] noncomputable def ec60404_4710_1_1424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9578097130411805365258898605664279979980645398996582500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_81 ec60404_4710_1_1001 ec60404_4710_1_553

@[reducible] noncomputable def ec60404_4710_1_1425 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1362

@[reducible] noncomputable def ec60404_4710_1_1426 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_725

@[reducible] noncomputable def ec60404_4710_1_1427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) ec60404_4710_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683

@[reducible] noncomputable def ec60404_4710_1_1428 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_203

@[reducible] noncomputable def ec60404_4710_1_1429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_4710_1_19) :=
  ec60404_4710_1_166 ec60404_4710_1_1001 ec60404_4710_1_677

@[reducible] noncomputable def ec60404_4710_1_1430 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_1365

@[reducible] noncomputable def ec60404_4710_1_1431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1361

@[reducible] noncomputable def ec60404_4710_1_1432 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1395

@[reducible] noncomputable def ec60404_4710_1_1433 :
    Nat :=
  Nat.add ec60404_4710_1_830 ec60404_4710_1_1008

@[reducible] noncomputable def ec60404_4710_1_1434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1393

@[reducible] noncomputable def ec60404_4710_1_1435 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_46 ec60404_4710_1_1001 ec60404_4710_1_597

@[reducible] noncomputable def ec60404_4710_1_1436 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_496

@[reducible] noncomputable def ec60404_4710_1_1437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1396

@[reducible] noncomputable def ec60404_4710_1_1438 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_759

@[reducible] noncomputable def ec60404_4710_1_1439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1385

@[reducible] noncomputable def ec60404_4710_1_1440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1400

@[reducible] noncomputable def ec60404_4710_1_1441 :
    Nat :=
  ec60404_4710_1_1407 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1360

@[reducible] noncomputable def ec60404_4710_1_1443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1371

@[reducible] noncomputable def ec60404_4710_1_1444 :
    Nat :=
  Nat.add ec60404_4710_1_844 ec60404_4710_1_1012

@[reducible] noncomputable def ec60404_4710_1_1445 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_496

@[reducible] noncomputable def ec60404_4710_1_1446 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1380

@[reducible] noncomputable def ec60404_4710_1_1447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1372

@[reducible] noncomputable def ec60404_4710_1_1448 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1392

@[reducible] noncomputable def ec60404_4710_1_1449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1391

@[reducible] noncomputable def ec60404_4710_1_1450 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1365

@[reducible] noncomputable def ec60404_4710_1_1451 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_1386

@[reducible] noncomputable def ec60404_4710_1_1452 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1362

@[reducible] noncomputable def ec60404_4710_1_1453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_112 ec60404_4710_1_1001 ec60404_4710_1_630

@[reducible] noncomputable def ec60404_4710_1_1454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3129968892664491404482545188028885409102936025574677308941300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_20 ec60404_4710_1_1001 ec60404_4710_1_635

@[reducible] noncomputable def ec60404_4710_1_1455 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_759

@[reducible] noncomputable def ec60404_4710_1_1456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1401

@[reducible] noncomputable def ec60404_4710_1_1457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1389

@[reducible] noncomputable def ec60404_4710_1_1458 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1384

@[reducible] noncomputable def ec60404_4710_1_1459 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (D : Nat) ↦ ec60404_4710_1_742 (ec60404_4710_1_1103 D)

@[reducible] noncomputable def ec60404_4710_1_1460 :
    Nat :=
  ec60404_4710_1_1406 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1397

@[reducible] noncomputable def ec60404_4710_1_1462 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_725

@[reducible] noncomputable def ec60404_4710_1_1463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1388

@[reducible] noncomputable def ec60404_4710_1_1464 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_4710_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637

@[reducible] noncomputable def ec60404_4710_1_1466 :
    Nat :=
  ec60404_4710_1_71 ec60404_4710_1_1399

@[reducible] noncomputable def ec60404_4710_1_1467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1449

@[reducible] noncomputable def ec60404_4710_1_1468 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1441

@[reducible] noncomputable def ec60404_4710_1_1469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1439

@[reducible] noncomputable def ec60404_4710_1_1470 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_278

@[reducible] noncomputable def ec60404_4710_1_1471 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_1445

@[reducible] noncomputable def ec60404_4710_1_1472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1443

@[reducible] noncomputable def ec60404_4710_1_1473 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1441

@[reducible] noncomputable def ec60404_4710_1_1474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1463

@[reducible] noncomputable def ec60404_4710_1_1475 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_842

@[reducible] noncomputable def ec60404_4710_1_1476 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_46

@[reducible] noncomputable def ec60404_4710_1_1478 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_896

@[reducible] noncomputable def ec60404_4710_1_1479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1442

@[reducible] noncomputable def ec60404_4710_1_1481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1431

@[reducible] noncomputable def ec60404_4710_1_1482 :
    Nat :=
  Nat.add ec60404_4710_1_1037 ec60404_4710_1_883

@[reducible] noncomputable def ec60404_4710_1_1483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1422

@[reducible] noncomputable def ec60404_4710_1_1485 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_896

@[reducible] noncomputable def ec60404_4710_1_1486 :
    Nat :=
  Nat.add ec60404_4710_1_833 ec60404_4710_1_1061

@[reducible] noncomputable def ec60404_4710_1_1488 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_826

@[reducible] noncomputable def ec60404_4710_1_1489 :
    Nat :=
  Nat.add ec60404_4710_1_811 ec60404_4710_1_1053

@[reducible] noncomputable def ec60404_4710_1_1490 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1441

@[reducible] noncomputable def ec60404_4710_1_1491 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_842

@[reducible] noncomputable def ec60404_4710_1_1492 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_641

@[reducible] noncomputable def ec60404_4710_1_1493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1437

@[reducible] noncomputable def ec60404_4710_1_1494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1440

@[reducible] noncomputable def ec60404_4710_1_1495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1457

@[reducible] noncomputable def ec60404_4710_1_1496 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_46

@[reducible] noncomputable def ec60404_4710_1_1497 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_826

@[reducible] noncomputable def ec60404_4710_1_1498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1434

@[reducible] noncomputable def ec60404_4710_1_1499 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_641

@[reducible] noncomputable def ec60404_4710_1_1500 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_278

@[reducible] noncomputable def ec60404_4710_1_1501 :
    Nat :=
  Nat.add ec60404_4710_1_823 ec60404_4710_1_1074

@[reducible] noncomputable def ec60404_4710_1_1502 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1460

@[reducible] noncomputable def ec60404_4710_1_1503 :
    Nat :=
  Nat.add ec60404_4710_1_820 ec60404_4710_1_1050

@[reducible] noncomputable def ec60404_4710_1_1504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1461

@[reducible] noncomputable def ec60404_4710_1_1505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1447

@[reducible] noncomputable def ec60404_4710_1_1506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1456

@[reducible] noncomputable def ec60404_4710_1_1507 :
    Nat :=
  Nat.add ec60404_4710_1_865 ec60404_4710_1_1068

@[reducible] noncomputable def ec60404_4710_1_1508 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1505

@[reducible] noncomputable def ec60404_4710_1_1509 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68812799)) ec60404_4710_1_1433

@[reducible] noncomputable def ec60404_4710_1_1510 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505

@[reducible] noncomputable def ec60404_4710_1_1511 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 17840596158824498497754088008727288850258329529)) ec60404_4710_1_1452

@[reducible] noncomputable def ec60404_4710_1_1512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1467

@[reducible] noncomputable def ec60404_4710_1_1513 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_475

@[reducible] noncomputable def ec60404_4710_1_1514 :
    Nat :=
  Nat.add ec60404_4710_1_1004 ec60404_4710_1_947

@[reducible] noncomputable def ec60404_4710_1_1515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1506

@[reducible] noncomputable def ec60404_4710_1_1516 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1470

@[reducible] noncomputable def ec60404_4710_1_1517 :
    Nat :=
  ec60404_4710_1_1042 ec60404_4710_1_962

@[reducible] noncomputable def ec60404_4710_1_1518 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_921

@[reducible] noncomputable def ec60404_4710_1_1519 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_475

@[reducible] noncomputable def ec60404_4710_1_1520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1479

@[reducible] noncomputable def ec60404_4710_1_1521 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_4710_1_1496

@[reducible] noncomputable def ec60404_4710_1_1522 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_907

@[reducible] noncomputable def ec60404_4710_1_1523 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_907

@[reducible] noncomputable def ec60404_4710_1_1524 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_1496

@[reducible] noncomputable def ec60404_4710_1_1525 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_204

@[reducible] noncomputable def ec60404_4710_1_1526 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1476

@[reducible] noncomputable def ec60404_4710_1_1527 :
    Nat :=
  ec60404_4710_1_1041 ec60404_4710_1_962

@[reducible] noncomputable def ec60404_4710_1_1528 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_204

@[reducible] noncomputable def ec60404_4710_1_1529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1504

@[reducible] noncomputable def ec60404_4710_1_1530 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1496

@[reducible] noncomputable def ec60404_4710_1_1531 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_921

@[reducible] noncomputable def ec60404_4710_1_1532 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_743

@[reducible] noncomputable def ec60404_4710_1_1533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) ec60404_4710_1_1474

@[reducible] noncomputable def ec60404_4710_1_1534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1483

@[reducible] noncomputable def ec60404_4710_1_1535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1498

@[reducible] noncomputable def ec60404_4710_1_1536 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_743

@[reducible] noncomputable def ec60404_4710_1_1537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1481

@[reducible] noncomputable def ec60404_4710_1_1538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1495

@[reducible] noncomputable def ec60404_4710_1_1539 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_1488

@[reducible] noncomputable def ec60404_4710_1_1540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1469

@[reducible] noncomputable def ec60404_4710_1_1541 :
    Nat :=
  ec60404_4710_1_1508 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1493

@[reducible] noncomputable def ec60404_4710_1_1543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1494

@[reducible] noncomputable def ec60404_4710_1_1544 :
    Nat :=
  ec60404_4710_1_1510 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1545 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1472

@[reducible] noncomputable def ec60404_4710_1_1546 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1362724365022201115061251494379519)) ec60404_4710_1_1473

@[reducible] noncomputable def ec60404_4710_1_1547 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1533

@[reducible] noncomputable def ec60404_4710_1_1549 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (R : Real) ↦ ec60404_4710_1_277 ec60404_4710_1_130 (ec60404_4710_1_1279 R)

@[reducible] noncomputable def ec60404_4710_1_1551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_4710_1_351 ec60404_4710_1_1402

@[reducible] noncomputable def ec60404_4710_1_1552 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1533

@[reducible] noncomputable def ec60404_4710_1_1553 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_1482

@[reducible] noncomputable def ec60404_4710_1_1554 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (R : Real) ↦ ec60404_4710_1_1146 R (ec60404_4710_1_898 R)

@[reducible] noncomputable def ec60404_4710_1_1556 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1534

@[reducible] noncomputable def ec60404_4710_1_1558 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1535

@[reducible] noncomputable def ec60404_4710_1_1559 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1534

@[reducible] noncomputable def ec60404_4710_1_1560 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1535

@[reducible] noncomputable def ec60404_4710_1_1561 :
    Nat :=
  ec60404_4710_1_1560 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1562 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_949

@[reducible] noncomputable def ec60404_4710_1_1563 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_112

@[reducible] noncomputable def ec60404_4710_1_1564 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_959

@[reducible] noncomputable def ec60404_4710_1_1565 :
    Nat :=
  Nat.add ec60404_4710_1_979 ec60404_4710_1_1078

@[reducible] noncomputable def ec60404_4710_1_1566 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1527

@[reducible] noncomputable def ec60404_4710_1_1567 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1544

@[reducible] noncomputable def ec60404_4710_1_1568 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_852

@[reducible] noncomputable def ec60404_4710_1_1569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1537

@[reducible] noncomputable def ec60404_4710_1_1570 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_852

@[reducible] noncomputable def ec60404_4710_1_1571 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_608

@[reducible] noncomputable def ec60404_4710_1_1572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1529

@[reducible] noncomputable def ec60404_4710_1_1573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1515

@[reducible] noncomputable def ec60404_4710_1_1574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_1542

@[reducible] noncomputable def ec60404_4710_1_1575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1543

@[reducible] noncomputable def ec60404_4710_1_1576 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1544

@[reducible] noncomputable def ec60404_4710_1_1577 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_949

@[reducible] noncomputable def ec60404_4710_1_1578 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_270

@[reducible] noncomputable def ec60404_4710_1_1579 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_608

@[reducible] noncomputable def ec60404_4710_1_1580 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_270

@[reducible] noncomputable def ec60404_4710_1_1581 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_112

@[reducible] noncomputable def ec60404_4710_1_1582 :
    Nat :=
  ec60404_4710_1_1547 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1583 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_177) :=
  fun (j : Nat) ↦ ec60404_4710_1_346 (ec60404_4710_1_133 j) (ec60404_4710_1_1308 j)

@[reducible] noncomputable def ec60404_4710_1_1584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1540

@[reducible] noncomputable def ec60404_4710_1_1585 :
    Nat :=
  ec60404_4710_1_1559 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1586 :
    Nat :=
  Nat.add ec60404_4710_1_1058 ec60404_4710_1_950

@[reducible] noncomputable def ec60404_4710_1_1587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1520

@[reducible] noncomputable def ec60404_4710_1_1588 :
    Nat :=
  ec60404_4710_1_1552 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1589 :
    Nat :=
  ec60404_4710_1_1556 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1590 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219) :=
  fun (j : Nat) ↦ ec60404_4710_1_646 j (ec60404_4710_1_1304 j)

@[reducible] noncomputable def ec60404_4710_1_1591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1538

@[reducible] noncomputable def ec60404_4710_1_1592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1545

@[reducible] noncomputable def ec60404_4710_1_1593 :
    Nat :=
  ec60404_4710_1_1558 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1594 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1544

@[reducible] noncomputable def ec60404_4710_1_1595 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_1523

@[reducible] noncomputable def ec60404_4710_1_1596 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1541

@[reducible] noncomputable def ec60404_4710_1_1597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1512

@[reducible] noncomputable def ec60404_4710_1_1599 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

@[reducible] noncomputable def ec60404_4710_1_1603 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_4710_1_291 ec60404_4710_1_1429

@[reducible] noncomputable def ec60404_4710_1_1604 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_477 (ec60404_4710_1_1369 j)

@[reducible] noncomputable def ec60404_4710_1_1605 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_1516

@[reducible] noncomputable def ec60404_4710_1_1606 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_186) :=
  fun (R : Real) ↦ ec60404_4710_1_296 (ec60404_4710_1_55 R) (ec60404_4710_1_1353 R)

@[reducible] noncomputable def ec60404_4710_1_1609 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1574

@[reducible] noncomputable def ec60404_4710_1_1610 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1574

@[reducible] noncomputable def ec60404_4710_1_1614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

@[reducible] noncomputable def ec60404_4710_1_1620 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1588

@[reducible] noncomputable def ec60404_4710_1_1622 :
    Nat :=
  ec60404_4710_1_1609 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1623 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_752

@[reducible] noncomputable def ec60404_4710_1_1624 :
    Nat :=
  ec60404_4710_1_1099 ec60404_4710_1_1032

@[reducible] noncomputable def ec60404_4710_1_1625 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1561

@[reducible] noncomputable def ec60404_4710_1_1626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1584

@[reducible] noncomputable def ec60404_4710_1_1627 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1585

@[reducible] noncomputable def ec60404_4710_1_1628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) ec60404_4710_1_1572

@[reducible] noncomputable def ec60404_4710_1_1629 :
    Nat :=
  ec60404_4710_1_1098 ec60404_4710_1_1038

@[reducible] noncomputable def ec60404_4710_1_1630 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_101) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_189 (ec60404_4710_1_1241 D R) ec60404_4710_1_629

@[reducible] noncomputable def ec60404_4710_1_1631 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_4710_1_19) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_166 (ec60404_4710_1_1241 D R) ec60404_4710_1_677

@[reducible] noncomputable def ec60404_4710_1_1632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1592

@[reducible] noncomputable def ec60404_4710_1_1633 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_927

@[reducible] noncomputable def ec60404_4710_1_1634 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1585

@[reducible] noncomputable def ec60404_4710_1_1637 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1581

@[reducible] noncomputable def ec60404_4710_1_1638 :
    Nat :=
  Nat.add ec60404_4710_1_1106 ec60404_4710_1_983

@[reducible] noncomputable def ec60404_4710_1_1639 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219) :=
  fun (j : Nat) ↦ ec60404_4710_1_872 (ec60404_4710_1_1254 j)

@[reducible] noncomputable def ec60404_4710_1_1640 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_44

@[reducible] noncomputable def ec60404_4710_1_1641 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1588

@[reducible] noncomputable def ec60404_4710_1_1642 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1561

@[reducible] noncomputable def ec60404_4710_1_1643 :
    Nat :=
  ec60404_4710_1_1610 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1644 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_752

@[reducible] noncomputable def ec60404_4710_1_1647 :
    Nat :=
  ec60404_4710_1_1101 ec60404_4710_1_1032

@[reducible] noncomputable def ec60404_4710_1_1648 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_163 (ec60404_4710_1_244 D) (ec60404_4710_1_1358 D R)

@[reducible] noncomputable def ec60404_4710_1_1650 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1585

@[reducible] noncomputable def ec60404_4710_1_1651 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_65

@[reducible] noncomputable def ec60404_4710_1_1652 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1563

@[reducible] noncomputable def ec60404_4710_1_1653 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_187

@[reducible] noncomputable def ec60404_4710_1_1654 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_64

@[reducible] noncomputable def ec60404_4710_1_1655 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1571

@[reducible] noncomputable def ec60404_4710_1_1656 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1582

@[reducible] noncomputable def ec60404_4710_1_1657 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_516

@[reducible] noncomputable def ec60404_4710_1_1658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1573

@[reducible] noncomputable def ec60404_4710_1_1659 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_1581

@[reducible] noncomputable def ec60404_4710_1_1660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1575

@[reducible] noncomputable def ec60404_4710_1_1661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1587

@[reducible] noncomputable def ec60404_4710_1_1662 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_187

@[reducible] noncomputable def ec60404_4710_1_1663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1597

@[reducible] noncomputable def ec60404_4710_1_1664 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_65

@[reducible] noncomputable def ec60404_4710_1_1665 :
    Nat :=
  ec60404_4710_1_1100 ec60404_4710_1_1038

@[reducible] noncomputable def ec60404_4710_1_1666 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_64

@[reducible] noncomputable def ec60404_4710_1_1667 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_516

@[reducible] noncomputable def ec60404_4710_1_1668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1569

@[reducible] noncomputable def ec60404_4710_1_1669 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1589

@[reducible] noncomputable def ec60404_4710_1_1670 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1588

@[reducible] noncomputable def ec60404_4710_1_1671 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1579

@[reducible] noncomputable def ec60404_4710_1_1673 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_44

@[reducible] noncomputable def ec60404_4710_1_1674 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_927

@[reducible] noncomputable def ec60404_4710_1_1675 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1593

@[reducible] noncomputable def ec60404_4710_1_1676 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1561

@[reducible] noncomputable def ec60404_4710_1_1677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1591

@[reducible] noncomputable def ec60404_4710_1_1678 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (j : Nat) ↦ ec60404_4710_1_874 (ec60404_4710_1_1250 j)

@[reducible] noncomputable def ec60404_4710_1_1679 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100) :=
  ec60404_4710_1_193 ec60404_4710_1_1249 ec60404_4710_1_587

@[reducible] noncomputable def ec60404_4710_1_1680 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1362724365022201115061251292528639)) ec60404_4710_1_1594

@[reducible] noncomputable def ec60404_4710_1_1681 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1628

@[reducible] noncomputable def ec60404_4710_1_1682 :
    Nat :=
  ec60404_4710_1_121 ec60404_4710_1_1586

@[reducible] noncomputable def ec60404_4710_1_1683 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1660

@[reducible] noncomputable def ec60404_4710_1_1684 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1628

@[reducible] noncomputable def ec60404_4710_1_1685 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1660

@[reducible] noncomputable def ec60404_4710_1_1686 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1663

@[reducible] noncomputable def ec60404_4710_1_1687 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_147

@[reducible] noncomputable def ec60404_4710_1_1688 :
    Nat :=
  Nat.add ec60404_4710_1_935 ec60404_4710_1_1214

@[reducible] noncomputable def ec60404_4710_1_1689 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_1664

@[reducible] noncomputable def ec60404_4710_1_1690 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_275

@[reducible] noncomputable def ec60404_4710_1_1691 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_82) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_82 (ec60404_4710_1_1290 D R) ec60404_4710_1_554

@[reducible] noncomputable def ec60404_4710_1_1692 :
    Nat :=
  Nat.add ec60404_4710_1_1263 ec60404_4710_1_815

@[reducible] noncomputable def ec60404_4710_1_1693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1626

@[reducible] noncomputable def ec60404_4710_1_1694 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_179

@[reducible] noncomputable def ec60404_4710_1_1695 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_144

@[reducible] noncomputable def ec60404_4710_1_1696 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_580

@[reducible] noncomputable def ec60404_4710_1_1697 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1225996432692711086753140035645447601285111450516966604800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_28) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_28 ec60404_4710_1_232 (ec60404_4710_1_1405 D R)

@[reducible] noncomputable def ec60404_4710_1_1698 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_179

@[reducible] noncomputable def ec60404_4710_1_1699 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_28

@[reducible] noncomputable def ec60404_4710_1_1700 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_186) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_296 (ec60404_4710_1_939 R) (ec60404_4710_1_1047 D)

@[reducible] noncomputable def ec60404_4710_1_1701 :
    Nat :=
  Nat.add ec60404_4710_1_1217 ec60404_4710_1_910

@[reducible] noncomputable def ec60404_4710_1_1702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1677

@[reducible] noncomputable def ec60404_4710_1_1703 :
    Nat :=
  Nat.add ec60404_4710_1_1313 ec60404_4710_1_751

@[reducible] noncomputable def ec60404_4710_1_1704 :
    Nat :=
  ec60404_4710_1_1684 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1705 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_944

@[reducible] noncomputable def ec60404_4710_1_1706 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_4710_1_1664

@[reducible] noncomputable def ec60404_4710_1_1707 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_840

@[reducible] noncomputable def ec60404_4710_1_1708 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_840

@[reducible] noncomputable def ec60404_4710_1_1709 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_147

@[reducible] noncomputable def ec60404_4710_1_1710 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1643

@[reducible] noncomputable def ec60404_4710_1_1711 :
    Nat :=
  Nat.add ec60404_4710_1_1319 ec60404_4710_1_732

@[reducible] noncomputable def ec60404_4710_1_1712 :
    Nat :=
  Nat.add ec60404_4710_1_1346 ec60404_4710_1_762

@[reducible] noncomputable def ec60404_4710_1_1713 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_37) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_37 ec60404_4710_1_232 (ec60404_4710_1_1403 D R)

@[reducible] noncomputable def ec60404_4710_1_1714 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_580

@[reducible] noncomputable def ec60404_4710_1_1715 :
    Nat :=
  Nat.add ec60404_4710_1_1227 ec60404_4710_1_899

@[reducible] noncomputable def ec60404_4710_1_1716 :
    Nat :=
  ec60404_4710_1_1681 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1717 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_275

@[reducible] noncomputable def ec60404_4710_1_1718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1661

@[reducible] noncomputable def ec60404_4710_1_1719 :
    Nat :=
  Nat.add ec60404_4710_1_1215 ec60404_4710_1_914

@[reducible] noncomputable def ec60404_4710_1_1720 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1640

@[reducible] noncomputable def ec60404_4710_1_1721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1668

@[reducible] noncomputable def ec60404_4710_1_1722 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1651

@[reducible] noncomputable def ec60404_4710_1_1723 :
    Nat :=
  ec60404_4710_1_1683 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1724 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_944

@[reducible] noncomputable def ec60404_4710_1_1726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1632

@[reducible] noncomputable def ec60404_4710_1_1727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1658

@[reducible] noncomputable def ec60404_4710_1_1728 :
    Nat :=
  Nat.add ec60404_4710_1_1327 ec60404_4710_1_786

@[reducible] noncomputable def ec60404_4710_1_1729 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_4) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_4 ec60404_4710_1_232 (ec60404_4710_1_1410 D R)

@[reducible] noncomputable def ec60404_4710_1_1730 :
    Nat :=
  ec60404_4710_1_712 ec60404_4710_1_1370

@[reducible] noncomputable def ec60404_4710_1_1731 :
    Nat :=
  ec60404_4710_1_1685 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1732 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_144

@[reducible] noncomputable def ec60404_4710_1_1733 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_28

@[reducible] noncomputable def ec60404_4710_1_1734 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 478904856520590267821865507786920766090513090134671359)) ec60404_4710_1_1620

@[reducible] noncomputable def ec60404_4710_1_1735 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (j : Nat) ↦ ec60404_4710_1_277 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j)

@[reducible] noncomputable def ec60404_4710_1_1736 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299315535325368917388666189954833335882625446354943789)) ec60404_4710_1_1676

@[reducible] noncomputable def ec60404_4710_1_1737 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (D : Nat) ↦ ec60404_4710_1_277 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D)

@[reducible] noncomputable def ec60404_4710_1_1738 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_4710_1_170) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_4710_1_170 ec60404_4710_1_130 ec60404_4710_1_1417

@[reducible] noncomputable def ec60404_4710_1_1739 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_1709

@[reducible] noncomputable def ec60404_4710_1_1740 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9807971461541688684986231993317053810506041712504938168294)) ec60404_4710_1_1627

@[reducible] noncomputable def ec60404_4710_1_1741 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1704

@[reducible] noncomputable def ec60404_4710_1_1742 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1723

@[reducible] noncomputable def ec60404_4710_1_1743 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1732

@[reducible] noncomputable def ec60404_4710_1_1744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1718

@[reducible] noncomputable def ec60404_4710_1_1745 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1733

@[reducible] noncomputable def ec60404_4710_1_1746 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_334

@[reducible] noncomputable def ec60404_4710_1_1747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1727

@[reducible] noncomputable def ec60404_4710_1_1748 :
    Nat :=
  Nat.add ec60404_4710_1_1252 ec60404_4710_1_937

@[reducible] noncomputable def ec60404_4710_1_1749 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_81

@[reducible] noncomputable def ec60404_4710_1_1750 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1733

@[reducible] noncomputable def ec60404_4710_1_1751 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1723

@[reducible] noncomputable def ec60404_4710_1_1752 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1723

@[reducible] noncomputable def ec60404_4710_1_1753 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_29

@[reducible] noncomputable def ec60404_4710_1_1754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1726

@[reducible] noncomputable def ec60404_4710_1_1755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1686

@[reducible] noncomputable def ec60404_4710_1_1756 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1733

@[reducible] noncomputable def ec60404_4710_1_1757 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_758

@[reducible] noncomputable def ec60404_4710_1_1758 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_888

@[reducible] noncomputable def ec60404_4710_1_1759 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1716

@[reducible] noncomputable def ec60404_4710_1_1760 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_483

@[reducible] noncomputable def ec60404_4710_1_1761 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_325

@[reducible] noncomputable def ec60404_4710_1_1762 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_200

@[reducible] noncomputable def ec60404_4710_1_1763 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_1031

@[reducible] noncomputable def ec60404_4710_1_1764 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_483

@[reducible] noncomputable def ec60404_4710_1_1765 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_1031

@[reducible] noncomputable def ec60404_4710_1_1766 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1704

@[reducible] noncomputable def ec60404_4710_1_1767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1702

@[reducible] noncomputable def ec60404_4710_1_1768 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1695

@[reducible] noncomputable def ec60404_4710_1_1769 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_81

@[reducible] noncomputable def ec60404_4710_1_1770 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1699

@[reducible] noncomputable def ec60404_4710_1_1771 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1704

@[reducible] noncomputable def ec60404_4710_1_1772 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_265

@[reducible] noncomputable def ec60404_4710_1_1773 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1693

@[reducible] noncomputable def ec60404_4710_1_1774 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_29

@[reducible] noncomputable def ec60404_4710_1_1775 :
    Nat :=
  Nat.add ec60404_4710_1_948 ec60404_4710_1_1221

@[reducible] noncomputable def ec60404_4710_1_1776 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_325

@[reducible] noncomputable def ec60404_4710_1_1777 :
    Nat :=
  ec60404_4710_1_806 ec60404_4710_1_1390

@[reducible] noncomputable def ec60404_4710_1_1778 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_265

@[reducible] noncomputable def ec60404_4710_1_1779 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_888

@[reducible] noncomputable def ec60404_4710_1_1780 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_4710_1_1698

@[reducible] noncomputable def ec60404_4710_1_1781 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1731

@[reducible] noncomputable def ec60404_4710_1_1782 :
    Nat :=
  ec60404_4710_1_806 ec60404_4710_1_1374

@[reducible] noncomputable def ec60404_4710_1_1783 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_758

@[reducible] noncomputable def ec60404_4710_1_1784 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_200

@[reducible] noncomputable def ec60404_4710_1_1785 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_1698

@[reducible] noncomputable def ec60404_4710_1_1786 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_334

@[reducible] noncomputable def ec60404_4710_1_1787 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1694

@[reducible] noncomputable def ec60404_4710_1_1788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1721

@[reducible] noncomputable def ec60404_4710_1_1789 :
    Nat :=
  ec60404_4710_1_34 ec60404_4710_1_1720

@[reducible] noncomputable def ec60404_4710_1_1790 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_1703

@[reducible] noncomputable def ec60404_4710_1_1791 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_1701

@[reducible] noncomputable def ec60404_4710_1_1792 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1767

@[reducible] noncomputable def ec60404_4710_1_1793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1773

@[reducible] noncomputable def ec60404_4710_1_1794 :
    Nat :=
  Nat.mul (nat_lit 5) ec60404_4710_1_1784

@[reducible] noncomputable def ec60404_4710_1_1795 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1747

@[reducible] noncomputable def ec60404_4710_1_1796 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1758

@[reducible] noncomputable def ec60404_4710_1_1797 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_489

@[reducible] noncomputable def ec60404_4710_1_1798 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1784

@[reducible] noncomputable def ec60404_4710_1_1799 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec60404_4710_1_477 (ec60404_4710_1_1554 R)

@[reducible] noncomputable def ec60404_4710_1_1800 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_1075

@[reducible] noncomputable def ec60404_4710_1_1801 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_945

@[reducible] noncomputable def ec60404_4710_1_1802 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1762

@[reducible] noncomputable def ec60404_4710_1_1803 :
    Nat :=
  Nat.add ec60404_4710_1_1359 ec60404_4710_1_876

@[reducible] noncomputable def ec60404_4710_1_1804 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec60404_4710_1_477 (ec60404_4710_1_1549 R)

@[reducible] noncomputable def ec60404_4710_1_1805 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_201

@[reducible] noncomputable def ec60404_4710_1_1806 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_311

@[reducible] noncomputable def ec60404_4710_1_1807 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1763

@[reducible] noncomputable def ec60404_4710_1_1808 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1769

@[reducible] noncomputable def ec60404_4710_1_1809 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_409

@[reducible] noncomputable def ec60404_4710_1_1810 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_161

@[reducible] noncomputable def ec60404_4710_1_1811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1744

@[reducible] noncomputable def ec60404_4710_1_1812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1788

@[reducible] noncomputable def ec60404_4710_1_1813 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1749

@[reducible] noncomputable def ec60404_4710_1_1814 :
    Nat :=
  ec60404_4710_1_881 ec60404_4710_1_1381

@[reducible] noncomputable def ec60404_4710_1_1816 :
    Nat :=
  Nat.add ec60404_4710_1_1181 ec60404_4710_1_1067

@[reducible] noncomputable def ec60404_4710_1_1817 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1761

@[reducible] noncomputable def ec60404_4710_1_1818 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_437

@[reducible] noncomputable def ec60404_4710_1_1819 :
    Nat :=
  ec60404_4710_1_881 ec60404_4710_1_1363

@[reducible] noncomputable def ec60404_4710_1_1820 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_489

@[reducible] noncomputable def ec60404_4710_1_1821 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_669

@[reducible] noncomputable def ec60404_4710_1_1824 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_827

@[reducible] noncomputable def ec60404_4710_1_1825 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_827

@[reducible] noncomputable def ec60404_4710_1_1827 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_1769

@[reducible] noncomputable def ec60404_4710_1_1828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1755

@[reducible] noncomputable def ec60404_4710_1_1830 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_409

@[reducible] noncomputable def ec60404_4710_1_1833 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_1075

@[reducible] noncomputable def ec60404_4710_1_1834 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_945

@[reducible] noncomputable def ec60404_4710_1_1835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1754

@[reducible] noncomputable def ec60404_4710_1_1836 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_161

@[reducible] noncomputable def ec60404_4710_1_1838 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_437

@[reducible] noncomputable def ec60404_4710_1_1839 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_311

@[reducible] noncomputable def ec60404_4710_1_1840 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_669

@[reducible] noncomputable def ec60404_4710_1_1841 :
    Nat :=
  ec60404_4710_1_881 ec60404_4710_1_1367

@[reducible] noncomputable def ec60404_4710_1_1842 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_201

@[reducible] noncomputable def ec60404_4710_1_1845 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 306499108173177771405819749791157872317251261683817512959)) ec60404_4710_1_1756

@[reducible] noncomputable def ec60404_4710_1_1846 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_188) :=
  ec60404_4710_1_321 ec60404_4710_1_1001 ec60404_4710_1_1093

@[reducible] noncomputable def ec60404_4710_1_1847 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_291 (ec60404_4710_1_1631 D R)

@[reducible] noncomputable def ec60404_4710_1_1848 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39231885846166754776100481140656256640673403620977088922200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_144 ec60404_4710_1_1001 ec60404_4710_1_1096

@[reducible] noncomputable def ec60404_4710_1_1849 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 70451199)) ec60404_4710_1_1775

@[reducible] noncomputable def ec60404_4710_1_1850 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13179461651446644170450419613260461682322680581671181352959)) ec60404_4710_1_1752

@[reducible] noncomputable def ec60404_4710_1_1851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_213 ec60404_4710_1_1001 ec60404_4710_1_1102

@[reducible] noncomputable def ec60404_4710_1_1857 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2394524282602951339107964814539358483847138469617336319)) ec60404_4710_1_1741

@[reducible] noncomputable def ec60404_4710_1_1859 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1809

@[reducible] noncomputable def ec60404_4710_1_1860 :
    Nat :=
  ec60404_4710_1_881 ec60404_4710_1_1415

@[reducible] noncomputable def ec60404_4710_1_1861 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1828

@[reducible] noncomputable def ec60404_4710_1_1862 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_624

@[reducible] noncomputable def ec60404_4710_1_1864 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_335

@[reducible] noncomputable def ec60404_4710_1_1865 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_1017

@[reducible] noncomputable def ec60404_4710_1_1867 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1838

@[reducible] noncomputable def ec60404_4710_1_1869 :
    Nat :=
  ec60404_4710_1_1204 ec60404_4710_1_1141

@[reducible] noncomputable def ec60404_4710_1_1870 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_674

@[reducible] noncomputable def ec60404_4710_1_1871 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1842

@[reducible] noncomputable def ec60404_4710_1_1872 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_674

@[reducible] noncomputable def ec60404_4710_1_1873 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_4710_1_303 ec60404_4710_1_1679

@[reducible] noncomputable def ec60404_4710_1_1874 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_1017

@[reducible] noncomputable def ec60404_4710_1_1875 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_908

@[reducible] noncomputable def ec60404_4710_1_1877 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_784

@[reducible] noncomputable def ec60404_4710_1_1878 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_513

@[reducible] noncomputable def ec60404_4710_1_1879 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_335

@[reducible] noncomputable def ec60404_4710_1_1881 :
    Nat :=
  Nat.add ec60404_4710_1_942 ec60404_4710_1_1348

@[reducible] noncomputable def ec60404_4710_1_1882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1835

@[reducible] noncomputable def ec60404_4710_1_1883 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1795

@[reducible] noncomputable def ec60404_4710_1_1884 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_624

@[reducible] noncomputable def ec60404_4710_1_1885 :
    Nat :=
  Nat.add ec60404_4710_1_846 ec60404_4710_1_1444

@[reducible] noncomputable def ec60404_4710_1_1886 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_264

@[reducible] noncomputable def ec60404_4710_1_1887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1811

@[reducible] noncomputable def ec60404_4710_1_1889 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1801

@[reducible] noncomputable def ec60404_4710_1_1890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1792

@[reducible] noncomputable def ec60404_4710_1_1891 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_644

@[reducible] noncomputable def ec60404_4710_1_1892 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_513

@[reducible] noncomputable def ec60404_4710_1_1893 :
    Nat :=
  ec60404_4710_1_1208 ec60404_4710_1_1141

@[reducible] noncomputable def ec60404_4710_1_1894 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_908

@[reducible] noncomputable def ec60404_4710_1_1895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1793

@[reducible] noncomputable def ec60404_4710_1_1896 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1810

@[reducible] noncomputable def ec60404_4710_1_1897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1812

@[reducible] noncomputable def ec60404_4710_1_1898 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_264

@[reducible] noncomputable def ec60404_4710_1_1899 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_784

@[reducible] noncomputable def ec60404_4710_1_1901 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1895

@[reducible] noncomputable def ec60404_4710_1_1902 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_1816

@[reducible] noncomputable def ec60404_4710_1_1905 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1895

@[reducible] noncomputable def ec60404_4710_1_1908 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883

@[reducible] noncomputable def ec60404_4710_1_1909 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1883

@[reducible] noncomputable def ec60404_4710_1_1910 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_444 (ec60404_4710_1_1639 j)

@[reducible] noncomputable def ec60404_4710_1_1914 :
    Nat :=
  Nat.add ec60404_4710_1_1158 ec60404_4710_1_1187

@[reducible] noncomputable def ec60404_4710_1_1916 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_477 (ec60404_4710_1_1678 j)

@[reducible] noncomputable def ec60404_4710_1_1917 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_838

@[reducible] noncomputable def ec60404_4710_1_1918 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1886

@[reducible] noncomputable def ec60404_4710_1_1919 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_1056

@[reducible] noncomputable def ec60404_4710_1_1920 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1861

@[reducible] noncomputable def ec60404_4710_1_1921 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_1056

@[reducible] noncomputable def ec60404_4710_1_1922 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_792

@[reducible] noncomputable def ec60404_4710_1_1923 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_625

@[reducible] noncomputable def ec60404_4710_1_1924 :
    Nat :=
  ec60404_4710_1_1909 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1925 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_514

@[reducible] noncomputable def ec60404_4710_1_1926 :
    Nat :=
  Nat.mul (nat_lit 5) ec60404_4710_1_1886

@[reducible] noncomputable def ec60404_4710_1_1928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1897

@[reducible] noncomputable def ec60404_4710_1_1929 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_469

@[reducible] noncomputable def ec60404_4710_1_1930 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_717

@[reducible] noncomputable def ec60404_4710_1_1931 :
    Nat :=
  Nat.add ec60404_4710_1_1409 ec60404_4710_1_941

@[reducible] noncomputable def ec60404_4710_1_1933 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_792

@[reducible] noncomputable def ec60404_4710_1_1934 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_717

@[reducible] noncomputable def ec60404_4710_1_1935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1890

@[reducible] noncomputable def ec60404_4710_1_1936 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_795

@[reducible] noncomputable def ec60404_4710_1_1937 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_795

@[reducible] noncomputable def ec60404_4710_1_1938 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_975

@[reducible] noncomputable def ec60404_4710_1_1939 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1874

@[reducible] noncomputable def ec60404_4710_1_1940 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_838

@[reducible] noncomputable def ec60404_4710_1_1942 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_1898

@[reducible] noncomputable def ec60404_4710_1_1943 :
    Nat :=
  ec60404_4710_1_1901 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1887

@[reducible] noncomputable def ec60404_4710_1_1945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1882

@[reducible] noncomputable def ec60404_4710_1_1946 :
    Nat :=
  ec60404_4710_1_1905 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1947 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_975

@[reducible] noncomputable def ec60404_4710_1_1948 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_469

@[reducible] noncomputable def ec60404_4710_1_1949 :
    Nat :=
  ec60404_4710_1_1908 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_1950 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_514

@[reducible] noncomputable def ec60404_4710_1_1951 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_1864

@[reducible] noncomputable def ec60404_4710_1_1952 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_625

@[reducible] noncomputable def ec60404_4710_1_1953 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1875

@[reducible] noncomputable def ec60404_4710_1_1955 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_816

@[reducible] noncomputable def ec60404_4710_1_1956 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_926

@[reducible] noncomputable def ec60404_4710_1_1957 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_82

@[reducible] noncomputable def ec60404_4710_1_1958 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_1129

@[reducible] noncomputable def ec60404_4710_1_1959 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1937

@[reducible] noncomputable def ec60404_4710_1_1960 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_926

@[reducible] noncomputable def ec60404_4710_1_1961 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1946

@[reducible] noncomputable def ec60404_4710_1_1964 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_1129

@[reducible] noncomputable def ec60404_4710_1_1965 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1946

@[reducible] noncomputable def ec60404_4710_1_1969 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_626

@[reducible] noncomputable def ec60404_4710_1_1970 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_20

@[reducible] noncomputable def ec60404_4710_1_1973 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738

@[reducible] noncomputable def ec60404_4710_1_1974 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_82

@[reducible] noncomputable def ec60404_4710_1_1975 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_590

@[reducible] noncomputable def ec60404_4710_1_1976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1928

@[reducible] noncomputable def ec60404_4710_1_1977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1935

@[reducible] noncomputable def ec60404_4710_1_1978 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1920

@[reducible] noncomputable def ec60404_4710_1_1979 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_816

@[reducible] noncomputable def ec60404_4710_1_1980 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_477 (ec60404_4710_1_1735 j)

@[reducible] noncomputable def ec60404_4710_1_1981 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1923

@[reducible] noncomputable def ec60404_4710_1_1982 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1944

@[reducible] noncomputable def ec60404_4710_1_1983 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_781

@[reducible] noncomputable def ec60404_4710_1_1984 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_781

@[reducible] noncomputable def ec60404_4710_1_1986 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_1949

@[reducible] noncomputable def ec60404_4710_1_1987 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) ↦ ec60404_4710_1_477 (ec60404_4710_1_1737 D)

@[reducible] noncomputable def ec60404_4710_1_1990 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1036

@[reducible] noncomputable def ec60404_4710_1_1991 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_843

@[reducible] noncomputable def ec60404_4710_1_1992 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1943

@[reducible] noncomputable def ec60404_4710_1_1993 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_864

@[reducible] noncomputable def ec60404_4710_1_1994 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_843

@[reducible] noncomputable def ec60404_4710_1_1995 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_864

@[reducible] noncomputable def ec60404_4710_1_1996 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1036

@[reducible] noncomputable def ec60404_4710_1_1997 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309) :=
  fun (R : Real) ↦ ec60404_4710_1_1174 R (ec60404_4710_1_1253 R)

@[reducible] noncomputable def ec60404_4710_1_1998 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309) :=
  fun (R : Real) ↦ ec60404_4710_1_515 ec60404_4710_1_130 (ec60404_4710_1_1606 R)

@[reducible] noncomputable def ec60404_4710_1_1999 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1949

@[reducible] noncomputable def ec60404_4710_1_2000 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_590

@[reducible] noncomputable def ec60404_4710_1_2001 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_1946

@[reducible] noncomputable def ec60404_4710_1_2002 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_1945

@[reducible] noncomputable def ec60404_4710_1_2003 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_1924

@[reducible] noncomputable def ec60404_4710_1_2005 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_626

@[reducible] noncomputable def ec60404_4710_1_2006 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1949

@[reducible] noncomputable def ec60404_4710_1_2008 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_20

@[reducible] noncomputable def ec60404_4710_1_2009 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_186) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_296 (ec60404_4710_1_244 D) (ec60404_4710_1_1630 D R)

@[reducible] noncomputable def ec60404_4710_1_2016 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_162

@[reducible] noncomputable def ec60404_4710_1_2017 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_835

@[reducible] noncomputable def ec60404_4710_1_2018 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_1982

@[reducible] noncomputable def ec60404_4710_1_2019 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_964

@[reducible] noncomputable def ec60404_4710_1_2020 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_782

@[reducible] noncomputable def ec60404_4710_1_2021 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_964

@[reducible] noncomputable def ec60404_4710_1_2022 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_905

@[reducible] noncomputable def ec60404_4710_1_2023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_1977

@[reducible] noncomputable def ec60404_4710_1_2024 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_909

@[reducible] noncomputable def ec60404_4710_1_2026 :
    Nat :=
  Nat.add ec60404_4710_1_1321 ec60404_4710_1_1121

@[reducible] noncomputable def ec60404_4710_1_2027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_1976

@[reducible] noncomputable def ec60404_4710_1_2028 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1051

@[reducible] noncomputable def ec60404_4710_1_2029 :
    Nat :=
  Nat.add ec60404_4710_1_1137 ec60404_4710_1_1326

@[reducible] noncomputable def ec60404_4710_1_2030 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_1978

@[reducible] noncomputable def ec60404_4710_1_2031 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_184

@[reducible] noncomputable def ec60404_4710_1_2032 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_909

@[reducible] noncomputable def ec60404_4710_1_2033 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_1960

@[reducible] noncomputable def ec60404_4710_1_2034 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_777

@[reducible] noncomputable def ec60404_4710_1_2035 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1051

@[reducible] noncomputable def ec60404_4710_1_2036 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_1970

@[reducible] noncomputable def ec60404_4710_1_2037 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2008

@[reducible] noncomputable def ec60404_4710_1_2038 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_782

@[reducible] noncomputable def ec60404_4710_1_2039 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1974

@[reducible] noncomputable def ec60404_4710_1_2040 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_1993

@[reducible] noncomputable def ec60404_4710_1_2041 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_900

@[reducible] noncomputable def ec60404_4710_1_2042 :
    Nat :=
  Nat.add ec60404_4710_1_1066 ec60404_4710_1_1383

@[reducible] noncomputable def ec60404_4710_1_2043 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2002

@[reducible] noncomputable def ec60404_4710_1_2044 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_835

@[reducible] noncomputable def ec60404_4710_1_2045 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_1970

@[reducible] noncomputable def ec60404_4710_1_2046 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_162

@[reducible] noncomputable def ec60404_4710_1_2048 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_1969

@[reducible] noncomputable def ec60404_4710_1_2049 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_1996

@[reducible] noncomputable def ec60404_4710_1_2050 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_777

@[reducible] noncomputable def ec60404_4710_1_2051 :
    Nat :=
  Nat.add ec60404_4710_1_1514 ec60404_4710_1_895

@[reducible] noncomputable def ec60404_4710_1_2052 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_1190

@[reducible] noncomputable def ec60404_4710_1_2053 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_905

@[reducible] noncomputable def ec60404_4710_1_2054 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_900

@[reducible] noncomputable def ec60404_4710_1_2055 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_184

@[reducible] noncomputable def ec60404_4710_1_2056 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_1190

@[reducible] noncomputable def ec60404_4710_1_2057 :
    Nat :=
  Nat.add ec60404_4710_1_994 ec60404_4710_1_1466

@[reducible] noncomputable def ec60404_4710_1_2058 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 782492223166122850399502490473302057816328105881190014648319)) ec60404_4710_1_2001

@[reducible] noncomputable def ec60404_4710_1_2059 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9353610478917778668388514589856756208286118395248639)) ec60404_4710_1_1999

@[reducible] noncomputable def ec60404_4710_1_2060 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_343) :=
  fun (j : Nat) ↦ ec60404_4710_1_454 ec60404_4710_1_382 (ec60404_4710_1_1590 j)

@[reducible] noncomputable def ec60404_4710_1_2061 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_350) :=
  fun (j : Nat) ↦ ec60404_4710_1_903 (ec60404_4710_1_1583 j)

@[reducible] noncomputable def ec60404_4710_1_2062 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_943

@[reducible] noncomputable def ec60404_4710_1_2063 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_836

@[reducible] noncomputable def ec60404_4710_1_2064 :
    Nat :=
  Nat.add ec60404_4710_1_1224 ec60404_4710_1_1260

@[reducible] noncomputable def ec60404_4710_1_2065 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2035

@[reducible] noncomputable def ec60404_4710_1_2066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2043

@[reducible] noncomputable def ec60404_4710_1_2067 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1034

@[reducible] noncomputable def ec60404_4710_1_2068 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_889

@[reducible] noncomputable def ec60404_4710_1_2069 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_987

@[reducible] noncomputable def ec60404_4710_1_2070 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1034

@[reducible] noncomputable def ec60404_4710_1_2071 :
    Nat :=
  Nat.add ec60404_4710_1_1194 ec60404_4710_1_1339

@[reducible] noncomputable def ec60404_4710_1_2072 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_316

@[reducible] noncomputable def ec60404_4710_1_2073 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_340

@[reducible] noncomputable def ec60404_4710_1_2074 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2021

@[reducible] noncomputable def ec60404_4710_1_2075 :
    Nat :=
  ec60404_4710_1_1300 ec60404_4710_1_1242

@[reducible] noncomputable def ec60404_4710_1_2076 :
    Nat :=
  Nat.add ec60404_4710_1_1364 ec60404_4710_1_1135

@[reducible] noncomputable def ec60404_4710_1_2077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2018

@[reducible] noncomputable def ec60404_4710_1_2078 :
    Nat :=
  Nat.add ec60404_4710_1_1205 ec60404_4710_1_1298

@[reducible] noncomputable def ec60404_4710_1_2079 :
    Nat :=
  ec60404_4710_1_1299 ec60404_4710_1_1242

@[reducible] noncomputable def ec60404_4710_1_2080 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2023

@[reducible] noncomputable def ec60404_4710_1_2081 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_987

@[reducible] noncomputable def ec60404_4710_1_2082 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_849

@[reducible] noncomputable def ec60404_4710_1_2083 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_889

@[reducible] noncomputable def ec60404_4710_1_2084 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_316

@[reducible] noncomputable def ec60404_4710_1_2085 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1109

@[reducible] noncomputable def ec60404_4710_1_2086 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_849

@[reducible] noncomputable def ec60404_4710_1_2087 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2056

@[reducible] noncomputable def ec60404_4710_1_2088 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_963

@[reducible] noncomputable def ec60404_4710_1_2089 :
    Nat :=
  Nat.add ec60404_4710_1_2046 (nat_lit 0)

@[reducible] noncomputable def ec60404_4710_1_2090 :
    Nat :=
  ec60404_4710_1_712 ec60404_4710_1_1777

@[reducible] noncomputable def ec60404_4710_1_2091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2027

@[reducible] noncomputable def ec60404_4710_1_2092 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_836

@[reducible] noncomputable def ec60404_4710_1_2093 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2030

@[reducible] noncomputable def ec60404_4710_1_2094 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1109

@[reducible] noncomputable def ec60404_4710_1_2095 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_943

@[reducible] noncomputable def ec60404_4710_1_2096 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_963

@[reducible] noncomputable def ec60404_4710_1_2097 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_340

@[reducible] noncomputable def ec60404_4710_1_2098 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_181) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_181 ec60404_4710_1_364 (ec60404_4710_1_1713 D R)

@[reducible] noncomputable def ec60404_4710_1_2099 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1049)) ec60404_4710_1_2042

@[reducible] noncomputable def ec60404_4710_1_2100 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_149) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_149 ec60404_4710_1_364 (ec60404_4710_1_1729 D R)

@[reducible] noncomputable def ec60404_4710_1_2101 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2029

@[reducible] noncomputable def ec60404_4710_1_2102 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_162) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_162 ec60404_4710_1_364 (ec60404_4710_1_1691 D R)

@[reducible] noncomputable def ec60404_4710_1_2103 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_933

@[reducible] noncomputable def ec60404_4710_1_2104 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_458

@[reducible] noncomputable def ec60404_4710_1_2105 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_470

@[reducible] noncomputable def ec60404_4710_1_2106 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1168

@[reducible] noncomputable def ec60404_4710_1_2107 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_458

@[reducible] noncomputable def ec60404_4710_1_2108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2066

@[reducible] noncomputable def ec60404_4710_1_2109 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2097

@[reducible] noncomputable def ec60404_4710_1_2110 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_343) :=
  fun (j : Nat) ↦ ec60404_4710_1_454 (ec60404_4710_1_988 j) (ec60404_4710_1_1398 j)

@[reducible] noncomputable def ec60404_4710_1_2111 :
    Nat :=
  Nat.add ec60404_4710_1_1416 ec60404_4710_1_1110

@[reducible] noncomputable def ec60404_4710_1_2112 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2069

@[reducible] noncomputable def ec60404_4710_1_2113 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2092

@[reducible] noncomputable def ec60404_4710_1_2114 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2073

@[reducible] noncomputable def ec60404_4710_1_2115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2080

@[reducible] noncomputable def ec60404_4710_1_2116 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_954

@[reducible] noncomputable def ec60404_4710_1_2117 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_470

@[reducible] noncomputable def ec60404_4710_1_2118 :
    Nat :=
  Nat.mul (nat_lit 5) ec60404_4710_1_2073

@[reducible] noncomputable def ec60404_4710_1_2119 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_892

@[reducible] noncomputable def ec60404_4710_1_2120 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2068

@[reducible] noncomputable def ec60404_4710_1_2121 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_933

@[reducible] noncomputable def ec60404_4710_1_2122 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1007

@[reducible] noncomputable def ec60404_4710_1_2123 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_892

@[reducible] noncomputable def ec60404_4710_1_2124 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1005

@[reducible] noncomputable def ec60404_4710_1_2125 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2075

@[reducible] noncomputable def ec60404_4710_1_2126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2091

@[reducible] noncomputable def ec60404_4710_1_2127 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1168

@[reducible] noncomputable def ec60404_4710_1_2128 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_954

@[reducible] noncomputable def ec60404_4710_1_2129 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1090

@[reducible] noncomputable def ec60404_4710_1_2130 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1002

@[reducible] noncomputable def ec60404_4710_1_2131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2093

@[reducible] noncomputable def ec60404_4710_1_2132 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1005

@[reducible] noncomputable def ec60404_4710_1_2133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2077

@[reducible] noncomputable def ec60404_4710_1_2134 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1090

@[reducible] noncomputable def ec60404_4710_1_2135 :
    Nat :=
  Nat.add ec60404_4710_1_1142 ec60404_4710_1_1462

@[reducible] noncomputable def ec60404_4710_1_2136 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1007

@[reducible] noncomputable def ec60404_4710_1_2137 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_4710_1_2084

@[reducible] noncomputable def ec60404_4710_1_2138 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2096

@[reducible] noncomputable def ec60404_4710_1_2139 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1002

@[reducible] noncomputable def ec60404_4710_1_2140 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_2089

@[reducible] noncomputable def ec60404_4710_1_2141 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_955

@[reducible] noncomputable def ec60404_4710_1_2142 :
    Nat :=
  Nat.add ec60404_4710_1_1478 ec60404_4710_1_1126

@[reducible] noncomputable def ec60404_4710_1_2143 :
    Nat :=
  Nat.add ec60404_4710_1_1128 ec60404_4710_1_1485

@[reducible] noncomputable def ec60404_4710_1_2144 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1052

@[reducible] noncomputable def ec60404_4710_1_2145 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1210

@[reducible] noncomputable def ec60404_4710_1_2146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2133

@[reducible] noncomputable def ec60404_4710_1_2147 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_981

@[reducible] noncomputable def ec60404_4710_1_2148 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1019

@[reducible] noncomputable def ec60404_4710_1_2149 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_2124

@[reducible] noncomputable def ec60404_4710_1_2150 :
    Nat :=
  Nat.add ec60404_4710_1_1426 ec60404_4710_1_1173

@[reducible] noncomputable def ec60404_4710_1_2151 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1052

@[reducible] noncomputable def ec60404_4710_1_2152 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2124

@[reducible] noncomputable def ec60404_4710_1_2153 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2130

@[reducible] noncomputable def ec60404_4710_1_2154 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1210

@[reducible] noncomputable def ec60404_4710_1_2155 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1151

@[reducible] noncomputable def ec60404_4710_1_2156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2115

@[reducible] noncomputable def ec60404_4710_1_2157 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1064

@[reducible] noncomputable def ec60404_4710_1_2158 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_955

@[reducible] noncomputable def ec60404_4710_1_2159 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_588

@[reducible] noncomputable def ec60404_4710_1_2160 :
    Nat :=
  Nat.add ec60404_4710_1_1338 ec60404_4710_1_1289

@[reducible] noncomputable def ec60404_4710_1_2161 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_591

@[reducible] noncomputable def ec60404_4710_1_2162 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_588

@[reducible] noncomputable def ec60404_4710_1_2163 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1072

@[reducible] noncomputable def ec60404_4710_1_2164 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1019

@[reducible] noncomputable def ec60404_4710_1_2165 :
    Nat :=
  ec60404_4710_1_806 ec60404_4710_1_1819

@[reducible] noncomputable def ec60404_4710_1_2166 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1064

@[reducible] noncomputable def ec60404_4710_1_2167 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1072

@[reducible] noncomputable def ec60404_4710_1_2168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2131

@[reducible] noncomputable def ec60404_4710_1_2169 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_981

@[reducible] noncomputable def ec60404_4710_1_2170 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_591

@[reducible] noncomputable def ec60404_4710_1_2171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2108

@[reducible] noncomputable def ec60404_4710_1_2172 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1151

@[reducible] noncomputable def ec60404_4710_1_2173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2126

@[reducible] noncomputable def ec60404_4710_1_2174 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec60404_4710_1_2111

@[reducible] noncomputable def ec60404_4710_1_2175 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1076

@[reducible] noncomputable def ec60404_4710_1_2176 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1026

@[reducible] noncomputable def ec60404_4710_1_2177 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_791

@[reducible] noncomputable def ec60404_4710_1_2178 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1111

@[reducible] noncomputable def ec60404_4710_1_2179 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1123

@[reducible] noncomputable def ec60404_4710_1_2180 :
    Nat :=
  Nat.add ec60404_4710_1_978 ec60404_4710_1_1692

@[reducible] noncomputable def ec60404_4710_1_2181 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1156

@[reducible] noncomputable def ec60404_4710_1_2182 :
    Nat :=
  Nat.add ec60404_4710_1_1144 ec60404_4710_1_1517

@[reducible] noncomputable def ec60404_4710_1_2183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2171

@[reducible] noncomputable def ec60404_4710_1_2184 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1026

@[reducible] noncomputable def ec60404_4710_1_2185 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2167

@[reducible] noncomputable def ec60404_4710_1_2186 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1156

@[reducible] noncomputable def ec60404_4710_1_2187 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_778

@[reducible] noncomputable def ec60404_4710_1_2188 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2151

@[reducible] noncomputable def ec60404_4710_1_2189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2173

@[reducible] noncomputable def ec60404_4710_1_2190 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2148

@[reducible] noncomputable def ec60404_4710_1_2191 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2155

@[reducible] noncomputable def ec60404_4710_1_2192 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2162

@[reducible] noncomputable def ec60404_4710_1_2193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2168

@[reducible] noncomputable def ec60404_4710_1_2194 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1185

@[reducible] noncomputable def ec60404_4710_1_2195 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_791

@[reducible] noncomputable def ec60404_4710_1_2196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2146

@[reducible] noncomputable def ec60404_4710_1_2197 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1111

@[reducible] noncomputable def ec60404_4710_1_2198 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1076

@[reducible] noncomputable def ec60404_4710_1_2199 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1185

@[reducible] noncomputable def ec60404_4710_1_2200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2156

@[reducible] noncomputable def ec60404_4710_1_2201 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1123

@[reducible] noncomputable def ec60404_4710_1_2202 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_778

@[reducible] noncomputable def ec60404_4710_1_2203 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1024

@[reducible] noncomputable def ec60404_4710_1_2204 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2166

@[reducible] noncomputable def ec60404_4710_1_2205 :
    Nat :=
  Nat.add ec60404_4710_1_1149 ec60404_4710_1_1531

@[reducible] noncomputable def ec60404_4710_1_2206 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1024

@[reducible] noncomputable def ec60404_4710_1_2207 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1258

@[reducible] noncomputable def ec60404_4710_1_2208 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1258

@[reducible] noncomputable def ec60404_4710_1_2209 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec60404_4710_1_636 (ec60404_4710_1_1998 R)

@[reducible] noncomputable def ec60404_4710_1_2212 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_2143

@[reducible] noncomputable def ec60404_4710_1_2216 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec60404_4710_1_636 (ec60404_4710_1_1997 R)

@[reducible] noncomputable def ec60404_4710_1_2221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2200

@[reducible] noncomputable def ec60404_4710_1_2222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2196

@[reducible] noncomputable def ec60404_4710_1_2223 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1177

@[reducible] noncomputable def ec60404_4710_1_2224 :
    Nat :=
  ec60404_4710_1_1406 ec60404_4710_1_1316

@[reducible] noncomputable def ec60404_4710_1_2226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2183

@[reducible] noncomputable def ec60404_4710_1_2227 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1188

@[reducible] noncomputable def ec60404_4710_1_2228 :
    Nat :=
  Nat.add ec60404_4710_1_1432 ec60404_4710_1_1259

@[reducible] noncomputable def ec60404_4710_1_2231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2189

@[reducible] noncomputable def ec60404_4710_1_2232 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_871

@[reducible] noncomputable def ec60404_4710_1_2233 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1070

@[reducible] noncomputable def ec60404_4710_1_2234 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1130

@[reducible] noncomputable def ec60404_4710_1_2235 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_871

@[reducible] noncomputable def ec60404_4710_1_2236 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1177

@[reducible] noncomputable def ec60404_4710_1_2237 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1077

@[reducible] noncomputable def ec60404_4710_1_2238 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_862

@[reducible] noncomputable def ec60404_4710_1_2239 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_2176

@[reducible] noncomputable def ec60404_4710_1_2242 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1169

@[reducible] noncomputable def ec60404_4710_1_2243 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1070

@[reducible] noncomputable def ec60404_4710_1_2244 :
    Nat :=
  ec60404_4710_1_1407 ec60404_4710_1_1316

@[reducible] noncomputable def ec60404_4710_1_2245 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1130

@[reducible] noncomputable def ec60404_4710_1_2246 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2177

@[reducible] noncomputable def ec60404_4710_1_2247 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1220

@[reducible] noncomputable def ec60404_4710_1_2248 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1188

@[reducible] noncomputable def ec60404_4710_1_2249 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1077

@[reducible] noncomputable def ec60404_4710_1_2250 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1220

@[reducible] noncomputable def ec60404_4710_1_2251 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_862

@[reducible] noncomputable def ec60404_4710_1_2252 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_2177

@[reducible] noncomputable def ec60404_4710_1_2253 :
    Nat :=
  Nat.add ec60404_4710_1_1343 ec60404_4710_1_1366

@[reducible] noncomputable def ec60404_4710_1_2254 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_2178

@[reducible] noncomputable def ec60404_4710_1_2255 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2178

@[reducible] noncomputable def ec60404_4710_1_2258 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2203

@[reducible] noncomputable def ec60404_4710_1_2259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2193

@[reducible] noncomputable def ec60404_4710_1_2260 :
    Nat :=
  Nat.add ec60404_4710_1_1269 ec60404_4710_1_1450

@[reducible] noncomputable def ec60404_4710_1_2261 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1146 R (ec60404_4710_1_1648 D R)

@[reducible] noncomputable def ec60404_4710_1_2262 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_277 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R)

@[reducible] noncomputable def ec60404_4710_1_2263 :
    Nat :=
  ec60404_4710_1_124 ec60404_4710_1_2182

@[reducible] noncomputable def ec60404_4710_1_2264 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1134

@[reducible] noncomputable def ec60404_4710_1_2265 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1179

@[reducible] noncomputable def ec60404_4710_1_2266 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1179

@[reducible] noncomputable def ec60404_4710_1_2267 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1152

@[reducible] noncomputable def ec60404_4710_1_2268 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1152

@[reducible] noncomputable def ec60404_4710_1_2269 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_885

@[reducible] noncomputable def ec60404_4710_1_2270 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2237

@[reducible] noncomputable def ec60404_4710_1_2271 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_672 (ec60404_4710_1_2061 j)

@[reducible] noncomputable def ec60404_4710_1_2272 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1244

@[reducible] noncomputable def ec60404_4710_1_2274 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1134

@[reducible] noncomputable def ec60404_4710_1_2275 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_897

@[reducible] noncomputable def ec60404_4710_1_2276 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2227

@[reducible] noncomputable def ec60404_4710_1_2277 :
    Nat :=
  Nat.add ec60404_4710_1_1565 ec60404_4710_1_1176

@[reducible] noncomputable def ec60404_4710_1_2278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2221

@[reducible] noncomputable def ec60404_4710_1_2279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2222

@[reducible] noncomputable def ec60404_4710_1_2280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2226

@[reducible] noncomputable def ec60404_4710_1_2281 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1233

@[reducible] noncomputable def ec60404_4710_1_2284 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_885

@[reducible] noncomputable def ec60404_4710_1_2286 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2243

@[reducible] noncomputable def ec60404_4710_1_2287 :
    Nat :=
  Nat.add ec60404_4710_1_1191 ec60404_4710_1_1595

@[reducible] noncomputable def ec60404_4710_1_2290 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1226

@[reducible] noncomputable def ec60404_4710_1_2291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2259

@[reducible] noncomputable def ec60404_4710_1_2292 :
    Nat :=
  Nat.add ec60404_4710_1_1522 ec60404_4710_1_1222

@[reducible] noncomputable def ec60404_4710_1_2293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2231

@[reducible] noncomputable def ec60404_4710_1_2294 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2232

@[reducible] noncomputable def ec60404_4710_1_2295 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1244

@[reducible] noncomputable def ec60404_4710_1_2298 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_647 (ec60404_4710_1_2060 j)

@[reducible] noncomputable def ec60404_4710_1_2299 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2245

@[reducible] noncomputable def ec60404_4710_1_2300 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1226

@[reducible] noncomputable def ec60404_4710_1_2301 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_897

@[reducible] noncomputable def ec60404_4710_1_2302 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1233

@[reducible] noncomputable def ec60404_4710_1_2303 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1278

@[reducible] noncomputable def ec60404_4710_1_2304 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1278

@[reducible] noncomputable def ec60404_4710_1_2306 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2253

@[reducible] noncomputable def ec60404_4710_1_2307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_221) :=
  ec60404_4710_1_269 ec60404_4710_1_1249 ec60404_4710_1_1368

@[reducible] noncomputable def ec60404_4710_1_2310 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1172

@[reducible] noncomputable def ec60404_4710_1_2311 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2268

@[reducible] noncomputable def ec60404_4710_1_2312 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1274

@[reducible] noncomputable def ec60404_4710_1_2313 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1237

@[reducible] noncomputable def ec60404_4710_1_2314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2278

@[reducible] noncomputable def ec60404_4710_1_2315 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2301

@[reducible] noncomputable def ec60404_4710_1_2316 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1312

@[reducible] noncomputable def ec60404_4710_1_2317 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1312

@[reducible] noncomputable def ec60404_4710_1_2318 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1275

@[reducible] noncomputable def ec60404_4710_1_2319 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1287

@[reducible] noncomputable def ec60404_4710_1_2320 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1161

@[reducible] noncomputable def ec60404_4710_1_2321 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_991

@[reducible] noncomputable def ec60404_4710_1_2322 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1237

@[reducible] noncomputable def ec60404_4710_1_2323 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_991

@[reducible] noncomputable def ec60404_4710_1_2324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2293

@[reducible] noncomputable def ec60404_4710_1_2325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2279

@[reducible] noncomputable def ec60404_4710_1_2326 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2265

@[reducible] noncomputable def ec60404_4710_1_2327 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_976

@[reducible] noncomputable def ec60404_4710_1_2328 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1274

@[reducible] noncomputable def ec60404_4710_1_2329 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2264

@[reducible] noncomputable def ec60404_4710_1_2330 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_976

@[reducible] noncomputable def ec60404_4710_1_2331 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1161

@[reducible] noncomputable def ec60404_4710_1_2332 :
    Nat :=
  Nat.add ec60404_4710_1_1257 ec60404_4710_1_1536

@[reducible] noncomputable def ec60404_4710_1_2333 :
    Nat :=
  Nat.add ec60404_4710_1_1475 ec60404_4710_1_1322

@[reducible] noncomputable def ec60404_4710_1_2334 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1172

@[reducible] noncomputable def ec60404_4710_1_2335 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1275

@[reducible] noncomputable def ec60404_4710_1_2336 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1287

@[reducible] noncomputable def ec60404_4710_1_2337 :
    Nat :=
  Nat.add ec60404_4710_1_1436 ec60404_4710_1_1386

@[reducible] noncomputable def ec60404_4710_1_2338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2291

@[reducible] noncomputable def ec60404_4710_1_2339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2280

@[reducible] noncomputable def ec60404_4710_1_2340 :
    Nat :=
  Nat.add ec60404_4710_1_1624 ec60404_4710_1_1165

@[reducible] noncomputable def ec60404_4710_1_2341 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j : Nat) ↦ ec60404_4710_1_647 (ec60404_4710_1_2110 j)

@[reducible] noncomputable def ec60404_4710_1_2345 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2292

@[reducible] noncomputable def ec60404_4710_1_2346 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_2277

@[reducible] noncomputable def ec60404_4710_1_2348 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1272

@[reducible] noncomputable def ec60404_4710_1_2349 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1340

@[reducible] noncomputable def ec60404_4710_1_2350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2324

@[reducible] noncomputable def ec60404_4710_1_2351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2314

@[reducible] noncomputable def ec60404_4710_1_2352 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1230

@[reducible] noncomputable def ec60404_4710_1_2353 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1317

@[reducible] noncomputable def ec60404_4710_1_2354 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1238

@[reducible] noncomputable def ec60404_4710_1_2355 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1372

@[reducible] noncomputable def ec60404_4710_1_2356 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1003

@[reducible] noncomputable def ec60404_4710_1_2357 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1025

@[reducible] noncomputable def ec60404_4710_1_2358 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1340

@[reducible] noncomputable def ec60404_4710_1_2359 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2321

@[reducible] noncomputable def ec60404_4710_1_2360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2325

@[reducible] noncomputable def ec60404_4710_1_2361 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1342

@[reducible] noncomputable def ec60404_4710_1_2363 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1238

@[reducible] noncomputable def ec60404_4710_1_2364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2339

@[reducible] noncomputable def ec60404_4710_1_2365 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1372

@[reducible] noncomputable def ec60404_4710_1_2366 :
    Nat :=
  Nat.add ec60404_4710_1_1184 ec60404_4710_1_1719

@[reducible] noncomputable def ec60404_4710_1_2367 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1230

@[reducible] noncomputable def ec60404_4710_1_2368 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2328

@[reducible] noncomputable def ec60404_4710_1_2369 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1317

@[reducible] noncomputable def ec60404_4710_1_2370 :
    Nat :=
  Nat.add ec60404_4710_1_1577 ec60404_4710_1_1267

@[reducible] noncomputable def ec60404_4710_1_2371 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2335

@[reducible] noncomputable def ec60404_4710_1_2372 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1025

@[reducible] noncomputable def ec60404_4710_1_2374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2338

@[reducible] noncomputable def ec60404_4710_1_2375 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_4710_1_2327

@[reducible] noncomputable def ec60404_4710_1_2376 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1342

@[reducible] noncomputable def ec60404_4710_1_2377 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1272

@[reducible] noncomputable def ec60404_4710_1_2378 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1225996432692711086753140035645447601285111450516966604800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_200) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1225996432692711086753140035645447601285111450516966604800) ec60404_4710_1_200 ec60404_4710_1_1001 (ec60404_4710_1_1697 D R)

@[reducible] noncomputable def ec60404_4710_1_2379 :
    Nat :=
  Nat.add ec60404_4710_1_1318 ec60404_4710_1_1513

@[reducible] noncomputable def ec60404_4710_1_2380 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1003

@[reducible] noncomputable def ec60404_4710_1_2382 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec60404_4710_1_2337

@[reducible] noncomputable def ec60404_4710_1_2383 :
    Nat :=
  Nat.add ec60404_4710_1_1245 ec60404_4710_1_1711

@[reducible] noncomputable def ec60404_4710_1_2384 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2372

@[reducible] noncomputable def ec60404_4710_1_2385 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1277

@[reducible] noncomputable def ec60404_4710_1_2386 :
    Nat :=
  ec60404_4710_1_1510 ec60404_4710_1_1447

@[reducible] noncomputable def ec60404_4710_1_2387 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1049

@[reducible] noncomputable def ec60404_4710_1_2388 :
    Nat :=
  ec60404_4710_1_1508 ec60404_4710_1_1447

@[reducible] noncomputable def ec60404_4710_1_2389 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1266

@[reducible] noncomputable def ec60404_4710_1_2390 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1382

@[reducible] noncomputable def ec60404_4710_1_2391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2351

@[reducible] noncomputable def ec60404_4710_1_2392 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1277

@[reducible] noncomputable def ec60404_4710_1_2393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2374

@[reducible] noncomputable def ec60404_4710_1_2394 :
    Nat :=
  Nat.add ec60404_4710_1_1239 ec60404_4710_1_1688

@[reducible] noncomputable def ec60404_4710_1_2395 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1266

@[reducible] noncomputable def ec60404_4710_1_2396 :
    Nat :=
  Nat.add ec60404_4710_1_1265 ec60404_4710_1_1638

@[reducible] noncomputable def ec60404_4710_1_2397 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2361

@[reducible] noncomputable def ec60404_4710_1_2398 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2353

@[reducible] noncomputable def ec60404_4710_1_2399 :
    Nat :=
  Nat.add ec60404_4710_1_1248 ec60404_4710_1_1715

@[reducible] noncomputable def ec60404_4710_1_2400 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1311

@[reducible] noncomputable def ec60404_4710_1_2401 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1388

@[reducible] noncomputable def ec60404_4710_1_2402 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1085

@[reducible] noncomputable def ec60404_4710_1_2403 :
    Nat :=
  Nat.add ec60404_4710_1_1633 ec60404_4710_1_1292

@[reducible] noncomputable def ec60404_4710_1_2404 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1388

@[reducible] noncomputable def ec60404_4710_1_2405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2350

@[reducible] noncomputable def ec60404_4710_1_2406 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1382

@[reducible] noncomputable def ec60404_4710_1_2407 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1393

@[reducible] noncomputable def ec60404_4710_1_2408 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1311

@[reducible] noncomputable def ec60404_4710_1_2409 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1049

@[reducible] noncomputable def ec60404_4710_1_2410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2364

@[reducible] noncomputable def ec60404_4710_1_2411 :
    Nat :=
  Nat.add ec60404_4710_1_1712 ec60404_4710_1_1239

@[reducible] noncomputable def ec60404_4710_1_2412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2360

@[reducible] noncomputable def ec60404_4710_1_2413 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1393

@[reducible] noncomputable def ec60404_4710_1_2414 :
    Nat :=
  Nat.add ec60404_4710_1_1455 ec60404_4710_1_1497

@[reducible] noncomputable def ec60404_4710_1_2415 :
    Nat :=
  Nat.add ec60404_4710_1_1044 ec60404_4710_1_1902

@[reducible] noncomputable def ec60404_4710_1_2416 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1085

@[reducible] noncomputable def ec60404_4710_1_2417 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2406

@[reducible] noncomputable def ec60404_4710_1_2418 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2370

@[reducible] noncomputable def ec60404_4710_1_2420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2410

@[reducible] noncomputable def ec60404_4710_1_2421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2405

@[reducible] noncomputable def ec60404_4710_1_2422 :
    Nat :=
  Nat.add ec60404_4710_1_1328 ec60404_4710_1_1655

@[reducible] noncomputable def ec60404_4710_1_2423 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_477 (ec60404_4710_1_2262 D R)

@[reducible] noncomputable def ec60404_4710_1_2425 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1434

@[reducible] noncomputable def ec60404_4710_1_2426 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1396

@[reducible] noncomputable def ec60404_4710_1_2428 :
    Nat :=
  Nat.add ec60404_4710_1_1724 ec60404_4710_1_1271

@[reducible] noncomputable def ec60404_4710_1_2429 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1422

@[reducible] noncomputable def ec60404_4710_1_2430 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1396

@[reducible] noncomputable def ec60404_4710_1_2432 :
    Nat :=
  Nat.add ec60404_4710_1_1264 ec60404_4710_1_1728

@[reducible] noncomputable def ec60404_4710_1_2435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2391

@[reducible] noncomputable def ec60404_4710_1_2436 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1315

@[reducible] noncomputable def ec60404_4710_1_2437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2393

@[reducible] noncomputable def ec60404_4710_1_2438 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2408

@[reducible] noncomputable def ec60404_4710_1_2439 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1125

@[reducible] noncomputable def ec60404_4710_1_2440 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1153

@[reducible] noncomputable def ec60404_4710_1_2441 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1125

@[reducible] noncomputable def ec60404_4710_1_2442 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1310

@[reducible] noncomputable def ec60404_4710_1_2443 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1434

@[reducible] noncomputable def ec60404_4710_1_2444 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1310

@[reducible] noncomputable def ec60404_4710_1_2445 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1463

@[reducible] noncomputable def ec60404_4710_1_2446 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1315

@[reducible] noncomputable def ec60404_4710_1_2447 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1463

@[reducible] noncomputable def ec60404_4710_1_2449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2412

@[reducible] noncomputable def ec60404_4710_1_2450 :
    Nat :=
  Nat.add ec60404_4710_1_1518 ec60404_4710_1_1458

@[reducible] noncomputable def ec60404_4710_1_2451 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1153

@[reducible] noncomputable def ec60404_4710_1_2452 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_477 (ec60404_4710_1_2261 D R)

@[reducible] noncomputable def ec60404_4710_1_2453 :
    Nat :=
  Nat.add ec60404_4710_1_1331 ec60404_4710_1_1674

@[reducible] noncomputable def ec60404_4710_1_2454 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1422

@[reducible] noncomputable def ec60404_4710_1_2455 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2404

@[reducible] noncomputable def ec60404_4710_1_2457 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2416

@[reducible] noncomputable def ec60404_4710_1_2459 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2414

@[reducible] noncomputable def ec60404_4710_1_2460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1074)) ec60404_4710_1_2396

@[reducible] noncomputable def ec60404_4710_1_2461 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2421

@[reducible] noncomputable def ec60404_4710_1_2464 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_2403

@[reducible] noncomputable def ec60404_4710_1_2468 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2421

@[reducible] noncomputable def ec60404_4710_1_2469 :
    Nat :=
  ec60404_4710_1_1552 ec60404_4710_1_1474

@[reducible] noncomputable def ec60404_4710_1_2470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2420

@[reducible] noncomputable def ec60404_4710_1_2472 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1196

@[reducible] noncomputable def ec60404_4710_1_2473 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1397

@[reducible] noncomputable def ec60404_4710_1_2474 :
    Nat :=
  Nat.add ec60404_4710_1_1526 ec60404_4710_1_1490

@[reducible] noncomputable def ec60404_4710_1_2475 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1180

@[reducible] noncomputable def ec60404_4710_1_2476 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2439

@[reducible] noncomputable def ec60404_4710_1_2477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2437

@[reducible] noncomputable def ec60404_4710_1_2478 :
    Nat :=
  ec60404_4710_1_1547 ec60404_4710_1_1474

@[reducible] noncomputable def ec60404_4710_1_2479 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2436

@[reducible] noncomputable def ec60404_4710_1_2481 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2430

@[reducible] noncomputable def ec60404_4710_1_2482 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1397

@[reducible] noncomputable def ec60404_4710_1_2483 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1180

@[reducible] noncomputable def ec60404_4710_1_2485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2435

@[reducible] noncomputable def ec60404_4710_1_2486 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1196

@[reducible] noncomputable def ec60404_4710_1_2487 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2442

@[reducible] noncomputable def ec60404_4710_1_2488 :
    Nat :=
  ec60404_4710_1_2461 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2489 :
    Nat :=
  ec60404_4710_1_1560 ec60404_4710_1_1498

@[reducible] noncomputable def ec60404_4710_1_2490 :
    Nat :=
  Nat.add ec60404_4710_1_1293 ec60404_4710_1_1765

@[reducible] noncomputable def ec60404_4710_1_2491 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2454

@[reducible] noncomputable def ec60404_4710_1_2492 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1437

@[reducible] noncomputable def ec60404_4710_1_2493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_4710_1_447 ec60404_4710_1_2307

@[reducible] noncomputable def ec60404_4710_1_2494 :
    Nat :=
  Nat.add ec60404_4710_1_1314 ec60404_4710_1_1705

@[reducible] noncomputable def ec60404_4710_1_2495 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1400

@[reducible] noncomputable def ec60404_4710_1_2496 :
    Nat :=
  ec60404_4710_1_2468 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2497 :
    Nat :=
  ec60404_4710_1_1558 ec60404_4710_1_1498

@[reducible] noncomputable def ec60404_4710_1_2498 :
    Nat :=
  ec60404_4710_1_1559 ec60404_4710_1_1483

@[reducible] noncomputable def ec60404_4710_1_2499 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2447

@[reducible] noncomputable def ec60404_4710_1_2500 :
    Nat :=
  Nat.add ec60404_4710_1_1562 ec60404_4710_1_1438

@[reducible] noncomputable def ec60404_4710_1_2502 :
    Nat :=
  ec60404_4710_1_1556 ec60404_4710_1_1483

@[reducible] noncomputable def ec60404_4710_1_2503 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1437

@[reducible] noncomputable def ec60404_4710_1_2504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2449

@[reducible] noncomputable def ec60404_4710_1_2505 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1400

@[reducible] noncomputable def ec60404_4710_1_2507 :
    Nat :=
  Nat.add ec60404_4710_1_1285 ec60404_4710_1_1791

@[reducible] noncomputable def ec60404_4710_1_2509 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2497

@[reducible] noncomputable def ec60404_4710_1_2510 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1234

@[reducible] noncomputable def ec60404_4710_1_2511 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1231

@[reducible] noncomputable def ec60404_4710_1_2512 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2488

@[reducible] noncomputable def ec60404_4710_1_2513 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_2488

@[reducible] noncomputable def ec60404_4710_1_2514 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1461

@[reducible] noncomputable def ec60404_4710_1_2515 :
    Nat :=
  Nat.add ec60404_4710_1_1568 ec60404_4710_1_1471

@[reducible] noncomputable def ec60404_4710_1_2516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2477

@[reducible] noncomputable def ec60404_4710_1_2517 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1440

@[reducible] noncomputable def ec60404_4710_1_2518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2470

@[reducible] noncomputable def ec60404_4710_1_2519 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1234

@[reducible] noncomputable def ec60404_4710_1_2520 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2488

@[reducible] noncomputable def ec60404_4710_1_2521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2485

@[reducible] noncomputable def ec60404_4710_1_2522 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1231

@[reducible] noncomputable def ec60404_4710_1_2523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2504

@[reducible] noncomputable def ec60404_4710_1_2524 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1493

@[reducible] noncomputable def ec60404_4710_1_2525 :
    Nat :=
  Nat.add ec60404_4710_1_1671 ec60404_4710_1_1418

@[reducible] noncomputable def ec60404_4710_1_2526 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1440

@[reducible] noncomputable def ec60404_4710_1_2527 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_87

@[reducible] noncomputable def ec60404_4710_1_2528 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1493

@[reducible] noncomputable def ec60404_4710_1_2529 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_87

@[reducible] noncomputable def ec60404_4710_1_2530 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1461

@[reducible] noncomputable def ec60404_4710_1_2531 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_2496

@[reducible] noncomputable def ec60404_4710_1_2532 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2486

@[reducible] noncomputable def ec60404_4710_1_2533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1572863)) ec60404_4710_1_2474

@[reducible] noncomputable def ec60404_4710_1_2534 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_2494

@[reducible] noncomputable def ec60404_4710_1_2535 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2529

@[reducible] noncomputable def ec60404_4710_1_2536 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516

@[reducible] noncomputable def ec60404_4710_1_2537 :
    Nat :=
  Nat.add ec60404_4710_1_1336 ec60404_4710_1_1790

@[reducible] noncomputable def ec60404_4710_1_2539 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359)) ec60404_4710_1_2490

@[reducible] noncomputable def ec60404_4710_1_2540 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2500

@[reducible] noncomputable def ec60404_4710_1_2541 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516

@[reducible] noncomputable def ec60404_4710_1_2542 :
    Nat :=
  ec60404_4710_1_2541 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2543 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2522

@[reducible] noncomputable def ec60404_4710_1_2544 :
    Nat :=
  Nat.add ec60404_4710_1_1511 ec60404_4710_1_1605

@[reducible] noncomputable def ec60404_4710_1_2545 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1174 R (ec60404_4710_1_2009 D R)

@[reducible] noncomputable def ec60404_4710_1_2546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2518

@[reducible] noncomputable def ec60404_4710_1_2547 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1294

@[reducible] noncomputable def ec60404_4710_1_2548 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2517

@[reducible] noncomputable def ec60404_4710_1_2549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2521

@[reducible] noncomputable def ec60404_4710_1_2550 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_515 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1700 D R)

@[reducible] noncomputable def ec60404_4710_1_2551 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2527

@[reducible] noncomputable def ec60404_4710_1_2552 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2530

@[reducible] noncomputable def ec60404_4710_1_2553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2523

@[reducible] noncomputable def ec60404_4710_1_2554 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1291

@[reducible] noncomputable def ec60404_4710_1_2555 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1294

@[reducible] noncomputable def ec60404_4710_1_2556 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1494

@[reducible] noncomputable def ec60404_4710_1_2557 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_195

@[reducible] noncomputable def ec60404_4710_1_2558 :
    Nat :=
  ec60404_4710_1_1610 ec60404_4710_1_1542

@[reducible] noncomputable def ec60404_4710_1_2559 :
    Nat :=
  ec60404_4710_1_1609 ec60404_4710_1_1542

@[reducible] noncomputable def ec60404_4710_1_2560 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1504

@[reducible] noncomputable def ec60404_4710_1_2561 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_195

@[reducible] noncomputable def ec60404_4710_1_2562 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1504

@[reducible] noncomputable def ec60404_4710_1_2563 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1494

@[reducible] noncomputable def ec60404_4710_1_2564 :
    Nat :=
  ec60404_4710_1_2536 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2565 :
    Nat :=
  Nat.add ec60404_4710_1_1570 ec60404_4710_1_1532

@[reducible] noncomputable def ec60404_4710_1_2566 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1291

@[reducible] noncomputable def ec60404_4710_1_2567 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2566

@[reducible] noncomputable def ec60404_4710_1_2568 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_2515

@[reducible] noncomputable def ec60404_4710_1_2569 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 642785025675057651347942686146019755579134455712437925798215679)) ec60404_4710_1_2512

@[reducible] noncomputable def ec60404_4710_1_2570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2549

@[reducible] noncomputable def ec60404_4710_1_2571 :
    Nat :=
  Nat.add ec60404_4710_1_1539 ec60404_4710_1_1647

@[reducible] noncomputable def ec60404_4710_1_2572 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_331

@[reducible] noncomputable def ec60404_4710_1_2573 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2561

@[reducible] noncomputable def ec60404_4710_1_2574 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_2542

@[reducible] noncomputable def ec60404_4710_1_2575 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_331

@[reducible] noncomputable def ec60404_4710_1_2576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2546

@[reducible] noncomputable def ec60404_4710_1_2577 :
    Nat :=
  ec60404_4710_1_1681 ec60404_4710_1_1529

@[reducible] noncomputable def ec60404_4710_1_2578 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1332

@[reducible] noncomputable def ec60404_4710_1_2579 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2556

@[reducible] noncomputable def ec60404_4710_1_2580 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1335

@[reducible] noncomputable def ec60404_4710_1_2581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2553

@[reducible] noncomputable def ec60404_4710_1_2582 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_2564

@[reducible] noncomputable def ec60404_4710_1_2583 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1332

@[reducible] noncomputable def ec60404_4710_1_2584 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2564

@[reducible] noncomputable def ec60404_4710_1_2585 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1543

@[reducible] noncomputable def ec60404_4710_1_2586 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2562

@[reducible] noncomputable def ec60404_4710_1_2587 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1335

@[reducible] noncomputable def ec60404_4710_1_2588 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1529

@[reducible] noncomputable def ec60404_4710_1_2589 :
    Nat :=
  Nat.add ec60404_4710_1_2064 ec60404_4710_1_1157

@[reducible] noncomputable def ec60404_4710_1_2590 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2564

@[reducible] noncomputable def ec60404_4710_1_2591 :
    Nat :=
  Nat.add ec60404_4710_1_1644 ec60404_4710_1_1519

@[reducible] noncomputable def ec60404_4710_1_2592 :
    Nat :=
  Nat.add ec60404_4710_1_1779 ec60404_4710_1_1425

@[reducible] noncomputable def ec60404_4710_1_2593 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_8

@[reducible] noncomputable def ec60404_4710_1_2594 :
    Nat :=
  Nat.add ec60404_4710_1_1657 ec60404_4710_1_1521

@[reducible] noncomputable def ec60404_4710_1_2595 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_8

@[reducible] noncomputable def ec60404_4710_1_2596 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7036874424319999)) ec60404_4710_1_2551

@[reducible] noncomputable def ec60404_4710_1_2597 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_2565

@[reducible] noncomputable def ec60404_4710_1_2598 :
    Nat :=
  ec60404_4710_1_1685 ec60404_4710_1_1575

@[reducible] noncomputable def ec60404_4710_1_2599 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1385

@[reducible] noncomputable def ec60404_4710_1_2600 :
    Nat :=
  ec60404_4710_1_1683 ec60404_4710_1_1575

@[reducible] noncomputable def ec60404_4710_1_2601 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_151

@[reducible] noncomputable def ec60404_4710_1_2602 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1401

@[reducible] noncomputable def ec60404_4710_1_2603 :
    Nat :=
  Nat.add ec60404_4710_1_1564 ec60404_4710_1_1665

@[reducible] noncomputable def ec60404_4710_1_2604 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2595

@[reducible] noncomputable def ec60404_4710_1_2605 :
    Nat :=
  Nat.add ec60404_4710_1_1834 ec60404_4710_1_1425

@[reducible] noncomputable def ec60404_4710_1_2606 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_151

@[reducible] noncomputable def ec60404_4710_1_2607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2581

@[reducible] noncomputable def ec60404_4710_1_2608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2576

@[reducible] noncomputable def ec60404_4710_1_2609 :
    Nat :=
  Nat.add ec60404_4710_1_1652 ec60404_4710_1_1567

@[reducible] noncomputable def ec60404_4710_1_2610 :
    Nat :=
  ec60404_4710_1_1684 ec60404_4710_1_1572

@[reducible] noncomputable def ec60404_4710_1_2611 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1385

@[reducible] noncomputable def ec60404_4710_1_2612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2570

@[reducible] noncomputable def ec60404_4710_1_2613 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_519

@[reducible] noncomputable def ec60404_4710_1_2614 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1401

@[reducible] noncomputable def ec60404_4710_1_2615 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_519

@[reducible] noncomputable def ec60404_4710_1_2616 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608

@[reducible] noncomputable def ec60404_4710_1_2617 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_2591

@[reducible] noncomputable def ec60404_4710_1_2618 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608

@[reducible] noncomputable def ec60404_4710_1_2619 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 392318259830596896661837771165219240341403059795458395340729)) ec60404_4710_1_2590

@[reducible] noncomputable def ec60404_4710_1_2620 :
    Nat :=
  ec60404_4710_1_69 ec60404_4710_1_2589

@[reducible] noncomputable def ec60404_4710_1_2621 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1439

@[reducible] noncomputable def ec60404_4710_1_2622 :
    Nat :=
  Nat.add ec60404_4710_1_1446 ec60404_4710_1_1865

@[reducible] noncomputable def ec60404_4710_1_2623 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2613

@[reducible] noncomputable def ec60404_4710_1_2624 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_305

@[reducible] noncomputable def ec60404_4710_1_2625 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2615

@[reducible] noncomputable def ec60404_4710_1_2626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2612

@[reducible] noncomputable def ec60404_4710_1_2627 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1456

@[reducible] noncomputable def ec60404_4710_1_2628 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1439

@[reducible] noncomputable def ec60404_4710_1_2629 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_628

@[reducible] noncomputable def ec60404_4710_1_2630 :
    Nat :=
  Nat.add ec60404_4710_1_2071 ec60404_4710_1_1218

@[reducible] noncomputable def ec60404_4710_1_2631 :
    Nat :=
  Nat.add ec60404_4710_1_1869 ec60404_4710_1_1451

@[reducible] noncomputable def ec60404_4710_1_2632 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_628

@[reducible] noncomputable def ec60404_4710_1_2633 :
    Nat :=
  ec60404_4710_1_2618 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2634 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2611

@[reducible] noncomputable def ec60404_4710_1_2635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2607

@[reducible] noncomputable def ec60404_4710_1_2636 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_305

@[reducible] noncomputable def ec60404_4710_1_2638 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1456

@[reducible] noncomputable def ec60404_4710_1_2639 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2606

@[reducible] noncomputable def ec60404_4710_1_2640 :
    Nat :=
  ec60404_4710_1_2616 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2641 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4456447)) ec60404_4710_1_2609

@[reducible] noncomputable def ec60404_4710_1_2642 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635

@[reducible] noncomputable def ec60404_4710_1_2643 :
    Nat :=
  ec60404_4710_1_53 ec60404_4710_1_2604

@[reducible] noncomputable def ec60404_4710_1_2644 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_297) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_297 ec60404_4710_1_1001 (ec60404_4710_1_2100 D R)

@[reducible] noncomputable def ec60404_4710_1_2645 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626

@[reducible] noncomputable def ec60404_4710_1_2646 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_340) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_340 ec60404_4710_1_1001 (ec60404_4710_1_2102 D R)

@[reducible] noncomputable def ec60404_4710_1_2647 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626

@[reducible] noncomputable def ec60404_4710_1_2648 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635

@[reducible] noncomputable def ec60404_4710_1_2649 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_327) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_327 ec60404_4710_1_1001 (ec60404_4710_1_2098 D R)

@[reducible] noncomputable def ec60404_4710_1_2650 :
    Nat :=
  ec60404_4710_1_1739 ec60404_4710_1_1625

@[reducible] noncomputable def ec60404_4710_1_2651 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1506

@[reducible] noncomputable def ec60404_4710_1_2652 :
    Nat :=
  ec60404_4710_1_2645 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2653 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1469

@[reducible] noncomputable def ec60404_4710_1_2654 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_4

@[reducible] noncomputable def ec60404_4710_1_2655 :
    Nat :=
  ec60404_4710_1_2642 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2656 :
    Nat :=
  ec60404_4710_1_2648 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2657 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_728

@[reducible] noncomputable def ec60404_4710_1_2658 :
    Nat :=
  Nat.add ec60404_4710_1_1708 ec60404_4710_1_1655

@[reducible] noncomputable def ec60404_4710_1_2659 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_4

@[reducible] noncomputable def ec60404_4710_1_2660 :
    Nat :=
  Nat.add ec60404_4710_1_1722 ec60404_4710_1_1642

@[reducible] noncomputable def ec60404_4710_1_2661 :
    Nat :=
  Nat.add ec60404_4710_1_1824 ec60404_4710_1_1530

@[reducible] noncomputable def ec60404_4710_1_2662 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_728

@[reducible] noncomputable def ec60404_4710_1_2663 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1506

@[reducible] noncomputable def ec60404_4710_1_2664 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_442

@[reducible] noncomputable def ec60404_4710_1_2665 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1469

@[reducible] noncomputable def ec60404_4710_1_2667 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_442

@[reducible] noncomputable def ec60404_4710_1_2668 :
    Nat :=
  Nat.add ec60404_4710_1_2051 ec60404_4710_1_1344

@[reducible] noncomputable def ec60404_4710_1_2669 :
    Nat :=
  Nat.add ec60404_4710_1_1893 ec60404_4710_1_1499

@[reducible] noncomputable def ec60404_4710_1_2670 :
    Nat :=
  ec60404_4710_1_2647 (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_2671 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 967140655691703339764940799)) ec60404_4710_1_2622

@[reducible] noncomputable def ec60404_4710_1_2672 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2667

@[reducible] noncomputable def ec60404_4710_1_2673 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_149

@[reducible] noncomputable def ec60404_4710_1_2674 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_37

@[reducible] noncomputable def ec60404_4710_1_2675 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2659

@[reducible] noncomputable def ec60404_4710_1_2676 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1540

@[reducible] noncomputable def ec60404_4710_1_2677 :
    Nat :=
  Nat.add ec60404_4710_1_1764 ec60404_4710_1_1637

@[reducible] noncomputable def ec60404_4710_1_2678 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_2659

@[reducible] noncomputable def ec60404_4710_1_2679 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_50

@[reducible] noncomputable def ec60404_4710_1_2680 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_2654

@[reducible] noncomputable def ec60404_4710_1_2681 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_2667

@[reducible] noncomputable def ec60404_4710_1_2682 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_4710_1_2667

@[reducible] noncomputable def ec60404_4710_1_2683 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1515

@[reducible] noncomputable def ec60404_4710_1_2684 :
    Nat :=
  Nat.add ec60404_4710_1_1958 ec60404_4710_1_1425

@[reducible] noncomputable def ec60404_4710_1_2685 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_568

@[reducible] noncomputable def ec60404_4710_1_2686 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_149

@[reducible] noncomputable def ec60404_4710_1_2687 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_821

@[reducible] noncomputable def ec60404_4710_1_2688 :
    Nat :=
  Nat.add ec60404_4710_1_1768 ec60404_4710_1_1634

@[reducible] noncomputable def ec60404_4710_1_2689 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_50

@[reducible] noncomputable def ec60404_4710_1_2690 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2656

@[reducible] noncomputable def ec60404_4710_1_2691 :
    Nat :=
  Nat.add ec60404_4710_1_2160 ec60404_4710_1_1240

@[reducible] noncomputable def ec60404_4710_1_2692 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_2656

@[reducible] noncomputable def ec60404_4710_1_2693 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2659

@[reducible] noncomputable def ec60404_4710_1_2694 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1515

@[reducible] noncomputable def ec60404_4710_1_2695 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_568

@[reducible] noncomputable def ec60404_4710_1_2696 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_821

@[reducible] noncomputable def ec60404_4710_1_2697 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1540

@[reducible] noncomputable def ec60404_4710_1_2698 :
    Nat :=
  Nat.add ec60404_4710_1_1787 ec60404_4710_1_1641

@[reducible] noncomputable def ec60404_4710_1_2699 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_2655

@[reducible] noncomputable def ec60404_4710_1_2700 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2656

@[reducible] noncomputable def ec60404_4710_1_2701 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2664

@[reducible] noncomputable def ec60404_4710_1_2702 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_37

@[reducible] noncomputable def ec60404_4710_1_2706 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_636 (ec60404_4710_1_2550 D R)

@[reducible] noncomputable def ec60404_4710_1_2707 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_2669

@[reducible] noncomputable def ec60404_4710_1_2712 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_636 (ec60404_4710_1_2545 D R)

@[reducible] noncomputable def ec60404_4710_1_2713 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163842)) ec60404_4710_1_2660

@[reducible] noncomputable def ec60404_4710_1_2714 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2673

@[reducible] noncomputable def ec60404_4710_1_2716 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2674

@[reducible] noncomputable def ec60404_4710_1_2718 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_771

@[reducible] noncomputable def ec60404_4710_1_2719 :
    Nat :=
  Nat.add ec60404_4710_1_2052 ec60404_4710_1_1425

@[reducible] noncomputable def ec60404_4710_1_2721 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_181

@[reducible] noncomputable def ec60404_4710_1_2722 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_213

@[reducible] noncomputable def ec60404_4710_1_2724 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1573

@[reducible] noncomputable def ec60404_4710_1_2725 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2674

@[reducible] noncomputable def ec60404_4710_1_2727 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_213

@[reducible] noncomputable def ec60404_4710_1_2728 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_886

@[reducible] noncomputable def ec60404_4710_1_2729 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1584

@[reducible] noncomputable def ec60404_4710_1_2730 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_181

@[reducible] noncomputable def ec60404_4710_1_2732 :
    Nat :=
  Nat.add ec60404_4710_1_1193 ec60404_4710_1_2260

@[reducible] noncomputable def ec60404_4710_1_2733 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_771

@[reducible] noncomputable def ec60404_4710_1_2734 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_297

@[reducible] noncomputable def ec60404_4710_1_2736 :
    Nat :=
  Nat.add ec60404_4710_1_1990 ec60404_4710_1_1468

@[reducible] noncomputable def ec60404_4710_1_2738 :
    Nat :=
  Nat.add ec60404_4710_1_1414 ec60404_4710_1_2026

@[reducible] noncomputable def ec60404_4710_1_2740 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_886

@[reducible] noncomputable def ec60404_4710_1_2741 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_297

@[reducible] noncomputable def ec60404_4710_1_2742 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1573

@[reducible] noncomputable def ec60404_4710_1_2743 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_4710_1_2674

@[reducible] noncomputable def ec60404_4710_1_2744 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1584

@[reducible] noncomputable def ec60404_4710_1_2745 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_2702

@[reducible] noncomputable def ec60404_4710_1_2746 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2679

@[reducible] noncomputable def ec60404_4710_1_2747 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2686

@[reducible] noncomputable def ec60404_4710_1_2748 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741823)) ec60404_4710_1_2688

@[reducible] noncomputable def ec60404_4710_1_2749 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec60404_4710_1_2698

@[reducible] noncomputable def ec60404_4710_1_2750 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_2691

@[reducible] noncomputable def ec60404_4710_1_2751 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21502137151270736032012330654810629958500116009720482984450690517565039)) ec60404_4710_1_2690

@[reducible] noncomputable def ec60404_4710_1_2752 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 143338873547901932453528816086758298975755070060904237907317882879)) ec60404_4710_1_2675

@[reducible] noncomputable def ec60404_4710_1_2753 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2730

@[reducible] noncomputable def ec60404_4710_1_2754 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1658

@[reducible] noncomputable def ec60404_4710_1_2755 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1626

@[reducible] noncomputable def ec60404_4710_1_2756 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2741

@[reducible] noncomputable def ec60404_4710_1_2757 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_327

@[reducible] noncomputable def ec60404_4710_1_2758 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_956

@[reducible] noncomputable def ec60404_4710_1_2759 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_956

@[reducible] noncomputable def ec60404_4710_1_2760 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_828

@[reducible] noncomputable def ec60404_4710_1_2761 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2734

@[reducible] noncomputable def ec60404_4710_1_2762 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_327

@[reducible] noncomputable def ec60404_4710_1_2763 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_488

@[reducible] noncomputable def ec60404_4710_1_2764 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2722

@[reducible] noncomputable def ec60404_4710_1_2765 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1658

@[reducible] noncomputable def ec60404_4710_1_2766 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1626

@[reducible] noncomputable def ec60404_4710_1_2767 :
    Nat :=
  Nat.add ec60404_4710_1_1323 ec60404_4710_1_2150

@[reducible] noncomputable def ec60404_4710_1_2768 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2721

@[reducible] noncomputable def ec60404_4710_1_2769 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_828

@[reducible] noncomputable def ec60404_4710_1_2770 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2741

@[reducible] noncomputable def ec60404_4710_1_2771 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_488

@[reducible] noncomputable def ec60404_4710_1_2772 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2729

@[reducible] noncomputable def ec60404_4710_1_2773 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_290

@[reducible] noncomputable def ec60404_4710_1_2774 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_290

@[reducible] noncomputable def ec60404_4710_1_2775 :
    Nat :=
  Nat.add ec60404_4710_1_1502 ec60404_4710_1_2028

@[reducible] noncomputable def ec60404_4710_1_2776 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2727

@[reducible] noncomputable def ec60404_4710_1_2777 :
    Nat :=
  ec60404_4710_1_31 ec60404_4710_1_2747

@[reducible] noncomputable def ec60404_4710_1_2778 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 143338873547901932453528816086758298975755070060904237907354583039)) ec60404_4710_1_2725

@[reducible] noncomputable def ec60404_4710_1_2779 :
    Nat :=
  ec60404_4710_1_67 ec60404_4710_1_2746

@[reducible] noncomputable def ec60404_4710_1_2780 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_2732

@[reducible] noncomputable def ec60404_4710_1_2781 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_2738

@[reducible] noncomputable def ec60404_4710_1_2782 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1693

@[reducible] noncomputable def ec60404_4710_1_2783 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1693

@[reducible] noncomputable def ec60404_4710_1_2784 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1727

@[reducible] noncomputable def ec60404_4710_1_2785 :
    Nat :=
  Nat.add ec60404_4710_1_1820 ec60404_4710_1_1776

@[reducible] noncomputable def ec60404_4710_1_2786 :
    Nat :=
  Nat.add ec60404_4710_1_1813 ec60404_4710_1_1766

@[reducible] noncomputable def ec60404_4710_1_2787 :
    Nat :=
  Nat.add ec60404_4710_1_1862 ec60404_4710_1_1706

@[reducible] noncomputable def ec60404_4710_1_2788 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_913

@[reducible] noncomputable def ec60404_4710_1_2789 :
    Nat :=
  Nat.add ec60404_4710_1_1956 ec60404_4710_1_1576

@[reducible] noncomputable def ec60404_4710_1_2790 :
    Nat :=
  Nat.add ec60404_4710_1_938 ec60404_4710_1_2507

@[reducible] noncomputable def ec60404_4710_1_2791 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2757

@[reducible] noncomputable def ec60404_4710_1_2792 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_684

@[reducible] noncomputable def ec60404_4710_1_2793 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_448

@[reducible] noncomputable def ec60404_4710_1_2794 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1009

@[reducible] noncomputable def ec60404_4710_1_2795 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1727

@[reducible] noncomputable def ec60404_4710_1_2796 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_913

@[reducible] noncomputable def ec60404_4710_1_2797 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_4710_1_2762

@[reducible] noncomputable def ec60404_4710_1_2798 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_4710_1_2774

@[reducible] noncomputable def ec60404_4710_1_2799 :
    Nat :=
  Nat.add ec60404_4710_1_1922 ec60404_4710_1_1650

@[reducible] noncomputable def ec60404_4710_1_2800 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_684

@[reducible] noncomputable def ec60404_4710_1_2801 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1009

@[reducible] noncomputable def ec60404_4710_1_2802 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_4710_1_2762

@[reducible] noncomputable def ec60404_4710_1_2803 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_499

@[reducible] noncomputable def ec60404_4710_1_2804 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_499

@[reducible] noncomputable def ec60404_4710_1_2805 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_448

@[reducible] noncomputable def ec60404_4710_1_2806 :
    Nat :=
  Nat.add ec60404_4710_1_1802 ec60404_4710_1_1750

@[reducible] noncomputable def ec60404_4710_1_2807 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2758

@[reducible] noncomputable def ec60404_4710_1_2808 :
    Nat :=
  ec60404_4710_1_31 ec60404_4710_1_2768

@[reducible] noncomputable def ec60404_4710_1_2809 :
    Nat :=
  ec60404_4710_1_114 ec60404_4710_1_2775

@[reducible] noncomputable def ec60404_4710_1_2810 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1060

@[reducible] noncomputable def ec60404_4710_1_2811 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_666

@[reducible] noncomputable def ec60404_4710_1_2812 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_966

@[reducible] noncomputable def ec60404_4710_1_2813 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1773

@[reducible] noncomputable def ec60404_4710_1_2814 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1747

@[reducible] noncomputable def ec60404_4710_1_2815 :
    Nat :=
  Nat.add ec60404_4710_1_1879 ec60404_4710_1_1769

@[reducible] noncomputable def ec60404_4710_1_2816 :
    Nat :=
  Nat.add ec60404_4710_1_2099 ec60404_4710_1_1509

@[reducible] noncomputable def ec60404_4710_1_2817 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1060

@[reducible] noncomputable def ec60404_4710_1_2818 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_729

@[reducible] noncomputable def ec60404_4710_1_2819 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_666

@[reducible] noncomputable def ec60404_4710_1_2820 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_572

@[reducible] noncomputable def ec60404_4710_1_2821 :
    Nat :=
  Nat.add ec60404_4710_1_1596 ec60404_4710_1_2019

@[reducible] noncomputable def ec60404_4710_1_2822 :
    Nat :=
  Nat.add ec60404_4710_1_1525 ec60404_4710_1_2094

@[reducible] noncomputable def ec60404_4710_1_2823 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_729

@[reducible] noncomputable def ec60404_4710_1_2824 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_572

@[reducible] noncomputable def ec60404_4710_1_2825 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_966

@[reducible] noncomputable def ec60404_4710_1_2826 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1747

@[reducible] noncomputable def ec60404_4710_1_2827 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1773

@[reducible] noncomputable def ec60404_4710_1_2828 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2883583)) ec60404_4710_1_2786

@[reducible] noncomputable def ec60404_4710_1_2829 :
    Nat :=
  Nat.add ec60404_4710_1_1349 ec60404_4710_1_2228

@[reducible] noncomputable def ec60404_4710_1_2830 :
    Nat :=
  ec60404_4710_1_105 ec60404_4710_1_2806

@[reducible] noncomputable def ec60404_4710_1_2831 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_775

@[reducible] noncomputable def ec60404_4710_1_2832 :
    Nat :=
  Nat.add ec60404_4710_1_993 ec60404_4710_1_2537

@[reducible] noncomputable def ec60404_4710_1_2833 :
    Nat :=
  ec60404_4710_1_1908 ec60404_4710_1_1795

@[reducible] noncomputable def ec60404_4710_1_2834 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1030

@[reducible] noncomputable def ec60404_4710_1_2835 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_716

@[reducible] noncomputable def ec60404_4710_1_2836 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_716

@[reducible] noncomputable def ec60404_4710_1_2837 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2812

@[reducible] noncomputable def ec60404_4710_1_2838 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1112

@[reducible] noncomputable def ec60404_4710_1_2839 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1112

@[reducible] noncomputable def ec60404_4710_1_2840 :
    Nat :=
  Nat.add ec60404_4710_1_1942 ec60404_4710_1_1742

@[reducible] noncomputable def ec60404_4710_1_2841 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_822

@[reducible] noncomputable def ec60404_4710_1_2842 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_822

@[reducible] noncomputable def ec60404_4710_1_2843 :
    Nat :=
  Nat.add ec60404_4710_1_1964 ec60404_4710_1_1707

@[reducible] noncomputable def ec60404_4710_1_2844 :
    Nat :=
  Nat.add ec60404_4710_1_1164 ec60404_4710_1_2383

@[reducible] noncomputable def ec60404_4710_1_2845 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_775

@[reducible] noncomputable def ec60404_4710_1_2846 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1030

@[reducible] noncomputable def ec60404_4710_1_2847 :
    Nat :=
  ec60404_4710_1_1901 ec60404_4710_1_1793

@[reducible] noncomputable def ec60404_4710_1_2848 :
    Nat :=
  ec60404_4710_1_1909 ec60404_4710_1_1795

@[reducible] noncomputable def ec60404_4710_1_2849 :
    Nat :=
  ec60404_4710_1_1905 ec60404_4710_1_1793

@[reducible] noncomputable def ec60404_4710_1_2850 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_4710_1_2817

@[reducible] noncomputable def ec60404_4710_1_2851 :
    Nat :=
  ec60404_4710_1_42 ec60404_4710_1_2815

@[reducible] noncomputable def ec60404_4710_1_2852 :
    Nat :=
  ec60404_4710_1_114 ec60404_4710_1_2821

@[reducible] noncomputable def ec60404_4710_1_2853 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_2822

@[reducible] noncomputable def ec60404_4710_1_2854 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1089

@[reducible] noncomputable def ec60404_4710_1_2855 :
    Nat :=
  Nat.add ec60404_4710_1_1662 ec60404_4710_1_2067

@[reducible] noncomputable def ec60404_4710_1_2856 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_837

@[reducible] noncomputable def ec60404_4710_1_2857 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2847

@[reducible] noncomputable def ec60404_4710_1_2858 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1089

@[reducible] noncomputable def ec60404_4710_1_2859 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1162

@[reducible] noncomputable def ec60404_4710_1_2860 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_2839

@[reducible] noncomputable def ec60404_4710_1_2861 :
    Nat :=
  Nat.add ec60404_4710_1_1948 ec60404_4710_1_1808

@[reducible] noncomputable def ec60404_4710_1_2862 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_837

@[reducible] noncomputable def ec60404_4710_1_2863 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_4710_1_2834

@[reducible] noncomputable def ec60404_4710_1_2864 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_488) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_488 ec60404_4710_1_130 (ec60404_4710_1_2644 D R)

@[reducible] noncomputable def ec60404_4710_1_2865 :
    Nat :=
  Nat.add ec60404_4710_1_2088 ec60404_4710_1_1625

@[reducible] noncomputable def ec60404_4710_1_2866 :
    Nat :=
  Nat.add ec60404_4710_1_2205 ec60404_4710_1_1491

@[reducible] noncomputable def ec60404_4710_1_2867 :
    Nat :=
  Nat.add ec60404_4710_1_2005 ec60404_4710_1_1751

@[reducible] noncomputable def ec60404_4710_1_2868 :
    Nat :=
  Nat.add ec60404_4710_1_2049 ec60404_4710_1_1696

@[reducible] noncomputable def ec60404_4710_1_2869 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1162

@[reducible] noncomputable def ec60404_4710_1_2870 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_448) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_448 ec60404_4710_1_130 (ec60404_4710_1_2649 D R)

@[reducible] noncomputable def ec60404_4710_1_2871 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_925

@[reducible] noncomputable def ec60404_4710_1_2872 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_825

@[reducible] noncomputable def ec60404_4710_1_2873 :
    Nat :=
  Nat.add ec60404_4710_1_1796 ec60404_4710_1_1921

@[reducible] noncomputable def ec60404_4710_1_2874 :
    Nat :=
  Nat.add ec60404_4710_1_2081 ec60404_4710_1_1650

@[reducible] noncomputable def ec60404_4710_1_2875 :
    Nat :=
  Nat.add ec60404_4710_1_1994 ec60404_4710_1_1780

@[reducible] noncomputable def ec60404_4710_1_2876 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2834

@[reducible] noncomputable def ec60404_4710_1_2877 :
    Nat :=
  Nat.add ec60404_4710_1_1710 ec60404_4710_1_2017

@[reducible] noncomputable def ec60404_4710_1_2878 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_825

@[reducible] noncomputable def ec60404_4710_1_2879 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_925

@[reducible] noncomputable def ec60404_4710_1_2880 :
    Nat :=
  Nat.add ec60404_4710_1_1950 ec60404_4710_1_1805

@[reducible] noncomputable def ec60404_4710_1_2881 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276774)) ec60404_4710_1_2850

@[reducible] noncomputable def ec60404_4710_1_2882 :
    Nat :=
  ec60404_4710_1_105 ec60404_4710_1_2840

@[reducible] noncomputable def ec60404_4710_1_2883 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1119

@[reducible] noncomputable def ec60404_4710_1_2884 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_906

@[reducible] noncomputable def ec60404_4710_1_2885 :
    Nat :=
  Nat.add ec60404_4710_1_2132 ec60404_4710_1_1625

@[reducible] noncomputable def ec60404_4710_1_2886 :
    Nat :=
  Nat.add ec60404_4710_1_2057 ec60404_4710_1_1748

@[reducible] noncomputable def ec60404_4710_1_2887 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1232

@[reducible] noncomputable def ec60404_4710_1_2888 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_973

@[reducible] noncomputable def ec60404_4710_1_2889 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_973

@[reducible] noncomputable def ec60404_4710_1_2890 :
    Nat :=
  Nat.add ec60404_4710_1_2106 ec60404_4710_1_1667

@[reducible] noncomputable def ec60404_4710_1_2891 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1232

@[reducible] noncomputable def ec60404_4710_1_2892 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_922

@[reducible] noncomputable def ec60404_4710_1_2893 :
    Nat :=
  Nat.add ec60404_4710_1_1629 ec60404_4710_1_2135

@[reducible] noncomputable def ec60404_4710_1_2894 :
    Nat :=
  Nat.add ec60404_4710_1_2134 ec60404_4710_1_1659

@[reducible] noncomputable def ec60404_4710_1_2895 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_906

@[reducible] noncomputable def ec60404_4710_1_2896 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_922

@[reducible] noncomputable def ec60404_4710_1_2897 :
    Nat :=
  Nat.add ec60404_4710_1_2139 ec60404_4710_1_1650

@[reducible] noncomputable def ec60404_4710_1_2898 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1119

@[reducible] noncomputable def ec60404_4710_1_2899 :
    Nat :=
  Nat.add ec60404_4710_1_2022 ec60404_4710_1_1743

@[reducible] noncomputable def ec60404_4710_1_2900 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2859

@[reducible] noncomputable def ec60404_4710_1_2901 :
    Nat :=
  Nat.add ec60404_4710_1_2208 ec60404_4710_1_1524

@[reducible] noncomputable def ec60404_4710_1_2902 :
    Nat :=
  Nat.add ec60404_4710_1_1566 ec60404_4710_1_2142

@[reducible] noncomputable def ec60404_4710_1_2903 :
    Nat :=
  Nat.add ec60404_4710_1_1933 ec60404_4710_1_1870

@[reducible] noncomputable def ec60404_4710_1_2904 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2858

@[reducible] noncomputable def ec60404_4710_1_2905 :
    Nat :=
  ec60404_4710_1_1 ec60404_4710_1_2873

@[reducible] noncomputable def ec60404_4710_1_2906 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_2868

@[reducible] noncomputable def ec60404_4710_1_2907 :
    Nat :=
  ec60404_4710_1_45 ec60404_4710_1_2877

@[reducible] noncomputable def ec60404_4710_1_2908 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_2855

@[reducible] noncomputable def ec60404_4710_1_2909 :
    Nat :=
  Nat.add ec60404_4710_1_1884 ec60404_4710_1_1979

@[reducible] noncomputable def ec60404_4710_1_2910 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2884

@[reducible] noncomputable def ec60404_4710_1_2911 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1166

@[reducible] noncomputable def ec60404_4710_1_2912 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1284

@[reducible] noncomputable def ec60404_4710_1_2913 :
    Nat :=
  Nat.add ec60404_4710_1_2144 ec60404_4710_1_1670

@[reducible] noncomputable def ec60404_4710_1_2914 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1166

@[reducible] noncomputable def ec60404_4710_1_2916 :
    Nat :=
  Nat.add ec60404_4710_1_1669 ec60404_4710_1_2163

@[reducible] noncomputable def ec60404_4710_1_2917 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_972

@[reducible] noncomputable def ec60404_4710_1_2918 :
    Nat :=
  Nat.add ec60404_4710_1_2083 ec60404_4710_1_1745

@[reducible] noncomputable def ec60404_4710_1_2919 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1027

@[reducible] noncomputable def ec60404_4710_1_2920 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_982

@[reducible] noncomputable def ec60404_4710_1_2921 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1027

@[reducible] noncomputable def ec60404_4710_1_2922 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2887

@[reducible] noncomputable def ec60404_4710_1_2923 :
    Nat :=
  Nat.add ec60404_4710_1_1953 ec60404_4710_1_1938

@[reducible] noncomputable def ec60404_4710_1_2924 :
    Nat :=
  Nat.add ec60404_4710_1_2033 ec60404_4710_1_1821

@[reducible] noncomputable def ec60404_4710_1_2925 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_982

@[reducible] noncomputable def ec60404_4710_1_2926 :
    Nat :=
  Nat.add ec60404_4710_1_1256 ec60404_4710_1_2450

@[reducible] noncomputable def ec60404_4710_1_2927 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1284

@[reducible] noncomputable def ec60404_4710_1_2928 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_972

@[reducible] noncomputable def ec60404_4710_1_2929 :
    Nat :=
  Nat.add ec60404_4710_1_1675 ec60404_4710_1_2157

@[reducible] noncomputable def ec60404_4710_1_2930 :
    Nat :=
  Nat.add ec60404_4710_1_1528 ec60404_4710_1_2244

@[reducible] noncomputable def ec60404_4710_1_2932 :
    Nat :=
  ec60404_4710_1_32 ec60404_4710_1_2903

@[reducible] noncomputable def ec60404_4710_1_2935 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_2902

@[reducible] noncomputable def ec60404_4710_1_2936 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1062

@[reducible] noncomputable def ec60404_4710_1_2937 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1035

@[reducible] noncomputable def ec60404_4710_1_2938 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1062

@[reducible] noncomputable def ec60404_4710_1_2939 :
    Nat :=
  Nat.add ec60404_4710_1_2379 ec60404_4710_1_1423

@[reducible] noncomputable def ec60404_4710_1_2943 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1341

@[reducible] noncomputable def ec60404_4710_1_2944 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1235

@[reducible] noncomputable def ec60404_4710_1_2945 :
    Nat :=
  Nat.add ec60404_4710_1_2197 ec60404_4710_1_1670

@[reducible] noncomputable def ec60404_4710_1_2946 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1341

@[reducible] noncomputable def ec60404_4710_1_2947 :
    Nat :=
  Nat.add ec60404_4710_1_1947 ec60404_4710_1_1990

@[reducible] noncomputable def ec60404_4710_1_2948 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1235

@[reducible] noncomputable def ec60404_4710_1_2949 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1035

@[reducible] noncomputable def ec60404_4710_1_2950 :
    Nat :=
  Nat.add ec60404_4710_1_1952 ec60404_4710_1_1983

@[reducible] noncomputable def ec60404_4710_1_2952 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1023

@[reducible] noncomputable def ec60404_4710_1_2953 :
    Nat :=
  Nat.add ec60404_4710_1_1940 ec60404_4710_1_1956

@[reducible] noncomputable def ec60404_4710_1_2954 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1023

@[reducible] noncomputable def ec60404_4710_1_2956 :
    Nat :=
  Nat.add ec60404_4710_1_2129 ec60404_4710_1_1760

@[reducible] noncomputable def ec60404_4710_1_2957 :
    Nat :=
  Nat.add ec60404_4710_1_1714 ec60404_4710_1_2145

@[reducible] noncomputable def ec60404_4710_1_2959 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_2924

@[reducible] noncomputable def ec60404_4710_1_2960 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2946

@[reducible] noncomputable def ec60404_4710_1_2961 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_2909

@[reducible] noncomputable def ec60404_4710_1_2963 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_2923

@[reducible] noncomputable def ec60404_4710_1_2964 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 531691198313966349161522824112137830399)) ec60404_4710_1_2916

@[reducible] noncomputable def ec60404_4710_1_2965 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16225927682921336339167035208499199)) ec60404_4710_1_2929

@[reducible] noncomputable def ec60404_4710_1_2966 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1361

@[reducible] noncomputable def ec60404_4710_1_2967 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1282

@[reducible] noncomputable def ec60404_4710_1_2968 :
    Nat :=
  Nat.add ec60404_4710_1_1806 ec60404_4710_1_2128

@[reducible] noncomputable def ec60404_4710_1_2969 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2944

@[reducible] noncomputable def ec60404_4710_1_2970 :
    Nat :=
  Nat.add ec60404_4710_1_2164 ec60404_4710_1_1745

@[reducible] noncomputable def ec60404_4710_1_2971 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1361

@[reducible] noncomputable def ec60404_4710_1_2972 :
    Nat :=
  Nat.add ec60404_4710_1_1656 ec60404_4710_1_2248

@[reducible] noncomputable def ec60404_4710_1_2973 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1282

@[reducible] noncomputable def ec60404_4710_1_2974 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1083

@[reducible] noncomputable def ec60404_4710_1_2975 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1048

@[reducible] noncomputable def ec60404_4710_1_2976 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1108

@[reducible] noncomputable def ec60404_4710_1_2977 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1048

@[reducible] noncomputable def ec60404_4710_1_2978 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1083

@[reducible] noncomputable def ec60404_4710_1_2979 :
    Nat :=
  Nat.add ec60404_4710_1_2138 ec60404_4710_1_1830

@[reducible] noncomputable def ec60404_4710_1_2980 :
    Nat :=
  Nat.add ec60404_4710_1_1817 ec60404_4710_1_2136

@[reducible] noncomputable def ec60404_4710_1_2981 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1108

@[reducible] noncomputable def ec60404_4710_1_2982 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2938

@[reducible] noncomputable def ec60404_4710_1_2983 :
    Nat :=
  Nat.add ec60404_4710_1_2112 ec60404_4710_1_1818

@[reducible] noncomputable def ec60404_4710_1_2984 :
    Nat :=
  Nat.add ec60404_4710_1_1757 ec60404_4710_1_2154

@[reducible] noncomputable def ec60404_4710_1_2985 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_2939

@[reducible] noncomputable def ec60404_4710_1_2986 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_193 (ec60404_4710_1_2915 j D R)

@[reducible] noncomputable def ec60404_4710_1_2987 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_2953

@[reducible] noncomputable def ec60404_4710_1_2988 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_2947

@[reducible] noncomputable def ec60404_4710_1_2990 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1178

@[reducible] noncomputable def ec60404_4710_1_2991 :
    Nat :=
  Nat.add ec60404_4710_1_1981 ec60404_4710_1_2017

@[reducible] noncomputable def ec60404_4710_1_2992 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1120

@[reducible] noncomputable def ec60404_4710_1_2993 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1334

@[reducible] noncomputable def ec60404_4710_1_2994 :
    Nat :=
  Nat.add ec60404_4710_1_2034 ec60404_4710_1_2000

@[reducible] noncomputable def ec60404_4710_1_2995 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1178

@[reducible] noncomputable def ec60404_4710_1_2996 :
    Nat :=
  Nat.add ec60404_4710_1_1687 ec60404_4710_1_2236

@[reducible] noncomputable def ec60404_4710_1_2997 :
    Nat :=
  Nat.add ec60404_4710_1_2127 ec60404_4710_1_1894

@[reducible] noncomputable def ec60404_4710_1_2998 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1115

@[reducible] noncomputable def ec60404_4710_1_2999 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1115

@[reducible] noncomputable def ec60404_4710_1_3000 :
    Nat :=
  Nat.add ec60404_4710_1_2304 ec60404_4710_1_1659

@[reducible] noncomputable def ec60404_4710_1_3001 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1120

@[reducible] noncomputable def ec60404_4710_1_3002 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1431

@[reducible] noncomputable def ec60404_4710_1_3003 :
    Nat :=
  Nat.add ec60404_4710_1_2300 ec60404_4710_1_1650

@[reducible] noncomputable def ec60404_4710_1_3004 :
    Nat :=
  Nat.add ec60404_4710_1_2037 ec60404_4710_1_1961

@[reducible] noncomputable def ec60404_4710_1_3005 :
    Nat :=
  Nat.add ec60404_4710_1_2184 ec60404_4710_1_1751

@[reducible] noncomputable def ec60404_4710_1_3006 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1431

@[reducible] noncomputable def ec60404_4710_1_3007 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2967

@[reducible] noncomputable def ec60404_4710_1_3008 :
    Nat :=
  Nat.add ec60404_4710_1_2206 ec60404_4710_1_1771

@[reducible] noncomputable def ec60404_4710_1_3009 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2966

@[reducible] noncomputable def ec60404_4710_1_3010 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_2976

@[reducible] noncomputable def ec60404_4710_1_3011 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_2974

@[reducible] noncomputable def ec60404_4710_1_3012 :
    Nat :=
  Nat.add ec60404_4710_1_1919 ec60404_4710_1_2079

@[reducible] noncomputable def ec60404_4710_1_3013 :
    Nat :=
  Nat.add ec60404_4710_1_1428 ec60404_4710_1_2422

@[reducible] noncomputable def ec60404_4710_1_3014 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1334

@[reducible] noncomputable def ec60404_4710_1_3015 :
    Nat :=
  Nat.add ec60404_4710_1_2272 ec60404_4710_1_1625

@[reducible] noncomputable def ec60404_4710_1_3016 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_2968

@[reducible] noncomputable def ec60404_4710_1_3017 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_2984

@[reducible] noncomputable def ec60404_4710_1_3018 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 483570327845851669882470399)) ec60404_4710_1_2983

@[reducible] noncomputable def ec60404_4710_1_3019 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_2990

@[reducible] noncomputable def ec60404_4710_1_3020 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25961484292674138142667234858762239)) ec60404_4710_1_2972

@[reducible] noncomputable def ec60404_4710_1_3021 :
    Nat :=
  ec60404_4710_1_24 ec60404_4710_1_2980

@[reducible] noncomputable def ec60404_4710_1_3022 :
    Nat :=
  ec60404_4710_1_16 ec60404_4710_1_2979

@[reducible] noncomputable def ec60404_4710_1_3023 :
    Nat :=
  Nat.add ec60404_4710_1_2249 ec60404_4710_1_1751

@[reducible] noncomputable def ec60404_4710_1_3024 :
    Nat :=
  Nat.add ec60404_4710_1_1781 ec60404_4710_1_2249

@[reducible] noncomputable def ec60404_4710_1_3025 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3006

@[reducible] noncomputable def ec60404_4710_1_3026 :
    Nat :=
  Nat.add ec60404_4710_1_2198 ec60404_4710_1_1798

@[reducible] noncomputable def ec60404_4710_1_3027 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_4710_1_2998

@[reducible] noncomputable def ec60404_4710_1_3028 :
    Nat :=
  Nat.add ec60404_4710_1_2103 ec60404_4710_1_1951

@[reducible] noncomputable def ec60404_4710_1_3029 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1481

@[reducible] noncomputable def ec60404_4710_1_3030 :
    Nat :=
  Nat.add ec60404_4710_1_1653 ec60404_4710_1_2317

@[reducible] noncomputable def ec60404_4710_1_3031 :
    Nat :=
  Nat.add ec60404_4710_1_2312 ec60404_4710_1_1625

@[reducible] noncomputable def ec60404_4710_1_3032 :
    Nat :=
  Nat.add ec60404_4710_1_2318 ec60404_4710_1_1650

@[reducible] noncomputable def ec60404_4710_1_3033 :
    Nat :=
  Nat.add ec60404_4710_1_2234 ec60404_4710_1_1745

@[reducible] noncomputable def ec60404_4710_1_3034 :
    Nat :=
  Nat.add ec60404_4710_1_2233 ec60404_4710_1_1771

@[reducible] noncomputable def ec60404_4710_1_3036 :
    Nat :=
  Nat.add ec60404_4710_1_1871 ec60404_4710_1_2141

@[reducible] noncomputable def ec60404_4710_1_3037 :
    Nat :=
  Nat.add ec60404_4710_1_1770 ec60404_4710_1_2234

@[reducible] noncomputable def ec60404_4710_1_3038 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1246

@[reducible] noncomputable def ec60404_4710_1_3039 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1481

@[reducible] noncomputable def ec60404_4710_1_3040 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1167

@[reducible] noncomputable def ec60404_4710_1_3041 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_2995

@[reducible] noncomputable def ec60404_4710_1_3042 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1391

@[reducible] noncomputable def ec60404_4710_1_3043 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_3001

@[reducible] noncomputable def ec60404_4710_1_3044 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1391

@[reducible] noncomputable def ec60404_4710_1_3045 :
    Nat :=
  Nat.add ec60404_4710_1_2031 ec60404_4710_1_2036

@[reducible] noncomputable def ec60404_4710_1_3046 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1246

@[reducible] noncomputable def ec60404_4710_1_3047 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1171

@[reducible] noncomputable def ec60404_4710_1_3048 :
    Nat :=
  Nat.add ec60404_4710_1_1492 ec60404_4710_1_2453

@[reducible] noncomputable def ec60404_4710_1_3049 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1167

@[reducible] noncomputable def ec60404_4710_1_3050 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1171

@[reducible] noncomputable def ec60404_4710_1_3051 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 770981494783)) ec60404_4710_1_3004

@[reducible] noncomputable def ec60404_4710_1_3052 :
    Nat :=
  ec60404_4710_1_27 ec60404_4710_1_2996

@[reducible] noncomputable def ec60404_4710_1_3053 :
    Nat :=
  ec60404_4710_1_1 ec60404_4710_1_3012

@[reducible] noncomputable def ec60404_4710_1_3054 :
    Nat :=
  ec60404_4710_1_45 ec60404_4710_1_2991

@[reducible] noncomputable def ec60404_4710_1_3056 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_3013

@[reducible] noncomputable def ec60404_4710_1_3057 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_3040

@[reducible] noncomputable def ec60404_4710_1_3058 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1236

@[reducible] noncomputable def ec60404_4710_1_3059 :
    Nat :=
  Nat.add ec60404_4710_1_1859 ec60404_4710_1_2201

@[reducible] noncomputable def ec60404_4710_1_3060 :
    Nat :=
  Nat.add ec60404_4710_1_1840 ec60404_4710_1_2247

@[reducible] noncomputable def ec60404_4710_1_3061 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1449

@[reducible] noncomputable def ec60404_4710_1_3062 :
    Nat :=
  Nat.add ec60404_4710_1_1759 ec60404_4710_1_2267

@[reducible] noncomputable def ec60404_4710_1_3063 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1449

@[reducible] noncomputable def ec60404_4710_1_3064 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1211

@[reducible] noncomputable def ec60404_4710_1_3065 :
    Nat :=
  Nat.add ec60404_4710_1_2055 ec60404_4710_1_2072

@[reducible] noncomputable def ec60404_4710_1_3067 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1537

@[reducible] noncomputable def ec60404_4710_1_3068 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1537

@[reducible] noncomputable def ec60404_4710_1_3069 :
    Nat :=
  Nat.add ec60404_4710_1_2109 ec60404_4710_1_1986

@[reducible] noncomputable def ec60404_4710_1_3070 :
    Nat :=
  Nat.add ec60404_4710_1_2121 ec60404_4710_1_1975

@[reducible] noncomputable def ec60404_4710_1_3071 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1211

@[reducible] noncomputable def ec60404_4710_1_3072 :
    Nat :=
  Nat.add ec60404_4710_1_2149 ec60404_4710_1_1930

@[reducible] noncomputable def ec60404_4710_1_3073 :
    Nat :=
  Nat.add ec60404_4710_1_1867 ec60404_4710_1_2186

@[reducible] noncomputable def ec60404_4710_1_3074 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3049

@[reducible] noncomputable def ec60404_4710_1_3075 :
    Nat :=
  Nat.add ec60404_4710_1_2258 ec60404_4710_1_1836

@[reducible] noncomputable def ec60404_4710_1_3076 :
    Nat :=
  Nat.add ec60404_4710_1_2349 ec60404_4710_1_1670

@[reducible] noncomputable def ec60404_4710_1_3077 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3046

@[reducible] noncomputable def ec60404_4710_1_3078 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1236

@[reducible] noncomputable def ec60404_4710_1_3079 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3047

@[reducible] noncomputable def ec60404_4710_1_3080 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1286

@[reducible] noncomputable def ec60404_4710_1_3081 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1286

@[reducible] noncomputable def ec60404_4710_1_3082 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16615349947311448411297588253504307174)) ec60404_4710_1_3037

@[reducible] noncomputable def ec60404_4710_1_3083 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3028

@[reducible] noncomputable def ec60404_4710_1_3084 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 714460047734392281685796294900685209574)) ec60404_4710_1_3024

@[reducible] noncomputable def ec60404_4710_1_3085 :
    Nat :=
  ec60404_4710_1_45 ec60404_4710_1_3036

@[reducible] noncomputable def ec60404_4710_1_3086 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_3048

@[reducible] noncomputable def ec60404_4710_1_3087 :
    Nat :=
  Nat.add ec60404_4710_1_2188 ec60404_4710_1_1936

@[reducible] noncomputable def ec60404_4710_1_3088 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3071

@[reducible] noncomputable def ec60404_4710_1_3089 :
    Nat :=
  Nat.add ec60404_4710_1_2191 ec60404_4710_1_1917

@[reducible] noncomputable def ec60404_4710_1_3091 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1467

@[reducible] noncomputable def ec60404_4710_1_3092 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1333

@[reducible] noncomputable def ec60404_4710_1_3094 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3058

@[reducible] noncomputable def ec60404_4710_1_3095 :
    Nat :=
  Nat.add ec60404_4710_1_2401 ec60404_4710_1_1670

@[reducible] noncomputable def ec60404_4710_1_3097 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1333

@[reducible] noncomputable def ec60404_4710_1_3098 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1569

@[reducible] noncomputable def ec60404_4710_1_3099 :
    Nat :=
  Nat.add ec60404_4710_1_1877 ec60404_4710_1_2250

@[reducible] noncomputable def ec60404_4710_1_3100 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1262

@[reducible] noncomputable def ec60404_4710_1_3101 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1261

@[reducible] noncomputable def ec60404_4710_1_3102 :
    Nat :=
  ec60404_4710_1_2417 ec60404_4710_1_1650

@[reducible] noncomputable def ec60404_4710_1_3103 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1467

@[reducible] noncomputable def ec60404_4710_1_3104 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1569

@[reducible] noncomputable def ec60404_4710_1_3105 :
    Nat :=
  Nat.add ec60404_4710_1_2159 ec60404_4710_1_1965

@[reducible] noncomputable def ec60404_4710_1_3106 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1261

@[reducible] noncomputable def ec60404_4710_1_3107 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1262

@[reducible] noncomputable def ec60404_4710_1_3108 :
    Nat :=
  Nat.add ec60404_4710_1_1682 ec60404_4710_1_2415

@[reducible] noncomputable def ec60404_4710_1_3109 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 118059162071741130342399)) ec60404_4710_1_3075

@[reducible] noncomputable def ec60404_4710_1_3110 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129807421463370690713262300856319999)) ec60404_4710_1_3062

@[reducible] noncomputable def ec60404_4710_1_3111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071999)) ec60404_4710_1_3065

@[reducible] noncomputable def ec60404_4710_1_3112 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3070

@[reducible] noncomputable def ec60404_4710_1_3113 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_666) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_666 ec60404_4710_1_135 (ec60404_4710_1_2870 D R)

@[reducible] noncomputable def ec60404_4710_1_3114 :
    Nat :=
  ec60404_4710_1_17 ec60404_4710_1_3073

@[reducible] noncomputable def ec60404_4710_1_3115 :
    Nat :=
  ec60404_4710_1_75 ec60404_4710_1_3059

@[reducible] noncomputable def ec60404_4710_1_3116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1835007)) ec60404_4710_1_3069

@[reducible] noncomputable def ec60404_4710_1_3117 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_684) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_684 ec60404_4710_1_135 (ec60404_4710_1_2864 D R)

@[reducible] noncomputable def ec60404_4710_1_3118 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3072

@[reducible] noncomputable def ec60404_4710_1_3119 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1337

@[reducible] noncomputable def ec60404_4710_1_3120 :
    Nat :=
  Nat.add ec60404_4710_1_1797 ec60404_4710_1_2319

@[reducible] noncomputable def ec60404_4710_1_3121 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1371

@[reducible] noncomputable def ec60404_4710_1_3122 :
    Nat :=
  Nat.add ec60404_4710_1_2195 ec60404_4710_1_1965

@[reducible] noncomputable def ec60404_4710_1_3123 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1512

@[reducible] noncomputable def ec60404_4710_1_3124 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1347

@[reducible] noncomputable def ec60404_4710_1_3125 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1512

@[reducible] noncomputable def ec60404_4710_1_3126 :
    Nat :=
  Nat.add ec60404_4710_1_2348 ec60404_4710_1_1745

@[reducible] noncomputable def ec60404_4710_1_3127 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1668

@[reducible] noncomputable def ec60404_4710_1_3128 :
    Nat :=
  Nat.add ec60404_4710_1_2295 ec60404_4710_1_1884

@[reducible] noncomputable def ec60404_4710_1_3129 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1668

@[reducible] noncomputable def ec60404_4710_1_3130 :
    Nat :=
  Nat.add ec60404_4710_1_2502 ec60404_4710_1_1585

@[reducible] noncomputable def ec60404_4710_1_3131 :
    Nat :=
  Nat.add ec60404_4710_1_1690 ec60404_4710_1_2386

@[reducible] noncomputable def ec60404_4710_1_3132 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1371

@[reducible] noncomputable def ec60404_4710_1_3133 :
    Nat :=
  Nat.add ec60404_4710_1_2332 ec60404_4710_1_1833

@[reducible] noncomputable def ec60404_4710_1_3134 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1337

@[reducible] noncomputable def ec60404_4710_1_3135 :
    Nat :=
  Nat.add ec60404_4710_1_2059 ec60404_4710_1_2140

@[reducible] noncomputable def ec60404_4710_1_3137 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1347

@[reducible] noncomputable def ec60404_4710_1_3138 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3089

@[reducible] noncomputable def ec60404_4710_1_3139 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3099

@[reducible] noncomputable def ec60404_4710_1_3140 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23611832414348226068479)) ec60404_4710_1_3087

@[reducible] noncomputable def ec60404_4710_1_3141 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1389

@[reducible] noncomputable def ec60404_4710_1_3142 :
    Nat :=
  Nat.add ec60404_4710_1_2395 ec60404_4710_1_1771

@[reducible] noncomputable def ec60404_4710_1_3143 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2986 j D R ec60404_4710_1_587

@[reducible] noncomputable def ec60404_4710_1_3144 :
    Nat :=
  Nat.add ec60404_4710_1_2425 ec60404_4710_1_1689

@[reducible] noncomputable def ec60404_4710_1_3145 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1360

@[reducible] noncomputable def ec60404_4710_1_3146 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1360

@[reducible] noncomputable def ec60404_4710_1_3147 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1597

@[reducible] noncomputable def ec60404_4710_1_3148 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1389

@[reducible] noncomputable def ec60404_4710_1_3149 :
    Nat :=
  Nat.add ec60404_4710_1_2390 ec60404_4710_1_1746

@[reducible] noncomputable def ec60404_4710_1_3150 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1597

@[reducible] noncomputable def ec60404_4710_1_3151 :
    Nat :=
  Nat.add ec60404_4710_1_1992 ec60404_4710_1_2235

@[reducible] noncomputable def ec60404_4710_1_3152 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1443

@[reducible] noncomputable def ec60404_4710_1_3153 :
    Nat :=
  Nat.add ec60404_4710_1_1896 ec60404_4710_1_2334

@[reducible] noncomputable def ec60404_4710_1_3154 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1721

@[reducible] noncomputable def ec60404_4710_1_3155 :
    Nat :=
  Nat.add ec60404_4710_1_2385 ec60404_4710_1_1751

@[reducible] noncomputable def ec60404_4710_1_3156 :
    Nat :=
  Nat.add ec60404_4710_1_2346 ec60404_4710_1_1849

@[reducible] noncomputable def ec60404_4710_1_3157 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1721

@[reducible] noncomputable def ec60404_4710_1_3158 :
    Nat :=
  Nat.add ec60404_4710_1_2400 ec60404_4710_1_1745

@[reducible] noncomputable def ec60404_4710_1_3159 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1443

@[reducible] noncomputable def ec60404_4710_1_3160 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3121

@[reducible] noncomputable def ec60404_4710_1_3161 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3131

@[reducible] noncomputable def ec60404_4710_1_3162 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_3133

@[reducible] noncomputable def ec60404_4710_1_3163 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3120

@[reducible] noncomputable def ec60404_4710_1_3164 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3130

@[reducible] noncomputable def ec60404_4710_1_3165 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1788

@[reducible] noncomputable def ec60404_4710_1_3166 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1472

@[reducible] noncomputable def ec60404_4710_1_3167 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1457

@[reducible] noncomputable def ec60404_4710_1_3168 :
    Nat :=
  Nat.add ec60404_4710_1_2254 ec60404_4710_1_2024

@[reducible] noncomputable def ec60404_4710_1_3169 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1457

@[reducible] noncomputable def ec60404_4710_1_3170 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1442

@[reducible] noncomputable def ec60404_4710_1_3171 :
    Nat :=
  Nat.add ec60404_4710_1_1959 ec60404_4710_1_2302

@[reducible] noncomputable def ec60404_4710_1_3172 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1788

@[reducible] noncomputable def ec60404_4710_1_3173 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1472

@[reducible] noncomputable def ec60404_4710_1_3174 :
    Nat :=
  Nat.add ec60404_4710_1_2039 ec60404_4710_1_2238

@[reducible] noncomputable def ec60404_4710_1_3175 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1663

@[reducible] noncomputable def ec60404_4710_1_3176 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3145

@[reducible] noncomputable def ec60404_4710_1_3177 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3148

@[reducible] noncomputable def ec60404_4710_1_3178 :
    Nat :=
  ec60404_4710_1_1739 ec60404_4710_1_2489

@[reducible] noncomputable def ec60404_4710_1_3179 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3152

@[reducible] noncomputable def ec60404_4710_1_3180 :
    Nat :=
  Nat.add ec60404_4710_1_2107 ec60404_4710_1_2159

@[reducible] noncomputable def ec60404_4710_1_3181 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1663

@[reducible] noncomputable def ec60404_4710_1_3182 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1442

@[reducible] noncomputable def ec60404_4710_1_3183 :
    Nat :=
  Nat.add ec60404_4710_1_2122 ec60404_4710_1_2144

@[reducible] noncomputable def ec60404_4710_1_3184 :
    Nat :=
  Nat.add ec60404_4710_1_2275 ec60404_4710_1_2006

@[reducible] noncomputable def ec60404_4710_1_3185 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42418988415486127794066848379891928268799)) ec60404_4710_1_3151

@[reducible] noncomputable def ec60404_4710_1_3186 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_3149

@[reducible] noncomputable def ec60404_4710_1_3188 :
    Nat :=
  ec60404_4710_1_23 ec60404_4710_1_3153

@[reducible] noncomputable def ec60404_4710_1_3189 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1495

@[reducible] noncomputable def ec60404_4710_1_3190 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1545

@[reducible] noncomputable def ec60404_4710_1_3191 :
    Nat :=
  Nat.add ec60404_4710_1_2044 ec60404_4710_1_2266

@[reducible] noncomputable def ec60404_4710_1_3193 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1686

@[reducible] noncomputable def ec60404_4710_1_3194 :
    Nat :=
  Nat.add ec60404_4710_1_2239 ec60404_4710_1_2063

@[reducible] noncomputable def ec60404_4710_1_3195 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1686

@[reducible] noncomputable def ec60404_4710_1_3196 :
    Nat :=
  Nat.add ec60404_4710_1_1925 ec60404_4710_1_2354

@[reducible] noncomputable def ec60404_4710_1_3197 :
    Nat :=
  Nat.add ec60404_4710_1_2323 ec60404_4710_1_2006

@[reducible] noncomputable def ec60404_4710_1_3198 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3182

@[reducible] noncomputable def ec60404_4710_1_3199 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1479

@[reducible] noncomputable def ec60404_4710_1_3200 :
    Nat :=
  Nat.add ec60404_4710_1_2290 ec60404_4710_1_2053

@[reducible] noncomputable def ec60404_4710_1_3201 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1812

@[reducible] noncomputable def ec60404_4710_1_3202 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3169

@[reducible] noncomputable def ec60404_4710_1_3203 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1495

@[reducible] noncomputable def ec60404_4710_1_3204 :
    Nat :=
  Nat.add ec60404_4710_1_1807 ec60404_4710_1_2428

@[reducible] noncomputable def ec60404_4710_1_3206 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1545

@[reducible] noncomputable def ec60404_4710_1_3208 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1812

@[reducible] noncomputable def ec60404_4710_1_3209 :
    Nat :=
  Nat.add ec60404_4710_1_2559 ec60404_4710_1_1622

@[reducible] noncomputable def ec60404_4710_1_3210 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1479

@[reducible] noncomputable def ec60404_4710_1_3213 :
    Nat :=
  ec60404_4710_1_5 ec60404_4710_1_3180

@[reducible] noncomputable def ec60404_4710_1_3215 :
    Nat :=
  ec60404_4710_1_77 ec60404_4710_1_3171

@[reducible] noncomputable def ec60404_4710_1_3216 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3168

@[reducible] noncomputable def ec60404_4710_1_3217 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3174

@[reducible] noncomputable def ec60404_4710_1_3218 :
    Nat :=
  ec60404_4710_1_24 ec60404_4710_1_3183

@[reducible] noncomputable def ec60404_4710_1_3221 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3195

@[reducible] noncomputable def ec60404_4710_1_3222 :
    Nat :=
  Nat.add ec60404_4710_1_2514 ec60404_4710_1_1771

@[reducible] noncomputable def ec60404_4710_1_3223 :
    Nat :=
  Nat.add ec60404_4710_1_2526 ec60404_4710_1_1751

@[reducible] noncomputable def ec60404_4710_1_3224 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1538

@[reducible] noncomputable def ec60404_4710_1_3225 :
    Nat :=
  Nat.add ec60404_4710_1_2147 ec60404_4710_1_2206

@[reducible] noncomputable def ec60404_4710_1_3226 :
    Nat :=
  Nat.add ec60404_4710_1_2389 ec60404_4710_1_1929

@[reducible] noncomputable def ec60404_4710_1_3227 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1897

@[reducible] noncomputable def ec60404_4710_1_3229 :
    Nat :=
  Nat.add ec60404_4710_1_1934 ec60404_4710_1_2413

@[reducible] noncomputable def ec60404_4710_1_3230 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1538

@[reducible] noncomputable def ec60404_4710_1_3231 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1897

@[reducible] noncomputable def ec60404_4710_1_3232 :
    Nat :=
  Nat.add ec60404_4710_1_1872 ec60404_4710_1_2429

@[reducible] noncomputable def ec60404_4710_1_3233 :
    Nat :=
  Nat.add ec60404_4710_1_2170 ec60404_4710_1_2202

@[reducible] noncomputable def ec60404_4710_1_3234 :
    Nat :=
  Nat.add ec60404_4710_1_2048 ec60404_4710_1_2320

@[reducible] noncomputable def ec60404_4710_1_3235 :
    Nat :=
  Nat.add ec60404_4710_1_2003 ec60404_4710_1_2357

@[reducible] noncomputable def ec60404_4710_1_3236 :
    Nat :=
  Nat.add ec60404_4710_1_2172 ec60404_4710_1_2194

@[reducible] noncomputable def ec60404_4710_1_3237 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1592

@[reducible] noncomputable def ec60404_4710_1_3238 :
    Nat :=
  Nat.add ec60404_4710_1_2358 ec60404_4710_1_1991

@[reducible] noncomputable def ec60404_4710_1_3239 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1520

@[reducible] noncomputable def ec60404_4710_1_3240 :
    Nat :=
  Nat.add ec60404_4710_1_1500 ec60404_4710_1_2658

@[reducible] noncomputable def ec60404_4710_1_3241 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1755

@[reducible] noncomputable def ec60404_4710_1_3242 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1592

@[reducible] noncomputable def ec60404_4710_1_3244 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1520

@[reducible] noncomputable def ec60404_4710_1_3245 :
    Nat :=
  Nat.add ec60404_4710_1_2356 ec60404_4710_1_1965

@[reducible] noncomputable def ec60404_4710_1_3246 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1755

@[reducible] noncomputable def ec60404_4710_1_3247 :
    Nat :=
  ec60404_4710_1_14 ec60404_4710_1_3194

@[reducible] noncomputable def ec60404_4710_1_3248 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3196

@[reducible] noncomputable def ec60404_4710_1_3250 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_3246

@[reducible] noncomputable def ec60404_4710_1_3251 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_3204

@[reducible] noncomputable def ec60404_4710_1_3252 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_3241

@[reducible] noncomputable def ec60404_4710_1_3254 :
    Nat :=
  ec60404_4710_1_32 ec60404_4710_1_3191

@[reducible] noncomputable def ec60404_4710_1_3255 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_303 (ec60404_4710_1_3143 j D R)

@[reducible] noncomputable def ec60404_4710_1_3257 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1587

@[reducible] noncomputable def ec60404_4710_1_3258 :
    Nat :=
  Nat.add ec60404_4710_1_2174 ec60404_4710_1_2212

@[reducible] noncomputable def ec60404_4710_1_3259 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1632

@[reducible] noncomputable def ec60404_4710_1_3260 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1928

@[reducible] noncomputable def ec60404_4710_1_3261 :
    Nat :=
  Nat.add ec60404_4710_1_2380 ec60404_4710_1_2055

@[reducible] noncomputable def ec60404_4710_1_3262 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_193 (ec60404_4710_1_3187 j D R)

@[reducible] noncomputable def ec60404_4710_1_3263 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1632

@[reducible] noncomputable def ec60404_4710_1_3264 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1828

@[reducible] noncomputable def ec60404_4710_1_3265 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1591

@[reducible] noncomputable def ec60404_4710_1_3266 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1587

@[reducible] noncomputable def ec60404_4710_1_3267 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1928

@[reducible] noncomputable def ec60404_4710_1_3268 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1828

@[reducible] noncomputable def ec60404_4710_1_3269 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3231

@[reducible] noncomputable def ec60404_4710_1_3270 :
    Nat :=
  Nat.add ec60404_4710_1_2402 ec60404_4710_1_1965

@[reducible] noncomputable def ec60404_4710_1_3271 :
    Nat :=
  Nat.add ec60404_4710_1_2524 ec60404_4710_1_1794

@[reducible] noncomputable def ec60404_4710_1_3272 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1591

@[reducible] noncomputable def ec60404_4710_1_3273 :
    Nat :=
  ec60404_4710_1_32 ec60404_4710_1_3232

@[reducible] noncomputable def ec60404_4710_1_3274 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_3240

@[reducible] noncomputable def ec60404_4710_1_3275 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 507060240091291760598573907967999)) ec60404_4710_1_3235

@[reducible] noncomputable def ec60404_4710_1_3276 :
    Nat :=
  ec60404_4710_1_15 ec60404_4710_1_3234

@[reducible] noncomputable def ec60404_4710_1_3277 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3225

@[reducible] noncomputable def ec60404_4710_1_3278 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1661

@[reducible] noncomputable def ec60404_4710_1_3279 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1861

@[reducible] noncomputable def ec60404_4710_1_3280 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1726

@[reducible] noncomputable def ec60404_4710_1_3281 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1661

@[reducible] noncomputable def ec60404_4710_1_3282 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1726

@[reducible] noncomputable def ec60404_4710_1_3283 :
    Nat :=
  Nat.add ec60404_4710_1_2041 ec60404_4710_1_2407

@[reducible] noncomputable def ec60404_4710_1_3284 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_1976

@[reducible] noncomputable def ec60404_4710_1_3285 :
    Nat :=
  Nat.add ec60404_4710_1_2392 ec60404_4710_1_2038

@[reducible] noncomputable def ec60404_4710_1_3286 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1677

@[reducible] noncomputable def ec60404_4710_1_3287 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_1976

@[reducible] noncomputable def ec60404_4710_1_3288 :
    Nat :=
  Nat.add ec60404_4710_1_2451 ec60404_4710_1_2006

@[reducible] noncomputable def ec60404_4710_1_3289 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1861

@[reducible] noncomputable def ec60404_4710_1_3290 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1677

@[reducible] noncomputable def ec60404_4710_1_3291 :
    Nat :=
  Nat.add ec60404_4710_1_2120 ec60404_4710_1_2313

@[reducible] noncomputable def ec60404_4710_1_3292 :
    Nat :=
  Nat.add ec60404_4710_1_2158 ec60404_4710_1_2274

@[reducible] noncomputable def ec60404_4710_1_3294 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2027

@[reducible] noncomputable def ec60404_4710_1_3295 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1920

@[reducible] noncomputable def ec60404_4710_1_3296 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1702

@[reducible] noncomputable def ec60404_4710_1_3297 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1754

@[reducible] noncomputable def ec60404_4710_1_3298 :
    Nat :=
  Nat.add ec60404_4710_1_2472 ec60404_4710_1_2006

@[reducible] noncomputable def ec60404_4710_1_3299 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1754

@[reducible] noncomputable def ec60404_4710_1_3300 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1718

@[reducible] noncomputable def ec60404_4710_1_3301 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1702

@[reducible] noncomputable def ec60404_4710_1_3302 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1920

@[reducible] noncomputable def ec60404_4710_1_3303 :
    Nat :=
  Nat.add ec60404_4710_1_2558 ec60404_4710_1_1878

@[reducible] noncomputable def ec60404_4710_1_3304 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2027

@[reducible] noncomputable def ec60404_4710_1_3305 :
    Nat :=
  Nat.add ec60404_4710_1_2137 ec60404_4710_1_2375

@[reducible] noncomputable def ec60404_4710_1_3306 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1718

@[reducible] noncomputable def ec60404_4710_1_3307 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3283

@[reducible] noncomputable def ec60404_4710_1_3308 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_775) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_775 R (ec60404_4710_1_3113 D R)

@[reducible] noncomputable def ec60404_4710_1_3309 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_729) :=
  fun (D : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_729 R (ec60404_4710_1_3117 D R)

@[reducible] noncomputable def ec60404_4710_1_3310 :
    Nat :=
  ec60404_4710_1_32 ec60404_4710_1_3292

@[reducible] noncomputable def ec60404_4710_1_3311 :
    Nat :=
  ec60404_4710_1_15 ec60404_4710_1_3291

@[reducible] noncomputable def ec60404_4710_1_3312 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_1978

@[reducible] noncomputable def ec60404_4710_1_3313 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3304

@[reducible] noncomputable def ec60404_4710_1_3314 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3295

@[reducible] noncomputable def ec60404_4710_1_3315 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1835

@[reducible] noncomputable def ec60404_4710_1_3316 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2091

@[reducible] noncomputable def ec60404_4710_1_3317 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2091

@[reducible] noncomputable def ec60404_4710_1_3318 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1767

@[reducible] noncomputable def ec60404_4710_1_3319 :
    Nat :=
  Nat.add ec60404_4710_1_2251 ec60404_4710_1_2275

@[reducible] noncomputable def ec60404_4710_1_3320 :
    Nat :=
  Nat.add ec60404_4710_1_1889 ec60404_4710_1_2592

@[reducible] noncomputable def ec60404_4710_1_3321 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1744

@[reducible] noncomputable def ec60404_4710_1_3322 :
    Nat :=
  Nat.add ec60404_4710_1_2032 ec60404_4710_1_2478

@[reducible] noncomputable def ec60404_4710_1_3323 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1835

@[reducible] noncomputable def ec60404_4710_1_3324 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1744

@[reducible] noncomputable def ec60404_4710_1_3325 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_1978

@[reducible] noncomputable def ec60404_4710_1_3326 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1767

@[reducible] noncomputable def ec60404_4710_1_3328 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec60404_4710_1_3305

@[reducible] noncomputable def ec60404_4710_1_3330 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3303

@[reducible] noncomputable def ec60404_4710_1_3331 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2030

@[reducible] noncomputable def ec60404_4710_1_3332 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2126

@[reducible] noncomputable def ec60404_4710_1_3333 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2126

@[reducible] noncomputable def ec60404_4710_1_3334 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1811

@[reducible] noncomputable def ec60404_4710_1_3335 :
    Nat :=
  Nat.add ec60404_4710_1_2095 ec60404_4710_1_2469

@[reducible] noncomputable def ec60404_4710_1_3336 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1882

@[reducible] noncomputable def ec60404_4710_1_3337 :
    Nat :=
  Nat.add ec60404_4710_1_2181 ec60404_4710_1_2376

@[reducible] noncomputable def ec60404_4710_1_3338 :
    Nat :=
  Nat.add ec60404_4710_1_2179 ec60404_4710_1_2369

@[reducible] noncomputable def ec60404_4710_1_3339 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1792

@[reducible] noncomputable def ec60404_4710_1_3340 :
    Nat :=
  ec60404_4710_1_2567 ec60404_4710_1_1965

@[reducible] noncomputable def ec60404_4710_1_3341 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2030

@[reducible] noncomputable def ec60404_4710_1_3342 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1811

@[reducible] noncomputable def ec60404_4710_1_3343 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1882

@[reducible] noncomputable def ec60404_4710_1_3344 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1792

@[reducible] noncomputable def ec60404_4710_1_3345 :
    Nat :=
  Nat.add ec60404_4710_1_1800 ec60404_4710_1_2631

@[reducible] noncomputable def ec60404_4710_1_3346 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 225179981368524799)) ec60404_4710_1_3320

@[reducible] noncomputable def ec60404_4710_1_3347 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3319

@[reducible] noncomputable def ec60404_4710_1_3349 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1887

@[reducible] noncomputable def ec60404_4710_1_3350 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2173

@[reducible] noncomputable def ec60404_4710_1_3351 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_1945

@[reducible] noncomputable def ec60404_4710_1_3352 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1887

@[reducible] noncomputable def ec60404_4710_1_3353 :
    Nat :=
  Nat.add ec60404_4710_1_1939 ec60404_4710_1_2605

@[reducible] noncomputable def ec60404_4710_1_3354 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1890

@[reducible] noncomputable def ec60404_4710_1_3355 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2173

@[reducible] noncomputable def ec60404_4710_1_3356 :
    Nat :=
  Nat.add ec60404_4710_1_1736 ec60404_4710_1_2713

@[reducible] noncomputable def ec60404_4710_1_3357 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2093

@[reducible] noncomputable def ec60404_4710_1_3358 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_1945

@[reducible] noncomputable def ec60404_4710_1_3359 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2093

@[reducible] noncomputable def ec60404_4710_1_3360 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3333

@[reducible] noncomputable def ec60404_4710_1_3361 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1890

@[reducible] noncomputable def ec60404_4710_1_3362 :
    Nat :=
  Nat.add ec60404_4710_1_2600 ec60404_4710_1_1918

@[reducible] noncomputable def ec60404_4710_1_3363 :
    Nat :=
  ec60404_4710_1_102 ec60404_4710_1_3345

@[reducible] noncomputable def ec60404_4710_1_3364 :
    Nat :=
  ec60404_4710_1_17 ec60404_4710_1_3337

@[reducible] noncomputable def ec60404_4710_1_3365 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3335

@[reducible] noncomputable def ec60404_4710_1_3366 :
    Nat :=
  Nat.add ec60404_4710_1_1553 ec60404_4710_1_2816

@[reducible] noncomputable def ec60404_4710_1_3367 :
    Nat :=
  ec60404_4710_1_75 ec60404_4710_1_3338

@[reducible] noncomputable def ec60404_4710_1_3368 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3262 j D R ec60404_4710_1_587

@[reducible] noncomputable def ec60404_4710_1_3369 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1935

@[reducible] noncomputable def ec60404_4710_1_3370 :
    Nat :=
  Nat.add ec60404_4710_1_2479 ec60404_4710_1_2141

@[reducible] noncomputable def ec60404_4710_1_3371 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2002

@[reducible] noncomputable def ec60404_4710_1_3372 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2002

@[reducible] noncomputable def ec60404_4710_1_3373 :
    Nat :=
  Nat.add ec60404_4710_1_2577 ec60404_4710_1_2050

@[reducible] noncomputable def ec60404_4710_1_3374 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1944

@[reducible] noncomputable def ec60404_4710_1_3375 :
    Nat :=
  Nat.add ec60404_4710_1_2487 ec60404_4710_1_2169

@[reducible] noncomputable def ec60404_4710_1_3376 :
    Nat :=
  Nat.add ec60404_4710_1_1666 ec60404_4710_1_2785

@[reducible] noncomputable def ec60404_4710_1_3377 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1944

@[reducible] noncomputable def ec60404_4710_1_3378 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1935

@[reducible] noncomputable def ec60404_4710_1_3379 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2131

@[reducible] noncomputable def ec60404_4710_1_3380 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3351

@[reducible] noncomputable def ec60404_4710_1_3381 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3361

@[reducible] noncomputable def ec60404_4710_1_3382 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3349

@[reducible] noncomputable def ec60404_4710_1_3383 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2189

@[reducible] noncomputable def ec60404_4710_1_3384 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2189

@[reducible] noncomputable def ec60404_4710_1_3386 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2131

@[reducible] noncomputable def ec60404_4710_1_3387 :
    Nat :=
  ec60404_4710_1_16 ec60404_4710_1_3353

@[reducible] noncomputable def ec60404_4710_1_3388 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2231

@[reducible] noncomputable def ec60404_4710_1_3389 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_1982

@[reducible] noncomputable def ec60404_4710_1_3390 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_1977

@[reducible] noncomputable def ec60404_4710_1_3391 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_1977

@[reducible] noncomputable def ec60404_4710_1_3392 :
    Nat :=
  Nat.add ec60404_4710_1_2598 ec60404_4710_1_2020

@[reducible] noncomputable def ec60404_4710_1_3393 :
    Nat :=
  Nat.add ec60404_4710_1_2086 ec60404_4710_1_2588

@[reducible] noncomputable def ec60404_4710_1_3394 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2043

@[reducible] noncomputable def ec60404_4710_1_3395 :
    Nat :=
  Nat.add ec60404_4710_1_2175 ec60404_4710_1_2492

@[reducible] noncomputable def ec60404_4710_1_3396 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2168

@[reducible] noncomputable def ec60404_4710_1_3397 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_1982

@[reducible] noncomputable def ec60404_4710_1_3398 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2168

@[reducible] noncomputable def ec60404_4710_1_3399 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2231

@[reducible] noncomputable def ec60404_4710_1_3400 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2043

@[reducible] noncomputable def ec60404_4710_1_3401 :
    Nat :=
  Nat.add ec60404_4710_1_2085 ec60404_4710_1_2594

@[reducible] noncomputable def ec60404_4710_1_3402 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3373

@[reducible] noncomputable def ec60404_4710_1_3403 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3376

@[reducible] noncomputable def ec60404_4710_1_3405 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3375

@[reducible] noncomputable def ec60404_4710_1_3406 :
    Nat :=
  ec60404_4710_1_45 ec60404_4710_1_3370

@[reducible] noncomputable def ec60404_4710_1_3407 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2193

@[reducible] noncomputable def ec60404_4710_1_3408 :
    Nat :=
  Nat.add ec60404_4710_1_2315 ec60404_4710_1_2409

@[reducible] noncomputable def ec60404_4710_1_3409 :
    Nat :=
  Nat.add ec60404_4710_1_2583 ec60404_4710_1_2114

@[reducible] noncomputable def ec60404_4710_1_3410 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2066

@[reducible] noncomputable def ec60404_4710_1_3412 :
    Nat :=
  Nat.add ec60404_4710_1_2123 ec60404_4710_1_2585

@[reducible] noncomputable def ec60404_4710_1_3413 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2193

@[reducible] noncomputable def ec60404_4710_1_3414 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2018

@[reducible] noncomputable def ec60404_4710_1_3415 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2023

@[reducible] noncomputable def ec60404_4710_1_3416 :
    Nat :=
  Nat.add ec60404_4710_1_2284 ec60404_4710_1_2441

@[reducible] noncomputable def ec60404_4710_1_3417 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2023

@[reducible] noncomputable def ec60404_4710_1_3418 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2293

@[reducible] noncomputable def ec60404_4710_1_3420 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2066

@[reducible] noncomputable def ec60404_4710_1_3421 :
    Nat :=
  Nat.add ec60404_4710_1_2281 ec60404_4710_1_2445

@[reducible] noncomputable def ec60404_4710_1_3422 :
    Nat :=
  Nat.add ec60404_4710_1_2843 ec60404_4710_1_1623

@[reducible] noncomputable def ec60404_4710_1_3423 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2018

@[reducible] noncomputable def ec60404_4710_1_3424 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2293

@[reducible] noncomputable def ec60404_4710_1_3425 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3395

@[reducible] noncomputable def ec60404_4710_1_3426 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3393

@[reducible] noncomputable def ec60404_4710_1_3427 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3392

@[reducible] noncomputable def ec60404_4710_1_3428 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3401

@[reducible] noncomputable def ec60404_4710_1_3429 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2259

@[reducible] noncomputable def ec60404_4710_1_3430 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2108

@[reducible] noncomputable def ec60404_4710_1_3431 :
    Nat :=
  Nat.add ec60404_4710_1_2388 ec60404_4710_1_2355

@[reducible] noncomputable def ec60404_4710_1_3432 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2324

@[reducible] noncomputable def ec60404_4710_1_3433 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2259

@[reducible] noncomputable def ec60404_4710_1_3434 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2080

@[reducible] noncomputable def ec60404_4710_1_3435 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2077

@[reducible] noncomputable def ec60404_4710_1_3436 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_221) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_269 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368

@[reducible] noncomputable def ec60404_4710_1_3437 :
    Nat :=
  Nat.add ec60404_4710_1_1580 ec60404_4710_1_2901

@[reducible] noncomputable def ec60404_4710_1_3438 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2080

@[reducible] noncomputable def ec60404_4710_1_3439 :
    Nat :=
  Nat.add ec60404_4710_1_2322 ec60404_4710_1_2426

@[reducible] noncomputable def ec60404_4710_1_3440 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2077

@[reducible] noncomputable def ec60404_4710_1_3441 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3423

@[reducible] noncomputable def ec60404_4710_1_3443 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2108

@[reducible] noncomputable def ec60404_4710_1_3444 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2324

@[reducible] noncomputable def ec60404_4710_1_3445 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_303 (ec60404_4710_1_3368 j D R)

@[reducible] noncomputable def ec60404_4710_1_3448 :
    Nat :=
  Nat.add ec60404_4710_1_2306 ec60404_4710_1_2459

@[reducible] noncomputable def ec60404_4710_1_3449 :
    Nat :=
  ec60404_4710_1_23 ec60404_4710_1_3408

@[reducible] noncomputable def ec60404_4710_1_3450 :
    Nat :=
  ec60404_4710_1_77 ec60404_4710_1_3421

@[reducible] noncomputable def ec60404_4710_1_3451 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3412

@[reducible] noncomputable def ec60404_4710_1_3452 :
    Nat :=
  ec60404_4710_1_33 ec60404_4710_1_3416

@[reducible] noncomputable def ec60404_4710_1_3453 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_3422

@[reducible] noncomputable def ec60404_4710_1_3454 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2291

@[reducible] noncomputable def ec60404_4710_1_3455 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2171

@[reducible] noncomputable def ec60404_4710_1_3456 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2115

@[reducible] noncomputable def ec60404_4710_1_3457 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_3438

@[reducible] noncomputable def ec60404_4710_1_3458 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2350

@[reducible] noncomputable def ec60404_4710_1_3459 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2291

@[reducible] noncomputable def ec60404_4710_1_3460 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3432

@[reducible] noncomputable def ec60404_4710_1_3461 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_3430

@[reducible] noncomputable def ec60404_4710_1_3462 :
    Nat :=
  Nat.add ec60404_4710_1_1673 ec60404_4710_1_2899

@[reducible] noncomputable def ec60404_4710_1_3463 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2133

@[reducible] noncomputable def ec60404_4710_1_3464 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2133

@[reducible] noncomputable def ec60404_4710_1_3465 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2350

@[reducible] noncomputable def ec60404_4710_1_3466 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2171

@[reducible] noncomputable def ec60404_4710_1_3467 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2115

@[reducible] noncomputable def ec60404_4710_1_3469 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3431

@[reducible] noncomputable def ec60404_4710_1_3470 :
    Nat :=
  ec60404_4710_1_15 ec60404_4710_1_3439

@[reducible] noncomputable def ec60404_4710_1_3471 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3437

@[reducible] noncomputable def ec60404_4710_1_3472 :
    Nat :=
  Nat.add ec60404_4710_1_1774 ec60404_4710_1_2880

@[reducible] noncomputable def ec60404_4710_1_3473 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2146

@[reducible] noncomputable def ec60404_4710_1_3474 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2338

@[reducible] noncomputable def ec60404_4710_1_3475 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2183

@[reducible] noncomputable def ec60404_4710_1_3476 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3455

@[reducible] noncomputable def ec60404_4710_1_3477 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_3464

@[reducible] noncomputable def ec60404_4710_1_3478 :
    Nat :=
  Nat.add ec60404_4710_1_2957 ec60404_4710_1_1578

@[reducible] noncomputable def ec60404_4710_1_3479 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2156

@[reducible] noncomputable def ec60404_4710_1_3480 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2183

@[reducible] noncomputable def ec60404_4710_1_3481 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3456

@[reducible] noncomputable def ec60404_4710_1_3482 :
    Nat :=
  ec60404_4710_1_2461 ec60404_4710_1_2405

@[reducible] noncomputable def ec60404_4710_1_3483 :
    Nat :=
  Nat.add ec60404_4710_1_2192 ec60404_4710_1_2599

@[reducible] noncomputable def ec60404_4710_1_3484 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2338

@[reducible] noncomputable def ec60404_4710_1_3485 :
    Nat :=
  Nat.add ec60404_4710_1_2377 ec60404_4710_1_2503

@[reducible] noncomputable def ec60404_4710_1_3486 :
    Nat :=
  Nat.add ec60404_4710_1_2087 ec60404_4710_1_2684

@[reducible] noncomputable def ec60404_4710_1_3487 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2146

@[reducible] noncomputable def ec60404_4710_1_3488 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2156

@[reducible] noncomputable def ec60404_4710_1_3489 :
    Nat :=
  ec60404_4710_1_2468 ec60404_4710_1_2405

@[reducible] noncomputable def ec60404_4710_1_3490 :
    Nat :=
  Nat.add ec60404_4710_1_2340 ec60404_4710_1_2540

@[reducible] noncomputable def ec60404_4710_1_3491 :
    Nat :=
  ec60404_4710_1_34 ec60404_4710_1_3462

@[reducible] noncomputable def ec60404_4710_1_3492 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2200

@[reducible] noncomputable def ec60404_4710_1_3493 :
    Nat :=
  Nat.add ec60404_4710_1_2310 ec60404_4710_1_2560

@[reducible] noncomputable def ec60404_4710_1_3494 :
    Nat :=
  Nat.add ec60404_4710_1_2694 ec60404_4710_1_2114

@[reducible] noncomputable def ec60404_4710_1_3495 :
    Nat :=
  Nat.add ec60404_4710_1_2890 ec60404_4710_1_1783

@[reducible] noncomputable def ec60404_4710_1_3496 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2200

@[reducible] noncomputable def ec60404_4710_1_3497 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2226

@[reducible] noncomputable def ec60404_4710_1_3498 :
    Nat :=
  Nat.add ec60404_4710_1_2065 ec60404_4710_1_2736

@[reducible] noncomputable def ec60404_4710_1_3499 :
    Nat :=
  Nat.add ec60404_4710_1_2331 ec60404_4710_1_2563

@[reducible] noncomputable def ec60404_4710_1_3500 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2226

@[reducible] noncomputable def ec60404_4710_1_3501 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2374

@[reducible] noncomputable def ec60404_4710_1_3502 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2196

@[reducible] noncomputable def ec60404_4710_1_3503 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2374

@[reducible] noncomputable def ec60404_4710_1_3504 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2196

@[reducible] noncomputable def ec60404_4710_1_3505 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_4710_1_3474

@[reducible] noncomputable def ec60404_4710_1_3506 :
    Nat :=
  Nat.mul (nat_lit 32) ec60404_4710_1_3474

@[reducible] noncomputable def ec60404_4710_1_3507 :
    Nat :=
  Nat.add ec60404_4710_1_2988 ec60404_4710_1_1546

@[reducible] noncomputable def ec60404_4710_1_3508 :
    Nat :=
  Nat.add ec60404_4710_1_2765 ec60404_4710_1_2016

@[reducible] noncomputable def ec60404_4710_1_3509 :
    Nat :=
  ec60404_4710_1_2417 ec60404_4710_1_2498

@[reducible] noncomputable def ec60404_4710_1_3510 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3478

@[reducible] noncomputable def ec60404_4710_1_3511 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3472

@[reducible] noncomputable def ec60404_4710_1_3512 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_3486

@[reducible] noncomputable def ec60404_4710_1_3515 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38579845218451853537810841599)) ec60404_4710_1_3483

@[reducible] noncomputable def ec60404_4710_1_3517 :
    Nat :=
  Nat.add ec60404_4710_1_2252 ec60404_4710_1_2621

@[reducible] noncomputable def ec60404_4710_1_3518 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2221

@[reducible] noncomputable def ec60404_4710_1_3519 :
    Nat :=
  Nat.add ec60404_4710_1_2125 ec60404_4710_1_2719

@[reducible] noncomputable def ec60404_4710_1_3521 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2221

@[reducible] noncomputable def ec60404_4710_1_3522 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2393

@[reducible] noncomputable def ec60404_4710_1_3523 :
    Nat :=
  Nat.add ec60404_4710_1_2387 ec60404_4710_1_2511

@[reducible] noncomputable def ec60404_4710_1_3524 :
    Nat :=
  Nat.add ec60404_4710_1_2040 ec60404_4710_1_2799

@[reducible] noncomputable def ec60404_4710_1_3525 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3497

@[reducible] noncomputable def ec60404_4710_1_3526 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2280

@[reducible] noncomputable def ec60404_4710_1_3527 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2222

@[reducible] noncomputable def ec60404_4710_1_3528 :
    Nat :=
  Nat.add ec60404_4710_1_2534 ec60404_4710_1_2382

@[reducible] noncomputable def ec60404_4710_1_3529 :
    Nat :=
  Nat.add ec60404_4710_1_2444 ec60404_4710_1_2473

@[reducible] noncomputable def ec60404_4710_1_3530 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2222

@[reducible] noncomputable def ec60404_4710_1_3531 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3496

@[reducible] noncomputable def ec60404_4710_1_3532 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2393

@[reducible] noncomputable def ec60404_4710_1_3533 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2280

@[reducible] noncomputable def ec60404_4710_1_3534 :
    Nat :=
  Nat.add ec60404_4710_1_2446 ec60404_4710_1_2505

@[reducible] noncomputable def ec60404_4710_1_3535 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3495

@[reducible] noncomputable def ec60404_4710_1_3536 :
    Nat :=
  ec60404_4710_1_23 ec60404_4710_1_3493

@[reducible] noncomputable def ec60404_4710_1_3537 :
    Nat :=
  Nat.add ec60404_4710_1_2620 ec60404_4710_1_2287

@[reducible] noncomputable def ec60404_4710_1_3539 :
    Nat :=
  ec60404_4710_1_15 ec60404_4710_1_3499

@[reducible] noncomputable def ec60404_4710_1_3540 :
    Nat :=
  ec60404_4710_1_85 ec60404_4710_1_3498

@[reducible] noncomputable def ec60404_4710_1_3541 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3508

@[reducible] noncomputable def ec60404_4710_1_3542 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_447 (ec60404_4710_1_3436 j D R)

@[reducible] noncomputable def ec60404_4710_1_3546 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_4710_1_3530

@[reducible] noncomputable def ec60404_4710_1_3547 :
    Nat :=
  Nat.add ec60404_4710_1_2772 ec60404_4710_1_2104

@[reducible] noncomputable def ec60404_4710_1_3548 :
    Nat :=
  Nat.add ec60404_4710_1_2333 ec60404_4710_1_2603

@[reducible] noncomputable def ec60404_4710_1_3549 :
    Nat :=
  Nat.add ec60404_4710_1_2074 ec60404_4710_1_2789

@[reducible] noncomputable def ec60404_4710_1_3550 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2278

@[reducible] noncomputable def ec60404_4710_1_3551 :
    Nat :=
  Nat.add ec60404_4710_1_2224 ec60404_4710_1_2661

@[reducible] noncomputable def ec60404_4710_1_3552 :
    Nat :=
  Nat.add ec60404_4710_1_2833 ec60404_4710_1_1957

@[reducible] noncomputable def ec60404_4710_1_3553 :
    Nat :=
  Nat.add ec60404_4710_1_2987 ec60404_4710_1_1680

@[reducible] noncomputable def ec60404_4710_1_3554 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2437

@[reducible] noncomputable def ec60404_4710_1_3556 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2279

@[reducible] noncomputable def ec60404_4710_1_3557 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2339

@[reducible] noncomputable def ec60404_4710_1_3558 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2437

@[reducible] noncomputable def ec60404_4710_1_3559 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2279

@[reducible] noncomputable def ec60404_4710_1_3560 :
    Nat :=
  Nat.add ec60404_4710_1_2813 ec60404_4710_1_2045

@[reducible] noncomputable def ec60404_4710_1_3561 :
    Nat :=
  Nat.add ec60404_4710_1_2634 ec60404_4710_1_2269

@[reducible] noncomputable def ec60404_4710_1_3562 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2278

@[reducible] noncomputable def ec60404_4710_1_3563 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2339

@[reducible] noncomputable def ec60404_4710_1_3564 :
    Nat :=
  Nat.add ec60404_4710_1_2199 ec60404_4710_1_2677

@[reducible] noncomputable def ec60404_4710_1_3566 :
    Nat :=
  ec60404_4710_1_23 ec60404_4710_1_3523

@[reducible] noncomputable def ec60404_4710_1_3567 :
    Nat :=
  ec60404_4710_1_113 ec60404_4710_1_3517

@[reducible] noncomputable def ec60404_4710_1_3568 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3519

@[reducible] noncomputable def ec60404_4710_1_3569 :
    Nat :=
  ec60404_4710_1_32 ec60404_4710_1_3524

@[reducible] noncomputable def ec60404_4710_1_3570 :
    Nat :=
  Nat.add ec60404_4710_1_2519 ec60404_4710_1_2475

@[reducible] noncomputable def ec60404_4710_1_3571 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2325

@[reducible] noncomputable def ec60404_4710_1_3572 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2364

@[reducible] noncomputable def ec60404_4710_1_3573 :
    Nat :=
  ec60404_4710_1_2536 ec60404_4710_1_2477

@[reducible] noncomputable def ec60404_4710_1_3574 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2314

@[reducible] noncomputable def ec60404_4710_1_3575 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2364

@[reducible] noncomputable def ec60404_4710_1_3576 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2325

@[reducible] noncomputable def ec60404_4710_1_3577 :
    Nat :=
  ec60404_4710_1_2541 ec60404_4710_1_2477

@[reducible] noncomputable def ec60404_4710_1_3578 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2314

@[reducible] noncomputable def ec60404_4710_1_3579 :
    Nat :=
  ec60404_4710_1_33 ec60404_4710_1_3561

@[reducible] noncomputable def ec60404_4710_1_3580 :
    Nat :=
  ec60404_4710_1_85 ec60404_4710_1_3549

@[reducible] noncomputable def ec60404_4710_1_3581 :
    Nat :=
  Nat.add ec60404_4710_1_2418 ec60404_4710_1_2571

@[reducible] noncomputable def ec60404_4710_1_3582 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3564

@[reducible] noncomputable def ec60404_4710_1_3583 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3551

@[reducible] noncomputable def ec60404_4710_1_3584 :
    Nat :=
  ec60404_4710_1_5 ec60404_4710_1_3547

@[reducible] noncomputable def ec60404_4710_1_3585 :
    Nat :=
  Nat.add ec60404_4710_1_1892 ec60404_4710_1_2950

@[reducible] noncomputable def ec60404_4710_1_3586 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2351

@[reducible] noncomputable def ec60404_4710_1_3587 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2360

@[reducible] noncomputable def ec60404_4710_1_3588 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2351

@[reducible] noncomputable def ec60404_4710_1_3589 :
    Nat :=
  Nat.add ec60404_4710_1_2826 ec60404_4710_1_2118

@[reducible] noncomputable def ec60404_4710_1_3590 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3572

@[reducible] noncomputable def ec60404_4710_1_3591 :
    Nat :=
  Nat.add ec60404_4710_1_2956 ec60404_4710_1_1899

@[reducible] noncomputable def ec60404_4710_1_3592 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2410

@[reducible] noncomputable def ec60404_4710_1_3593 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3577

@[reducible] noncomputable def ec60404_4710_1_3594 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2410

@[reducible] noncomputable def ec60404_4710_1_3595 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2360

@[reducible] noncomputable def ec60404_4710_1_3596 :
    Nat :=
  ec60404_4710_1_113 ec60404_4710_1_3570

@[reducible] noncomputable def ec60404_4710_1_3597 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2420

@[reducible] noncomputable def ec60404_4710_1_3598 :
    Nat :=
  Nat.add ec60404_4710_1_3060 ec60404_4710_1_1717

@[reducible] noncomputable def ec60404_4710_1_3599 :
    Nat :=
  Nat.add ec60404_4710_1_2848 ec60404_4710_1_2105

@[reducible] noncomputable def ec60404_4710_1_3600 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2420

@[reducible] noncomputable def ec60404_4710_1_3601 :
    Nat :=
  Nat.mul (nat_lit 32) ec60404_4710_1_3594

@[reducible] noncomputable def ec60404_4710_1_3602 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2391

@[reducible] noncomputable def ec60404_4710_1_3603 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3587

@[reducible] noncomputable def ec60404_4710_1_3604 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2412

@[reducible] noncomputable def ec60404_4710_1_3605 :
    Nat :=
  Nat.add ec60404_4710_1_1825 ec60404_4710_1_2997

@[reducible] noncomputable def ec60404_4710_1_3606 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2412

@[reducible] noncomputable def ec60404_4710_1_3607 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2391

@[reducible] noncomputable def ec60404_4710_1_3608 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3585

@[reducible] noncomputable def ec60404_4710_1_3609 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3591

@[reducible] noncomputable def ec60404_4710_1_3610 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2449

@[reducible] noncomputable def ec60404_4710_1_3611 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2435

@[reducible] noncomputable def ec60404_4710_1_3612 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2470

@[reducible] noncomputable def ec60404_4710_1_3613 :
    Nat :=
  Nat.add ec60404_4710_1_2223 ec60404_4710_1_2787

@[reducible] noncomputable def ec60404_4710_1_3614 :
    Nat :=
  Nat.add ec60404_4710_1_2587 ec60404_4710_1_2510

@[reducible] noncomputable def ec60404_4710_1_3615 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2470

@[reducible] noncomputable def ec60404_4710_1_3616 :
    Nat :=
  Nat.add ec60404_4710_1_2113 ec60404_4710_1_2867

@[reducible] noncomputable def ec60404_4710_1_3617 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2449

@[reducible] noncomputable def ec60404_4710_1_3618 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3606

@[reducible] noncomputable def ec60404_4710_1_3619 :
    Nat :=
  Nat.add ec60404_4710_1_2780 ec60404_4710_1_2263

@[reducible] noncomputable def ec60404_4710_1_3620 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2435

@[reducible] noncomputable def ec60404_4710_1_3621 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_4710_1_3602

@[reducible] noncomputable def ec60404_4710_1_3622 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3598

@[reducible] noncomputable def ec60404_4710_1_3623 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_221) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_269 (ec60404_4710_1_3187 j D R) ec60404_4710_1_1368

@[reducible] noncomputable def ec60404_4710_1_3624 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3599

@[reducible] noncomputable def ec60404_4710_1_3625 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3605

@[reducible] noncomputable def ec60404_4710_1_3626 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2518

@[reducible] noncomputable def ec60404_4710_1_3627 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2485

@[reducible] noncomputable def ec60404_4710_1_3628 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2504

@[reducible] noncomputable def ec60404_4710_1_3629 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2518

@[reducible] noncomputable def ec60404_4710_1_3630 :
    Nat :=
  Nat.add ec60404_4710_1_2152 ec60404_4710_1_2865

@[reducible] noncomputable def ec60404_4710_1_3631 :
    Nat :=
  Nat.add ec60404_4710_1_2153 ec60404_4710_1_2874

@[reducible] noncomputable def ec60404_4710_1_3632 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2485

@[reducible] noncomputable def ec60404_4710_1_3633 :
    Nat :=
  Nat.add ec60404_4710_1_3054 ec60404_4710_1_1845

@[reducible] noncomputable def ec60404_4710_1_3634 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2504

@[reducible] noncomputable def ec60404_4710_1_3635 :
    Nat :=
  Nat.mul (nat_lit 32) ec60404_4710_1_3620

@[reducible] noncomputable def ec60404_4710_1_3636 :
    Nat :=
  ec60404_4710_1_27 ec60404_4710_1_3613

@[reducible] noncomputable def ec60404_4710_1_3637 :
    Nat :=
  ec60404_4710_1_13 ec60404_4710_1_3616

@[reducible] noncomputable def ec60404_4710_1_3638 :
    Nat :=
  ec60404_4710_1_113 ec60404_4710_1_3614

@[reducible] noncomputable def ec60404_4710_1_3639 :
    Nat :=
  Nat.add ec60404_4710_1_2623 ec60404_4710_1_2513

@[reducible] noncomputable def ec60404_4710_1_3640 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2521

@[reducible] noncomputable def ec60404_4710_1_3641 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2523

@[reducible] noncomputable def ec60404_4710_1_3642 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2523

@[reducible] noncomputable def ec60404_4710_1_3643 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2521

@[reducible] noncomputable def ec60404_4710_1_3644 :
    Nat :=
  Nat.mul (nat_lit 32) ec60404_4710_1_3628

@[reducible] noncomputable def ec60404_4710_1_3645 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2546

@[reducible] noncomputable def ec60404_4710_1_3646 :
    Nat :=
  Nat.add ec60404_4710_1_2597 ec60404_4710_1_2568

@[reducible] noncomputable def ec60404_4710_1_3647 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2546

@[reducible] noncomputable def ec60404_4710_1_3648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3777893186295716170956799)) ec60404_4710_1_3630

@[reducible] noncomputable def ec60404_4710_1_3649 :
    Nat → Nat :=
  Nat.add ec60404_4710_1_3641

@[reducible] noncomputable def ec60404_4710_1_3651 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 123794003928538027489912422399)) ec60404_4710_1_3631

@[reducible] noncomputable def ec60404_4710_1_3653 :
    Nat :=
  Nat.add ec60404_4710_1_2185 ec60404_4710_1_2897

@[reducible] noncomputable def ec60404_4710_1_3654 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2553

@[reducible] noncomputable def ec60404_4710_1_3655 :
    Nat :=
  Nat.add ec60404_4710_1_2578 ec60404_4710_1_2602

@[reducible] noncomputable def ec60404_4710_1_3656 :
    Nat :=
  Nat.add ec60404_4710_1_1772 ec60404_4710_1_3144

@[reducible] noncomputable def ec60404_4710_1_3657 :
    Nat :=
  ec60404_4710_1_2618 ec60404_4710_1_2576

@[reducible] noncomputable def ec60404_4710_1_3658 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2553

@[reducible] noncomputable def ec60404_4710_1_3659 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2549

@[reducible] noncomputable def ec60404_4710_1_3660 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3645

@[reducible] noncomputable def ec60404_4710_1_3661 :
    Nat :=
  Nat.add ec60404_4710_1_2509 ec60404_4710_1_2650

@[reducible] noncomputable def ec60404_4710_1_3662 :
    Nat :=
  Nat.add ec60404_4710_1_1984 ec60404_4710_1_3026

@[reducible] noncomputable def ec60404_4710_1_3663 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2549

@[reducible] noncomputable def ec60404_4710_1_3664 :
    Nat :=
  Nat.add ec60404_4710_1_2204 ec60404_4710_1_2885

@[reducible] noncomputable def ec60404_4710_1_3665 :
    Nat :=
  ec60404_4710_1_2616 ec60404_4710_1_2576

@[reducible] noncomputable def ec60404_4710_1_3666 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 70368744308735)) ec60404_4710_1_3639

@[reducible] noncomputable def ec60404_4710_1_3667 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2570

@[reducible] noncomputable def ec60404_4710_1_3668 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2570

@[reducible] noncomputable def ec60404_4710_1_3669 :
    Nat :=
  Nat.add ec60404_4710_1_2575 ec60404_4710_1_2625

@[reducible] noncomputable def ec60404_4710_1_3670 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2581

@[reducible] noncomputable def ec60404_4710_1_3671 :
    Nat :=
  Nat.add ec60404_4710_1_2190 ec60404_4710_1_2918

@[reducible] noncomputable def ec60404_4710_1_3672 :
    Nat :=
  Nat.add ec60404_4710_1_2207 ec60404_4710_1_2930

@[reducible] noncomputable def ec60404_4710_1_3673 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2581

@[reducible] noncomputable def ec60404_4710_1_3674 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3656

@[reducible] noncomputable def ec60404_4710_1_3675 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 247588007857076054979965747199)) ec60404_4710_1_3664

@[reducible] noncomputable def ec60404_4710_1_3676 :
    Nat :=
  ec60404_4710_1_128 ec60404_4710_1_3661

@[reducible] noncomputable def ec60404_4710_1_3677 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8112963841460668169578900514406399)) ec60404_4710_1_3653

@[reducible] noncomputable def ec60404_4710_1_3678 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3662

@[reducible] noncomputable def ec60404_4710_1_3679 :
    Nat :=
  ec60404_4710_1_2648 ec60404_4710_1_2607

@[reducible] noncomputable def ec60404_4710_1_3680 :
    Nat :=
  ec60404_4710_1_2645 ec60404_4710_1_2612

@[reducible] noncomputable def ec60404_4710_1_3682 :
    Nat :=
  ec60404_4710_1_2647 ec60404_4710_1_2612

@[reducible] noncomputable def ec60404_4710_1_3683 :
    Nat :=
  Nat.add ec60404_4710_1_2058 ec60404_4710_1_3051

@[reducible] noncomputable def ec60404_4710_1_3684 :
    Nat :=
  Nat.add ec60404_4710_1_2554 ec60404_4710_1_2676

@[reducible] noncomputable def ec60404_4710_1_3685 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_447 (ec60404_4710_1_3623 j D R)

@[reducible] noncomputable def ec60404_4710_1_3686 :
    Nat :=
  Nat.add ec60404_4710_1_2440 ec60404_4710_1_2795

@[reducible] noncomputable def ec60404_4710_1_3687 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3673

@[reducible] noncomputable def ec60404_4710_1_3688 :
    Nat :=
  Nat.add ec60404_4710_1_2629 ec60404_4710_1_2615

@[reducible] noncomputable def ec60404_4710_1_3689 :
    Nat :=
  Nat.add ec60404_4710_1_2728 ec60404_4710_1_2520

@[reducible] noncomputable def ec60404_4710_1_3690 :
    Nat :=
  Nat.add ec60404_4710_1_2336 ec60404_4710_1_2875

@[reducible] noncomputable def ec60404_4710_1_3692 :
    Nat :=
  ec60404_4710_1_2642 ec60404_4710_1_2607

@[reducible] noncomputable def ec60404_4710_1_3694 :
    Nat :=
  Nat.add ec60404_4710_1_3218 ec60404_4710_1_1734

@[reducible] noncomputable def ec60404_4710_1_3695 :
    Nat :=
  Nat.add ec60404_4710_1_2255 ec60404_4710_1_2913

@[reducible] noncomputable def ec60404_4710_1_3696 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_4710_1_3668

@[reducible] noncomputable def ec60404_4710_1_3698 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3672

@[reducible] noncomputable def ec60404_4710_1_3700 :
    Nat :=
  ec60404_4710_1_13 ec60404_4710_1_3671

@[reducible] noncomputable def ec60404_4710_1_3702 :
    Nat :=
  Nat.add ec60404_4710_1_2619 ec60404_4710_1_2643

@[reducible] noncomputable def ec60404_4710_1_3703 :
    Nat :=
  Nat.add ec60404_4710_1_3229 ec60404_4710_1_1778

@[reducible] noncomputable def ec60404_4710_1_3704 :
    Nat :=
  Nat.add ec60404_4710_1_2547 ec60404_4710_1_2742

@[reducible] noncomputable def ec60404_4710_1_3705 :
    Nat :=
  Nat.add ec60404_4710_1_2316 ec60404_4710_1_2894

@[reducible] noncomputable def ec60404_4710_1_3706 :
    Nat :=
  Nat.add ec60404_4710_1_2701 ec60404_4710_1_2582

@[reducible] noncomputable def ec60404_4710_1_3707 :
    Nat :=
  ec60404_4710_1_49 ec60404_4710_1_3684

@[reducible] noncomputable def ec60404_4710_1_3708 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3690

@[reducible] noncomputable def ec60404_4710_1_3709 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6044629098073145873530874)) ec60404_4710_1_3695

@[reducible] noncomputable def ec60404_4710_1_3710 :
    Nat :=
  ec60404_4710_1_124 ec60404_4710_1_3688

@[reducible] noncomputable def ec60404_4710_1_3711 :
    Nat :=
  Nat.add ec60404_4710_1_3128 ec60404_4710_1_2054

@[reducible] noncomputable def ec60404_4710_1_3712 :
    Nat :=
  Nat.add ec60404_4710_1_2276 ec60404_4710_1_2945

@[reducible] noncomputable def ec60404_4710_1_3713 :
    Nat :=
  Nat.add ec60404_4710_1_2638 ec60404_4710_1_2651

@[reducible] noncomputable def ec60404_4710_1_3714 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3704

@[reducible] noncomputable def ec60404_4710_1_3715 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 214748692480)) ec60404_4710_1_3706

@[reducible] noncomputable def ec60404_4710_1_3716 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3705

@[reducible] noncomputable def ec60404_4710_1_3717 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3703

@[reducible] noncomputable def ec60404_4710_1_3719 :
    Nat :=
  Nat.add ec60404_4710_1_2299 ec60404_4710_1_2970

@[reducible] noncomputable def ec60404_4710_1_3720 :
    Nat :=
  Nat.add ec60404_4710_1_2632 ec60404_4710_1_2696

@[reducible] noncomputable def ec60404_4710_1_3721 :
    Nat :=
  Nat.add ec60404_4710_1_2636 ec60404_4710_1_2672

@[reducible] noncomputable def ec60404_4710_1_3722 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 396140812571321687967944867839)) ec60404_4710_1_3712

@[reducible] noncomputable def ec60404_4710_1_3723 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3713

@[reducible] noncomputable def ec60404_4710_1_3724 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3711

@[reducible] noncomputable def ec60404_4710_1_3725 :
    Nat :=
  Nat.add ec60404_4710_1_3277 ec60404_4710_1_1857

@[reducible] noncomputable def ec60404_4710_1_3726 :
    Nat :=
  Nat.add ec60404_4710_1_2685 ec60404_4710_1_2667

@[reducible] noncomputable def ec60404_4710_1_3727 :
    Nat :=
  Nat.add ec60404_4710_1_2482 ec60404_4710_1_2861

@[reducible] noncomputable def ec60404_4710_1_3728 :
    Nat :=
  Nat.add ec60404_4710_1_2270 ec60404_4710_1_3005

@[reducible] noncomputable def ec60404_4710_1_3729 :
    Nat :=
  Nat.add ec60404_4710_1_2838 ec60404_4710_1_2520

@[reducible] noncomputable def ec60404_4710_1_3730 :
    Nat :=
  Nat.add ec60404_4710_1_2286 ec60404_4710_1_3008

@[reducible] noncomputable def ec60404_4710_1_3731 :
    Nat :=
  Nat.add ec60404_4710_1_3200 ec60404_4710_1_1995

@[reducible] noncomputable def ec60404_4710_1_3732 :
    Nat :=
  Nat.add ec60404_4710_1_2614 ec60404_4710_1_2754

@[reducible] noncomputable def ec60404_4710_1_3733 :
    Nat :=
  ec60404_4710_1_14 ec60404_4710_1_3719

@[reducible] noncomputable def ec60404_4710_1_3734 :
    Nat :=
  ec60404_4710_1_124 ec60404_4710_1_3720

@[reducible] noncomputable def ec60404_4710_1_3735 :
    Nat :=
  Nat.add ec60404_4710_1_2640 ec60404_4710_1_2761

@[reducible] noncomputable def ec60404_4710_1_3736 :
    Nat :=
  Nat.add ec60404_4710_1_2740 ec60404_4710_1_2662

@[reducible] noncomputable def ec60404_4710_1_3737 :
    Nat :=
  Nat.add ec60404_4710_1_2303 ec60404_4710_1_3030

@[reducible] noncomputable def ec60404_4710_1_3738 :
    Nat :=
  Nat.add ec60404_4710_1_2533 ec60404_4710_1_2853

@[reducible] noncomputable def ec60404_4710_1_3739 :
    Nat :=
  Nat.add ec60404_4710_1_2825 ec60404_4710_1_2584

@[reducible] noncomputable def ec60404_4710_1_3741 :
    Nat :=
  ec60404_4710_1_2567 ec60404_4710_1_2849

@[reducible] noncomputable def ec60404_4710_1_3743 :
    Nat :=
  Nat.add ec60404_4710_1_2869 ec60404_4710_1_2520

@[reducible] noncomputable def ec60404_4710_1_3744 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30223145490365729367654374)) ec60404_4710_1_3730

@[reducible] noncomputable def ec60404_4710_1_3745 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_3726

@[reducible] noncomputable def ec60404_4710_1_3746 :
    Nat :=
  ec60404_4710_1_34 ec60404_4710_1_3731

@[reducible] noncomputable def ec60404_4710_1_3747 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10901795161962772852871647566233599)) ec60404_4710_1_3728

@[reducible] noncomputable def ec60404_4710_1_3748 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3727

@[reducible] noncomputable def ec60404_4710_1_3749 :
    Nat :=
  Nat.add ec60404_4710_1_2368 ec60404_4710_1_3015

@[reducible] noncomputable def ec60404_4710_1_3750 :
    Nat :=
  Nat.add ec60404_4710_1_2846 ec60404_4710_1_2584

@[reducible] noncomputable def ec60404_4710_1_3751 :
    Nat :=
  Nat.add ec60404_4710_1_2531 ec60404_4710_1_2891

@[reducible] noncomputable def ec60404_4710_1_3752 :
    Nat :=
  Nat.add ec60404_4710_1_2371 ec60404_4710_1_3003

@[reducible] noncomputable def ec60404_4710_1_3753 :
    Nat :=
  Nat.add ec60404_4710_1_2311 ec60404_4710_1_3034

@[reducible] noncomputable def ec60404_4710_1_3754 :
    Nat :=
  Nat.add ec60404_4710_1_2794 ec60404_4710_1_2625

@[reducible] noncomputable def ec60404_4710_1_3755 :
    Nat :=
  Nat.add ec60404_4710_1_2326 ec60404_4710_1_3033

@[reducible] noncomputable def ec60404_4710_1_3756 :
    Nat :=
  Nat.add ec60404_4710_1_2628 ec60404_4710_1_2783

@[reducible] noncomputable def ec60404_4710_1_3757 :
    Nat :=
  Nat.add ec60404_4710_1_2329 ec60404_4710_1_3023

@[reducible] noncomputable def ec60404_4710_1_3758 :
    Nat :=
  Nat.add ec60404_4710_1_2246 ec60404_4710_1_3105

@[reducible] noncomputable def ec60404_4710_1_3759 :
    Nat :=
  Nat.add ec60404_4710_1_2365 ec60404_4710_1_3000

@[reducible] noncomputable def ec60404_4710_1_3760 :
    Nat :=
  Nat.add ec60404_4710_1_2733 ec60404_4710_1_2682

@[reducible] noncomputable def ec60404_4710_1_3761 :
    Nat :=
  ec60404_4710_1_34 ec60404_4710_1_3736

@[reducible] noncomputable def ec60404_4710_1_3762 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3737

@[reducible] noncomputable def ec60404_4710_1_3763 :
    Nat :=
  Nat.add ec60404_4710_1_3226 ec60404_4710_1_2082

@[reducible] noncomputable def ec60404_4710_1_3764 :
    Nat :=
  Nat.add ec60404_4710_1_2776 ec60404_4710_1_2692

@[reducible] noncomputable def ec60404_4710_1_3765 :
    Nat :=
  Nat.add ec60404_4710_1_2070 ec60404_4710_1_3236

@[reducible] noncomputable def ec60404_4710_1_3766 :
    Nat :=
  Nat.add ec60404_4710_1_2881 ec60404_4710_1_2569

@[reducible] noncomputable def ec60404_4710_1_3767 :
    Nat :=
  Nat.add ec60404_4710_1_2652 ec60404_4710_1_2791

@[reducible] noncomputable def ec60404_4710_1_3768 :
    Nat :=
  Nat.add ec60404_4710_1_2665 ec60404_4710_1_2782

@[reducible] noncomputable def ec60404_4710_1_3769 :
    Nat :=
  Nat.add ec60404_4710_1_2574 ec60404_4710_1_2854

@[reducible] noncomputable def ec60404_4710_1_3770 :
    Nat :=
  ec60404_4710_1_2714 ec60404_4710_1_2756

@[reducible] noncomputable def ec60404_4710_1_3771 :
    Nat :=
  Nat.add ec60404_4710_1_2770 ec60404_4710_1_2678

@[reducible] noncomputable def ec60404_4710_1_3772 :
    Nat :=
  Nat.add ec60404_4710_1_3238 ec60404_4710_1_2062

@[reducible] noncomputable def ec60404_4710_1_3773 :
    Nat :=
  Nat.add ec60404_4710_1_3322 ec60404_4710_1_1891

@[reducible] noncomputable def ec60404_4710_1_3774 :
    Nat :=
  Nat.add ec60404_4710_1_2695 ec60404_4710_1_2760

@[reducible] noncomputable def ec60404_4710_1_3775 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3749

@[reducible] noncomputable def ec60404_4710_1_3776 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3755

@[reducible] noncomputable def ec60404_4710_1_3777 :
    Nat :=
  ec60404_4710_1_34 ec60404_4710_1_3752

@[reducible] noncomputable def ec60404_4710_1_3778 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3757

@[reducible] noncomputable def ec60404_4710_1_3779 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9876440375923674505679567279874)) ec60404_4710_1_3758

@[reducible] noncomputable def ec60404_4710_1_3780 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1980704062856608439838597119999)) ec60404_4710_1_3753

@[reducible] noncomputable def ec60404_4710_1_3781 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34845446063902412624998721323837176990924799)) ec60404_4710_1_3751

@[reducible] noncomputable def ec60404_4710_1_3782 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3759

@[reducible] noncomputable def ec60404_4710_1_3783 :
    Nat :=
  Nat.add ec60404_4710_1_2078 ec60404_4710_1_3258

@[reducible] noncomputable def ec60404_4710_1_3784 :
    Nat :=
  Nat.add ec60404_4710_1_2117 ec60404_4710_1_3233

@[reducible] noncomputable def ec60404_4710_1_3785 :
    Nat :=
  Nat.add ec60404_4710_1_2763 ec60404_4710_1_2734

@[reducible] noncomputable def ec60404_4710_1_3786 :
    Nat :=
  Nat.add ec60404_4710_1_2683 ec60404_4710_1_2784

@[reducible] noncomputable def ec60404_4710_1_3787 :
    Nat :=
  Nat.add ec60404_4710_1_2744 ec60404_4710_1_2755

@[reducible] noncomputable def ec60404_4710_1_3788 :
    Nat :=
  Nat.add ec60404_4710_1_2397 ec60404_4710_1_3032

@[reducible] noncomputable def ec60404_4710_1_3789 :
    Nat :=
  Nat.add ec60404_4710_1_2398 ec60404_4710_1_3031

@[reducible] noncomputable def ec60404_4710_1_3790 :
    Nat :=
  Nat.add ec60404_4710_1_2943 ec60404_4710_1_2520

@[reducible] noncomputable def ec60404_4710_1_3791 :
    Nat :=
  Nat.add ec60404_4710_1_2294 ec60404_4710_1_3122

@[reducible] noncomputable def ec60404_4710_1_3792 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3763

@[reducible] noncomputable def ec60404_4710_1_3793 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3765

@[reducible] noncomputable def ec60404_4710_1_3794 :
    Nat :=
  ec60404_4710_1_113 ec60404_4710_1_3768

@[reducible] noncomputable def ec60404_4710_1_3795 :
    Nat :=
  ec60404_4710_1_95 ec60404_4710_1_3771

@[reducible] noncomputable def ec60404_4710_1_3796 :
    Nat :=
  ec60404_4710_1_6 ec60404_4710_1_3774

@[reducible] noncomputable def ec60404_4710_1_3797 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3772

@[reducible] noncomputable def ec60404_4710_1_3798 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21267615480703288123800338054413654425599)) ec60404_4710_1_3769

@[reducible] noncomputable def ec60404_4710_1_3799 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3773

@[reducible] noncomputable def ec60404_4710_1_3800 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2353977482013850206207)) ec60404_4710_1_3764

@[reducible] noncomputable def ec60404_4710_1_3801 :
    Nat :=
  Nat.add ec60404_4710_1_2911 ec60404_4710_1_2584

@[reducible] noncomputable def ec60404_4710_1_3802 :
    Nat :=
  Nat.add ec60404_4710_1_2797 ec60404_4710_1_2743

@[reducible] noncomputable def ec60404_4710_1_3803 :
    Nat :=
  Nat.add ec60404_4710_1_2971 ec60404_4710_1_2520

@[reducible] noncomputable def ec60404_4710_1_3804 :
    Nat :=
  Nat.add ec60404_4710_1_2803 ec60404_4710_1_2722

@[reducible] noncomputable def ec60404_4710_1_3805 :
    Nat :=
  Nat.add ec60404_4710_1_2116 ec60404_4710_1_3271

@[reducible] noncomputable def ec60404_4710_1_3806 :
    Nat :=
  ec60404_4710_1_2753 ec60404_4710_1_2802

@[reducible] noncomputable def ec60404_4710_1_3807 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3784

@[reducible] noncomputable def ec60404_4710_1_3808 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 647262396476533932404584478452940799)) ec60404_4710_1_3791

@[reducible] noncomputable def ec60404_4710_1_3809 :
    Nat :=
  ec60404_4710_1_42 ec60404_4710_1_3785

@[reducible] noncomputable def ec60404_4710_1_3811 :
    Nat :=
  ec60404_4710_1_38 ec60404_4710_1_3788

@[reducible] noncomputable def ec60404_4710_1_3812 :
    Nat :=
  ec60404_4710_1_1 ec60404_4710_1_3789

@[reducible] noncomputable def ec60404_4710_1_3814 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3786

@[reducible] noncomputable def ec60404_4710_1_3815 :
    Nat :=
  Nat.add ec60404_4710_1_2617 ec60404_4710_1_2905

@[reducible] noncomputable def ec60404_4710_1_3816 :
    Nat :=
  Nat.add ec60404_4710_1_2948 ec60404_4710_1_2584

@[reducible] noncomputable def ec60404_4710_1_3817 :
    Nat :=
  Nat.add ec60404_4710_1_2455 ec60404_4710_1_3076

@[reducible] noncomputable def ec60404_4710_1_3818 :
    Nat :=
  Nat.add ec60404_4710_1_2793 ec60404_4710_1_2757

@[reducible] noncomputable def ec60404_4710_1_3819 :
    Nat :=
  Nat.add ec60404_4710_1_3285 ec60404_4710_1_2119

@[reducible] noncomputable def ec60404_4710_1_3820 :
    Nat :=
  Nat.add ec60404_4710_1_2771 ec60404_4710_1_2800

@[reducible] noncomputable def ec60404_4710_1_3821 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 524287)) ec60404_4710_1_3802

@[reducible] noncomputable def ec60404_4710_1_3822 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3805

@[reducible] noncomputable def ec60404_4710_1_3823 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3804

@[reducible] noncomputable def ec60404_4710_1_3824 :
    Nat :=
  Nat.add ec60404_4710_1_2630 ec60404_4710_1_2926

@[reducible] noncomputable def ec60404_4710_1_3825 :
    Nat :=
  Nat.add ec60404_4710_1_2856 ec60404_4710_1_2700

@[reducible] noncomputable def ec60404_4710_1_3826 :
    Nat :=
  Nat.add ec60404_4710_1_3406 ec60404_4710_1_1850

@[reducible] noncomputable def ec60404_4710_1_3827 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3819

@[reducible] noncomputable def ec60404_4710_1_3828 :
    Nat :=
  Nat.add ec60404_4710_1_2525 ec60404_4710_1_3053

@[reducible] noncomputable def ec60404_4710_1_3829 :
    Nat :=
  ec60404_4710_1_42 ec60404_4710_1_3820

@[reducible] noncomputable def ec60404_4710_1_3830 :
    Nat :=
  ec60404_4710_1_42 ec60404_4710_1_3818

@[reducible] noncomputable def ec60404_4710_1_3831 :
    Nat :=
  ec60404_4710_1_91 ec60404_4710_1_3817

@[reducible] noncomputable def ec60404_4710_1_3832 :
    Nat :=
  Nat.add ec60404_4710_1_2491 ec60404_4710_1_3102

@[reducible] noncomputable def ec60404_4710_1_3833 :
    Nat :=
  Nat.add ec60404_4710_1_2499 ec60404_4710_1_3095

@[reducible] noncomputable def ec60404_4710_1_3834 :
    Nat :=
  Nat.add ec60404_4710_1_2805 ec60404_4710_1_2811

@[reducible] noncomputable def ec60404_4710_1_3835 :
    Nat :=
  Nat.add ec60404_4710_1_2804 ec60404_4710_1_2820

@[reducible] noncomputable def ec60404_4710_1_3836 :
    Nat :=
  Nat.add ec60404_4710_1_2438 ec60404_4710_1_3126

@[reducible] noncomputable def ec60404_4710_1_3837 :
    Nat :=
  Nat.add ec60404_4710_1_2359 ec60404_4710_1_3184

@[reducible] noncomputable def ec60404_4710_1_3838 :
    Nat :=
  Nat.add ec60404_4710_1_3056 ec60404_4710_1_2544

@[reducible] noncomputable def ec60404_4710_1_3839 :
    Nat :=
  Nat.add ec60404_4710_1_2994 ec60404_4710_1_2610

@[reducible] noncomputable def ec60404_4710_1_3840 :
    Nat :=
  ec60404_4710_1_2960 ec60404_4710_1_2657

@[reducible] noncomputable def ec60404_4710_1_3841 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3836

@[reducible] noncomputable def ec60404_4710_1_3842 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3835

@[reducible] noncomputable def ec60404_4710_1_3844 :
    Nat :=
  Nat.add ec60404_4710_1_2460 ec60404_4710_1_3156

@[reducible] noncomputable def ec60404_4710_1_3845 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 343597383679)) ec60404_4710_1_3833

@[reducible] noncomputable def ec60404_4710_1_3846 :
    Nat :=
  ec60404_4710_1_70 ec60404_4710_1_3832

@[reducible] noncomputable def ec60404_4710_1_3847 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 118059162071741130342374)) ec60404_4710_1_3837

@[reducible] noncomputable def ec60404_4710_1_3849 :
    Nat :=
  ec60404_4710_1_42 ec60404_4710_1_3834

@[reducible] noncomputable def ec60404_4710_1_3850 :
    Nat :=
  Nat.add ec60404_4710_1_2384 ec60404_4710_1_3197

@[reducible] noncomputable def ec60404_4710_1_3851 :
    Nat :=
  Nat.add ec60404_4710_1_3485 ec60404_4710_1_1839

@[reducible] noncomputable def ec60404_4710_1_3853 :
    Nat :=
  Nat.add ec60404_4710_1_2443 ec60404_4710_1_3178

@[reducible] noncomputable def ec60404_4710_1_3854 :
    Nat :=
  Nat.add ec60404_4710_1_2936 ec60404_4710_1_2693

@[reducible] noncomputable def ec60404_4710_1_3855 :
    Nat :=
  Nat.add ec60404_4710_1_2481 ec60404_4710_1_3158

@[reducible] noncomputable def ec60404_4710_1_3856 :
    Nat :=
  Nat.add ec60404_4710_1_2914 ec60404_4710_1_2718

@[reducible] noncomputable def ec60404_4710_1_3857 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3839

@[reducible] noncomputable def ec60404_4710_1_3858 :
    Nat :=
  Nat.add ec60404_4710_1_2935 ec60404_4710_1_2750

@[reducible] noncomputable def ec60404_4710_1_3859 :
    Nat :=
  Nat.add ec60404_4710_1_2928 ec60404_4710_1_2764

@[reducible] noncomputable def ec60404_4710_1_3860 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7737125245533626718117887999)) ec60404_4710_1_3850

@[reducible] noncomputable def ec60404_4710_1_3861 :
    Nat :=
  ec60404_4710_1_47 ec60404_4710_1_3855

@[reducible] noncomputable def ec60404_4710_1_3862 :
    Nat :=
  ec60404_4710_1_43 ec60404_4710_1_3853

@[reducible] noncomputable def ec60404_4710_1_3863 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3851

@[reducible] noncomputable def ec60404_4710_1_3864 :
    Nat :=
  Nat.add ec60404_4710_1_2862 ec60404_4710_1_2836

@[reducible] noncomputable def ec60404_4710_1_3865 :
    Nat :=
  ec60404_4710_1_3019 ec60404_4710_1_2693

@[reducible] noncomputable def ec60404_4710_1_3866 :
    Nat :=
  Nat.add ec60404_4710_1_2457 ec60404_4710_1_3245

@[reducible] noncomputable def ec60404_4710_1_3867 :
    Nat :=
  Nat.add ec60404_4710_1_2552 ec60404_4710_1_3142

@[reducible] noncomputable def ec60404_4710_1_3868 :
    Nat :=
  Nat.add ec60404_4710_1_2978 ec60404_4710_1_2716

@[reducible] noncomputable def ec60404_4710_1_3869 :
    Nat :=
  Nat.add ec60404_4710_1_2548 ec60404_4710_1_3155

@[reducible] noncomputable def ec60404_4710_1_3870 :
    Nat :=
  Nat.add ec60404_4710_1_2992 ec60404_4710_1_2700

@[reducible] noncomputable def ec60404_4710_1_3871 :
    Nat :=
  Nat.add ec60404_4710_1_3162 ec60404_4710_1_2539

@[reducible] noncomputable def ec60404_4710_1_3872 :
    Nat :=
  Nat.add ec60404_4710_1_2528 ec60404_4710_1_3209

@[reducible] noncomputable def ec60404_4710_1_3873 :
    Nat :=
  ec60404_4710_1_2960 ec60404_4710_1_2801

@[reducible] noncomputable def ec60404_4710_1_3874 :
    Nat :=
  Nat.add ec60404_4710_1_3050 ec60404_4710_1_2700

@[reducible] noncomputable def ec60404_4710_1_3875 :
    Nat :=
  Nat.add ec60404_4710_1_2680 ec60404_4710_1_3038

@[reducible] noncomputable def ec60404_4710_1_3876 :
    Nat :=
  ec60404_4710_1_35 ec60404_4710_1_3864

@[reducible] noncomputable def ec60404_4710_1_3877 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3869

@[reducible] noncomputable def ec60404_4710_1_3878 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3867

@[reducible] noncomputable def ec60404_4710_1_3879 :
    Nat :=
  ec60404_4710_1_113 ec60404_4710_1_3866

@[reducible] noncomputable def ec60404_4710_1_3880 :
    Nat :=
  ec60404_4710_1_3057 ec60404_4710_1_2716

@[reducible] noncomputable def ec60404_4710_1_3881 :
    Nat :=
  Nat.add ec60404_4710_1_2866 ec60404_4710_1_2893

@[reducible] noncomputable def ec60404_4710_1_3882 :
    Nat :=
  Nat.add ec60404_4710_1_2879 ec60404_4710_1_2889

@[reducible] noncomputable def ec60404_4710_1_3883 :
    Nat :=
  Nat.add ec60404_4710_1_2476 ec60404_4710_1_3270

@[reducible] noncomputable def ec60404_4710_1_3884 :
    Nat :=
  Nat.add ec60404_4710_1_2161 ec60404_4710_1_3409

@[reducible] noncomputable def ec60404_4710_1_3885 :
    Nat :=
  Nat.add ec60404_4710_1_2699 ec60404_4710_1_3064

@[reducible] noncomputable def ec60404_4710_1_3886 :
    Nat :=
  ec60404_4710_1_93 ec60404_4710_1_3872

@[reducible] noncomputable def ec60404_4710_1_3887 :
    Nat :=
  ec60404_4710_1_22 ec60404_4710_1_3875

@[reducible] noncomputable def ec60404_4710_1_3888 :
    Nat :=
  Nat.add ec60404_4710_1_2766 ec60404_4710_1_3045

@[reducible] noncomputable def ec60404_4710_1_3889 :
    Nat :=
  Nat.add ec60404_4710_1_3097 ec60404_4710_1_2693

@[reducible] noncomputable def ec60404_4710_1_3890 :
    Nat :=
  Nat.add ec60404_4710_1_2818 ec60404_4710_1_2981

@[reducible] noncomputable def ec60404_4710_1_3891 :
    Nat :=
  Nat.add ec60404_4710_1_2745 ec60404_4710_1_3078

@[reducible] noncomputable def ec60404_4710_1_3892 :
    Nat :=
  ec60404_4710_1_96 ec60404_4710_1_3884

@[reducible] noncomputable def ec60404_4710_1_3893 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1165633190624450375687278689662818312697887588351999)) ec60404_4710_1_3885

@[reducible] noncomputable def ec60404_4710_1_3894 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 561410637142425599)) ec60404_4710_1_3883

@[reducible] noncomputable def ec60404_4710_1_3895 :
    Nat :=
  Nat.add ec60404_4710_1_3132 ec60404_4710_1_2693

@[reducible] noncomputable def ec60404_4710_1_3896 :
    Nat :=
  Nat.add ec60404_4710_1_2532 ec60404_4710_1_3288

@[reducible] noncomputable def ec60404_4710_1_3897 :
    Nat :=
  Nat.add ec60404_4710_1_2586 ec60404_4710_1_3222

@[reducible] noncomputable def ec60404_4710_1_3898 :
    Nat :=
  Nat.add ec60404_4710_1_2579 ec60404_4710_1_3223

@[reducible] noncomputable def ec60404_4710_1_3899 :
    Nat :=
  Nat.add ec60404_4710_1_2892 ec60404_4710_1_2920

@[reducible] noncomputable def ec60404_4710_1_3900 :
    Nat :=
  Nat.add ec60404_4710_1_3124 ec60404_4710_1_2700

@[reducible] noncomputable def ec60404_4710_1_3901 :
    Nat :=
  ec60404_4710_1_3250 ec60404_4710_1_2584

@[reducible] noncomputable def ec60404_4710_1_3902 :
    Nat :=
  ec60404_4710_1_49 ec60404_4710_1_3888

@[reducible] noncomputable def ec60404_4710_1_3904 :
    Nat :=
  ec60404_4710_1_42 ec60404_4710_1_3890

@[reducible] noncomputable def ec60404_4710_1_3905 :
    Nat :=
  ec60404_4710_1_22 ec60404_4710_1_3891

@[reducible] noncomputable def ec60404_4710_1_3906 :
    Nat :=
  Nat.add ec60404_4710_1_2831 ec60404_4710_1_2999

@[reducible] noncomputable def ec60404_4710_1_3907 :
    Nat :=
  Nat.add ec60404_4710_1_3146 ec60404_4710_1_2700

@[reducible] noncomputable def ec60404_4710_1_3908 :
    Nat :=
  Nat.add ec60404_4710_1_3260 ec60404_4710_1_2572

end OAI.NumberTheory.Transcendence.Exponential.ME
end


