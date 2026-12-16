-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Assembly.network_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:41.013062+00:00
-- url     : https://prove2.me/submissions/83d7cb57-6e6c-48ef-90f4-47ed6c85f80f

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_26.hex_e5.Def_OAIQ842AE004
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_2c.hex_36.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Assembly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real

/-! ## Multiplicity parameters -/

private theorem ec87256_851_1_420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399

private theorem ec87256_851_1_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399

private theorem ec87256_851_1_427 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 ec87256_851_1_80 ec87256_851_1_399 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399

private theorem ec87256_851_1_428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399

private theorem ec87256_851_1_430 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_426 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_426 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_426

private theorem ec87256_851_1_432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_426

private theorem ec87256_851_1_433 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_426 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_426

private theorem ec87256_851_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437

private theorem ec87256_851_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437

private theorem ec87256_851_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437

private theorem ec87256_851_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_133 ec87256_851_1_437 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437

private theorem ec87256_851_1_461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_455

private theorem ec87256_851_1_464 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_455

private theorem ec87256_851_1_465 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_455

private theorem ec87256_851_1_467 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_455

private theorem ec87256_851_1_468 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_455

private theorem ec87256_851_1_469 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_477 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 ec87256_851_1_75 ec87256_851_1_440 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_487 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_494 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 ec87256_851_1_89 ec87256_851_1_442 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_497 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_476 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_476 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_476

private theorem ec87256_851_1_499 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_484

private theorem ec87256_851_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_476

private theorem ec87256_851_1_502 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_476

private theorem ec87256_851_1_504 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_484

private theorem ec87256_851_1_559 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_851_1_66) ec87256_851_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_851_1_66)) (Nat.mul n ec87256_851_1_260) :=
  ec87256_851_1_468 ec87256_851_1_66 ec87256_851_1_260

private theorem ec87256_851_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 ec87256_851_1_48 ec87256_851_1_325 :=
  ec87256_851_1_425 ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325 ec87256_851_1_427

private theorem ec87256_851_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_86 ec87256_851_1_401 :=
  ec87256_851_1_452 ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401 ec87256_851_1_456

private theorem ec87256_851_1_599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 ec87256_851_1_51 ec87256_851_1_412 :=
  ec87256_851_1_471 ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412 ec87256_851_1_482

private theorem ec87256_851_1_602 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 ec87256_851_1_52 ec87256_851_1_327 :=
  ec87256_851_1_469 ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327 ec87256_851_1_494

private theorem ec87256_851_1_604 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 ec87256_851_1_19 ec87256_851_1_155 :=
  ec87256_851_1_425 ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155 ec87256_851_1_596

private theorem ec87256_851_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 ec87256_851_1_21 ec87256_851_1_224 :=
  ec87256_851_1_469 ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224 ec87256_851_1_602

private theorem ec87256_851_1_617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_45 ec87256_851_1_326 :=
  ec87256_851_1_452 ec87256_851_1_45 ec87256_851_1_27 ec87256_851_1_326 ec87256_851_1_597

private theorem ec87256_851_1_620 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 ec87256_851_1_0 ec87256_851_1_229 :=
  ec87256_851_1_471 ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229 ec87256_851_1_599

private theorem ec87256_851_1_627 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_9 ec87256_851_1_134 :=
  ec87256_851_1_452 ec87256_851_1_9 ec87256_851_1_66 ec87256_851_1_134 ec87256_851_1_617

private theorem ec87256_851_1_628 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_851_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_133 ec87256_851_1_9) :=
  ec87256_851_1_454 ec87256_851_1_9 ec87256_851_1_66 ec87256_851_1_134 ec87256_851_1_617

private theorem ec87256_851_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 (Nat.add ec87256_851_1_415 ec87256_851_1_593) (Bool.or Bool.true Bool.true) :=
  ec87256_851_1_464 ec87256_851_1_415 ec87256_851_1_593 Bool.true Bool.true (ec87256_851_1_465 ec87256_851_1_406 Bool.true (nat_lit 12799) (ec87256_851_1_461 ec87256_851_1_93 ec87256_851_1_67 ec87256_851_1_312 ec87256_851_1_320 (ec87256_851_1_559 (nat_lit 69) ec87256_851_1_628) (ec87256_851_1_467 ec87256_851_1_32 ec87256_851_1_317 (nat_lit 100) (ec87256_851_1_453 ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401 ec87256_851_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (Nat.add ec87256_851_1_360 ec87256_851_1_382) ec87256_851_1_93 ec87256_851_1_67 (Nat.mul (nat_lit 69) ec87256_851_1_165) (Nat.mul (nat_lit 100) ec87256_851_1_270) (ec87256_851_1_504 ec87256_851_1_66 ec87256_851_1_165 (nat_lit 69) (ec87256_851_1_477 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec87256_851_1_620)) (ec87256_851_1_499 ec87256_851_1_32 ec87256_851_1_270 (nat_lit 100) (ec87256_851_1_493 ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412 ec87256_851_1_482)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_484 ec87256_851_1_360 ec87256_851_1_382 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_484 ec87256_851_1_93 ec87256_851_1_339 ec87256_851_1_227 ec87256_851_1_266 (ec87256_851_1_499 ec87256_851_1_66 ec87256_851_1_170 (nat_lit 69) (ec87256_851_1_493 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec87256_851_1_620)) (ec87256_851_1_504 ec87256_851_1_329 ec87256_851_1_213 (nat_lit 100) (ec87256_851_1_477 ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229 ec87256_851_1_599)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_484 ec87256_851_1_363 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_484 ec87256_851_1_329 ec87256_851_1_32 ec87256_851_1_232 ec87256_851_1_288 (ec87256_851_1_493 ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229 ec87256_851_1_599) (ec87256_851_1_477 ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412 ec87256_851_1_482) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec87256_851_1_464 ec87256_851_1_404 ec87256_851_1_445 Bool.true Bool.false (ec87256_851_1_465 ec87256_851_1_390 Bool.true (nat_lit 99) (ec87256_851_1_461 ec87256_851_1_101 ec87256_851_1_64 ec87256_851_1_306 ec87256_851_1_273 (ec87256_851_1_559 (nat_lit 20493) ec87256_851_1_628) (ec87256_851_1_467 ec87256_851_1_31 ec87256_851_1_244 (nat_lit 1280) (ec87256_851_1_453 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec87256_851_1_627)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 (Nat.add ec87256_851_1_402 ec87256_851_1_381) ec87256_851_1_101 ec87256_851_1_64 (Nat.mul (nat_lit 20493) ec87256_851_1_194) (Nat.mul (nat_lit 1280) ec87256_851_1_154) (ec87256_851_1_433 ec87256_851_1_66 ec87256_851_1_194 (nat_lit 20493) (ec87256_851_1_420 ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155 ec87256_851_1_596)) (ec87256_851_1_432 ec87256_851_1_31 ec87256_851_1_154 (nat_lit 1280) (ec87256_851_1_428 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec87256_851_1_604)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_426 ec87256_851_1_402 ec87256_851_1_381 Bool.true Bool.false (ec87256_851_1_430 ec87256_851_1_389 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_426 ec87256_851_1_101 ec87256_851_1_69 ec87256_851_1_262 ec87256_851_1_315 (ec87256_851_1_432 ec87256_851_1_66 ec87256_851_1_249 (nat_lit 20493) (ec87256_851_1_428 ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155 ec87256_851_1_596)) (ec87256_851_1_433 ec87256_851_1_28 ec87256_851_1_259 (nat_lit 12800) (ec87256_851_1_420 ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325 ec87256_851_1_427)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (Nat.add ec87256_851_1_398 ec87256_851_1_403) ec87256_851_1_101 ec87256_851_1_69 (Nat.mul (nat_lit 20493) ec87256_851_1_173) (Nat.mul (nat_lit 12800) ec87256_851_1_237) (ec87256_851_1_502 ec87256_851_1_66 ec87256_851_1_173 (nat_lit 20493) (ec87256_851_1_474 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec87256_851_1_616)) (ec87256_851_1_500 ec87256_851_1_28 ec87256_851_1_237 (nat_lit 12800) (ec87256_851_1_487 ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224 ec87256_851_1_602)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_476 ec87256_851_1_398 ec87256_851_1_403 Bool.true Bool.false (ec87256_851_1_497 ec87256_851_1_370 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_476 ec87256_851_1_93 ec87256_851_1_339 ec87256_851_1_236 ec87256_851_1_309 (ec87256_851_1_500 ec87256_851_1_66 ec87256_851_1_142 (nat_lit 69) (ec87256_851_1_487 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec87256_851_1_616)) (ec87256_851_1_502 ec87256_851_1_329 ec87256_851_1_254 (nat_lit 100) (ec87256_851_1_474 ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327 ec87256_851_1_494)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec87256_851_1_497 ec87256_851_1_391 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_851_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_851_1_28) ec87256_851_1_304 ec87256_851_1_278 (ec87256_851_1_500 ec87256_851_1_329 ec87256_851_1_263 (nat_lit 594) (ec87256_851_1_487 ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327 ec87256_851_1_494)) (ec87256_851_1_502 ec87256_851_1_28 ec87256_851_1_230 (nat_lit 256) (ec87256_851_1_474 ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224 ec87256_851_1_602)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec87256_851_1_430 ec87256_851_1_358 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_851_1_28) ec87256_851_1_31 ec87256_851_1_301 ec87256_851_1_167 (ec87256_851_1_432 ec87256_851_1_28 ec87256_851_1_257 (nat_lit 10) (ec87256_851_1_428 ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325 ec87256_851_1_427)) (ec87256_851_1_420 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec87256_851_1_604) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec87256_851_1_465 ec87256_851_1_438 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_851_1_62 ec87256_851_1_31) ec87256_851_1_27 ec87256_851_1_400 ec87256_851_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec87256_851_1_455 ec87256_851_1_62 ec87256_851_1_31 ec87256_851_1_321 ec87256_851_1_225 (ec87256_851_1_468 ec87256_851_1_32 ec87256_851_1_316 (nat_lit 10) (ec87256_851_1_454 ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401 ec87256_851_1_456)) (ec87256_851_1_454 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec87256_851_1_627)) (ec87256_851_1_453 ec87256_851_1_45 ec87256_851_1_27 ec87256_851_1_326 ec87256_851_1_597) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

/-! ## Channels -/

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

private theorem y_le (sgn : ∀ j x, |A j x| = 1)
    (i : p.Label) {a : ℝ} (hz : ∀ x, |(e.z i x : ℝ)| ≤ exp a) (j : Fin p.σ.n) :
    |(y e A i j : ℝ)| ≤ p.Q * exp a := by
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * e.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : e.Axis, exp a := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, sgn, Int.cast_one, one_mul]
      exact hz _
    _ = Fintype.card e.Axis * exp a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.axis_bound) (exp_pos _).le

variable {P : PacketSys (G p.s ℤ)}

private theorem ec87256_2519_1_5 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec87256_2519_1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec87256_2519_1_11 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_6 p).2

private theorem ec87256_2519_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_6 p).1

private theorem ec87256_2519_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_11 p).1

private theorem ec87256_2519_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2519_1_26 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2519_1_26 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2519_1_26 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LE.le Real Real.instLE (ec87256_2519_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2519_1_26 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_2519_1_26 p)

private theorem ec87256_2519_1_48 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_26 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p))) (And (@LT.lt Real Real.instLT (ec87256_2519_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p))) (@LE.le Real Real.instLE (ec87256_2519_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec87256_2519_1_26 p)

private theorem ec87256_2519_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p))) (And (@LT.lt Real Real.instLT (ec87256_2519_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p))) (@LE.le Real Real.instLE (ec87256_2519_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec87256_2519_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_48 p).2

private theorem ec87256_2519_1_56 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_53 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_53 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec87256_2519_1_53 p)

private theorem ec87256_2519_1_58 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_53 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec87256_2519_1_53 p)

private theorem ec87256_2519_1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y a b c : Real), @Eq Real (ec87256_2519_1_53 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_53 p) y) c :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec87256_2519_1_53 p)

private theorem ec87256_2519_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_53 p) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_53 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec87256_2519_1_53 p)

private theorem ec87256_2519_1_73 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2519_1_27)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2519_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_2519_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2519_1_27) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2519_1_27 ((by decide +kernel))).2

private theorem ec87256_2519_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec87256_2519_1_52 (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 3) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec87256_2519_1_52 (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 3))

private theorem ec87256_2519_1_83 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_79 p) (ec87256_2519_1_79 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec87256_2519_1_79 p)

private theorem ec87256_2519_1_84 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_81 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec87256_2519_1_81 p)

private theorem ec87256_2519_1_106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2519_1_99 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2519_1_99 p))) (ec87256_2519_1_99 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2519_1_99 p)

private theorem ec87256_2519_1_108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2519_1_100 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2519_1_100 p))) (ec87256_2519_1_100 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2519_1_100 p)

private theorem ec87256_2519_1_109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2519_1_100 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_108 p).1

private theorem ec87256_2519_1_110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2519_1_99 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_106 p).1

private theorem ec87256_2519_1_119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_2519_1_93 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_93 p) (ec87256_2519_1_21 p)

private theorem ec87256_2519_1_120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LT.lt Real Real.instLT (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LE.le Real Real.instLE (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LE.le Real Real.instLE (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LE.le Real Real.instLE (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_53 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_53 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)

private theorem ec87256_2519_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_122 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_122 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec87256_2519_1_122 p)

private theorem ec87256_2519_1_125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LE.le Real Real.instLE (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_81 p) → @LE.le Real Real.instLE (ec87256_2519_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2519_1_53 p) → @LE.le Real Real.instLE (ec87256_2519_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_53 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2519_1_81 p) (ec87256_2519_1_53 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_53 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_120 p).2.2.2.2

private theorem ec87256_2519_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec87256_2519_1_85 ec87256_2519_1_23) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec87256_2519_1_23) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec87256_2519_1_23) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec87256_2519_1_85 ec87256_2519_1_23 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec87256_2519_1_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2519_1_130 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2519_1_130 p))) (ec87256_2519_1_130 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2519_1_130 p)

private theorem ec87256_2519_1_134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2519_1_130 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2519_1_131 p).1

private theorem ec87256_2519_1_141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_25 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)

private theorem ec87256_2519_1_142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) ec87256_2519_1_25 (ec87256_2519_1_123 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)

private theorem ec87256_2519_1_144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_25 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)

private theorem ec87256_2519_1_147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_145 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec87256_2519_1_145 p)

private theorem ec87256_2519_1_149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_2519_1_145 p)

private theorem ec87256_2519_1_152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec87256_2519_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec87256_2519_1_81 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 3) (nat_lit 0) (ec87256_2519_1_78 p)

private theorem ec87256_2519_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_145 p) ec87256_2519_1_70 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_145 p) (Nat.mul (Nat.succ n) ec87256_2519_1_70) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2519_1_145 p) ec87256_2519_1_70

private theorem ec87256_2519_1_176 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167 ec87256_2519_1_29 ec87256_2519_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167

private theorem ec87256_2519_1_177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167

private theorem ec87256_2519_1_178 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167

private theorem ec87256_2519_1_195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_145 p) ec87256_2519_1_75 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_145 p) ec87256_2519_1_89 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_145 p) (Nat.add ec87256_2519_1_75 ec87256_2519_1_89) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2519_1_145 p) ec87256_2519_1_75 ec87256_2519_1_89

private theorem ec87256_2519_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_25 ec87256_2519_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_141 p ec87256_2519_1_9 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_103 p) (ec87256_2519_1_142 p)

private theorem ec87256_2519_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) ec87256_2519_1_9 (ec87256_2519_1_103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) ec87256_2519_1_9 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_103 p) (ec87256_2519_1_142 p)

private theorem ec87256_2519_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_93 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec87256_2519_1_73 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_104 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_2519_1_110 p) (ec87256_2519_1_12 p))) (ec87256_2519_1_119 p)

private theorem ec87256_2519_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_25 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_144 p (nat_lit 1) (ec87256_2519_1_81 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec87256_2519_1_234 p)

private theorem ec87256_2519_1_287 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167 ec87256_2519_1_4 ec87256_2519_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167 ec87256_2519_1_4 ec87256_2519_1_143 ec87256_2519_1_67 ec87256_2519_1_176

private theorem ec87256_2519_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_145 p) (Nat.add ec87256_2519_1_66 ec87256_2519_1_46) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_2519_1_145 p) (ec87256_2519_1_15 p) (ec87256_2519_1_81 p) ec87256_2519_1_66 ec87256_2519_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2519_1_145 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_2519_1_61 (nat_lit 3) (ec87256_2519_1_144 p ec87256_2519_1_9 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_103 p) (ec87256_2519_1_142 p))) (ec87256_2519_1_141 p (nat_lit 1) (ec87256_2519_1_81 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec87256_2519_1_234 p)) (ec87256_2519_1_152 p)

private theorem ec87256_2519_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)

private theorem ec87256_2519_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)

private theorem ec87256_2519_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_180 (ec87256_2519_1_394 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)

private theorem ec87256_2519_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)

private theorem ec87256_2519_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_2519_1_397 p)

private theorem ec87256_2519_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_97) ec87256_2519_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_2519_1_97)) (Nat.mul n ec87256_2519_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p ec87256_2519_1_97 ec87256_2519_1_186

private theorem ec87256_2519_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_179 (ec87256_2519_1_393 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_179 ec87256_2519_1_17 (ec87256_2519_1_393 p) (ec87256_2519_1_398 p)

private theorem ec87256_2519_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_175 (ec87256_2519_1_392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_175 (ec87256_2519_1_158 p) (ec87256_2519_1_392 p) (ec87256_2519_1_415 p)

private theorem ec87256_2519_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_86 p) ec87256_2519_1_202 → @Eq Real (ec87256_2519_1_158 p) (ec87256_2519_1_86 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_267 ec87256_2519_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_401 p (ec87256_2519_1_158 p) (ec87256_2519_1_86 p) ec87256_2519_1_267 ec87256_2519_1_202 (ec87256_2519_1_399 p ec87256_2519_1_175 (ec87256_2519_1_158 p) (ec87256_2519_1_392 p) (ec87256_2519_1_415 p))

private theorem ec87256_2519_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_172 (ec87256_2519_1_389 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_172 (ec87256_2519_1_65 p) (ec87256_2519_1_389 p) (ec87256_2519_1_416 p)

private theorem ec87256_2519_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_172 (ec87256_2519_1_65 p) (ec87256_2519_1_389 p) (ec87256_2519_1_416 p)

private theorem ec87256_2519_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_65 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_172 (ec87256_2519_1_65 p) (ec87256_2519_1_389 p) (ec87256_2519_1_416 p)

private theorem ec87256_2519_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_88 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_169 (ec87256_2519_1_88 p) (ec87256_2519_1_388 p) (ec87256_2519_1_418 p)

private theorem ec87256_2519_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_169 (ec87256_2519_1_388 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_169 (ec87256_2519_1_88 p) (ec87256_2519_1_388 p) (ec87256_2519_1_418 p)

private theorem ec87256_2519_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_88 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_169 (ec87256_2519_1_88 p) (ec87256_2519_1_388 p) (ec87256_2519_1_418 p)

private theorem ec87256_2519_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_65 p)) ec87256_2519_1_264 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_88 p) (ec87256_2519_1_65 p))) (Nat.add ec87256_2519_1_260 ec87256_2519_1_264) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_400 p (ec87256_2519_1_88 p) (ec87256_2519_1_65 p) ec87256_2519_1_260 ec87256_2519_1_264 (ec87256_2519_1_423 p)

private theorem ec87256_2519_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_168 (ec87256_2519_1_136 p) (ec87256_2519_1_386 p) (ec87256_2519_1_422 p)

private theorem ec87256_2519_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_168 (ec87256_2519_1_136 p) (ec87256_2519_1_386 p) (ec87256_2519_1_422 p)

private theorem ec87256_2519_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_168 (ec87256_2519_1_386 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_168 (ec87256_2519_1_136 p) (ec87256_2519_1_386 p) (ec87256_2519_1_422 p)

private theorem ec87256_2519_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_136 p))) (Nat.mul (nat_lit 65536) ec87256_2519_1_259) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_136 p) ec87256_2519_1_259 (nat_lit 65536) (ec87256_2519_1_426 p)

private theorem ec87256_2519_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_166 (ec87256_2519_1_113 p) (ec87256_2519_1_385 p) (ec87256_2519_1_427 p)

private theorem ec87256_2519_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_166 (ec87256_2519_1_385 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_166 (ec87256_2519_1_113 p) (ec87256_2519_1_385 p) (ec87256_2519_1_427 p)

private theorem ec87256_2519_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_166 (ec87256_2519_1_113 p) (ec87256_2519_1_385 p) (ec87256_2519_1_427 p)

private theorem ec87256_2519_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_132 p) ec87256_2519_1_51) ec87256_2519_1_286 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_132 p) ec87256_2519_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_261 ec87256_2519_1_286) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_408 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_132 p) ec87256_2519_1_51) ec87256_2519_1_261 ec87256_2519_1_286 (ec87256_2519_1_428 p)

private theorem ec87256_2519_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_42 p)) ec87256_2519_1_255 → @Eq Real (ec87256_2519_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_253 ec87256_2519_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_401 p (ec87256_2519_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_42 p)) ec87256_2519_1_253 ec87256_2519_1_255 (ec87256_2519_1_431 p)

private theorem ec87256_2519_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_165 (ec87256_2519_1_42 p) (ec87256_2519_1_384 p) (ec87256_2519_1_430 p)

private theorem ec87256_2519_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_165 (ec87256_2519_1_42 p) (ec87256_2519_1_384 p) (ec87256_2519_1_430 p)

private theorem ec87256_2519_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_165 (ec87256_2519_1_384 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_165 (ec87256_2519_1_42 p) (ec87256_2519_1_384 p) (ec87256_2519_1_430 p)

private theorem ec87256_2519_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_42 p))) ec87256_2519_1_250 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec87256_2519_1_397 p) (ec87256_2519_1_42 p) ec87256_2519_1_250 (ec87256_2519_1_435 p)

private theorem ec87256_2519_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_2519_1_42 p))) (Nat.mul (nat_lit 10000) ec87256_2519_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_42 p) ec87256_2519_1_252 (nat_lit 10000) (ec87256_2519_1_434 p)

private theorem ec87256_2519_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_42 p)) (Nat.mul (nat_lit 3) ec87256_2519_1_250) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_405 p (ec87256_2519_1_42 p) ec87256_2519_1_250 (nat_lit 3) (ec87256_2519_1_435 p)

private theorem ec87256_2519_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_162 (ec87256_2519_1_111 p) (ec87256_2519_1_383 p) (ec87256_2519_1_436 p)

private theorem ec87256_2519_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_162 (ec87256_2519_1_111 p) (ec87256_2519_1_383 p) (ec87256_2519_1_436 p)

private theorem ec87256_2519_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_162 (ec87256_2519_1_383 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_162 (ec87256_2519_1_111 p) (ec87256_2519_1_383 p) (ec87256_2519_1_436 p)

private theorem ec87256_2519_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_65 p) ec87256_2519_1_263 → @Eq Real (ec87256_2519_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_250 ec87256_2519_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_42 p)) (ec87256_2519_1_65 p) ec87256_2519_1_250 ec87256_2519_1_263 (ec87256_2519_1_437 p)

private theorem ec87256_2519_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_111 p) ec87256_2519_1_247 → @Eq Real (ec87256_2519_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_2519_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_254 ec87256_2519_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_2519_1_42 p)) (ec87256_2519_1_111 p) ec87256_2519_1_254 ec87256_2519_1_247 (ec87256_2519_1_438 p)

private theorem ec87256_2519_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_88 p) (ec87256_2519_1_65 p))) (Nat.add ec87256_2519_1_260 ec87256_2519_1_264) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_424 p (ec87256_2519_1_420 p)

private theorem ec87256_2519_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_111 p))) (Nat.mul (nat_lit 65536) ec87256_2519_1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_111 p) ec87256_2519_1_249 (nat_lit 65536) (ec87256_2519_1_440 p)

private theorem ec87256_2519_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_160 (ec87256_2519_1_382 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_160 (ec87256_2519_1_39 p) (ec87256_2519_1_382 p) (ec87256_2519_1_442 p)

private theorem ec87256_2519_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_160 (ec87256_2519_1_39 p) (ec87256_2519_1_382 p) (ec87256_2519_1_442 p)

private theorem ec87256_2519_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_39 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_160 (ec87256_2519_1_39 p) (ec87256_2519_1_382 p) (ec87256_2519_1_442 p)

private theorem ec87256_2519_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_99 p) ec87256_2519_1_51) ec87256_2519_1_282 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_99 p) ec87256_2519_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_251 ec87256_2519_1_282) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_408 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_99 p) ec87256_2519_1_51) ec87256_2519_1_251 ec87256_2519_1_282 (ec87256_2519_1_446 p)

private theorem ec87256_2519_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_136 p) ec87256_2519_1_258 → @Eq Real (ec87256_2519_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_88 p) (ec87256_2519_1_65 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_333 ec87256_2519_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_88 p) (ec87256_2519_1_65 p)) (ec87256_2519_1_136 p) ec87256_2519_1_333 ec87256_2519_1_258 (ec87256_2519_1_445 p)

private theorem ec87256_2519_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_2519_1_39 p))) (Nat.mul (nat_lit 300) ec87256_2519_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_39 p) ec87256_2519_1_245 (nat_lit 300) (ec87256_2519_1_449 p)

private theorem ec87256_2519_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_156 (ec87256_2519_1_380 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_156 (ec87256_2519_1_114 p) (ec87256_2519_1_380 p) (ec87256_2519_1_447 p)

private theorem ec87256_2519_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_156 (ec87256_2519_1_114 p) (ec87256_2519_1_380 p) (ec87256_2519_1_447 p)

private theorem ec87256_2519_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_156 (ec87256_2519_1_114 p) (ec87256_2519_1_380 p) (ec87256_2519_1_447 p)

private theorem ec87256_2519_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_114 p) ec87256_2519_1_242 → @Eq Real (ec87256_2519_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_2519_1_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_248 ec87256_2519_1_242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_2519_1_39 p)) (ec87256_2519_1_114 p) ec87256_2519_1_248 ec87256_2519_1_242 (ec87256_2519_1_452 p)

private theorem ec87256_2519_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_114 p))) (Nat.mul (nat_lit 65536) ec87256_2519_1_243) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_114 p) ec87256_2519_1_243 (nat_lit 65536) (ec87256_2519_1_455 p)

private theorem ec87256_2519_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_154 (ec87256_2519_1_161 p) (ec87256_2519_1_377 p) (ec87256_2519_1_453 p)

private theorem ec87256_2519_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_161 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_154 (ec87256_2519_1_161 p) (ec87256_2519_1_377 p) (ec87256_2519_1_453 p)

private theorem ec87256_2519_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_154 (ec87256_2519_1_377 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_154 (ec87256_2519_1_161 p) (ec87256_2519_1_377 p) (ec87256_2519_1_453 p)

private theorem ec87256_2519_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_100 p) ec87256_2519_1_51) ec87256_2519_1_278 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_100 p) ec87256_2519_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_244 ec87256_2519_1_278) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_408 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_100 p) ec87256_2519_1_51) ec87256_2519_1_244 ec87256_2519_1_278 (ec87256_2519_1_457 p)

private theorem ec87256_2519_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_158 p) ec87256_2519_1_265 → @Eq Real (ec87256_2519_1_161 p) (ec87256_2519_1_158 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_240 ec87256_2519_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_401 p (ec87256_2519_1_161 p) (ec87256_2519_1_158 p) ec87256_2519_1_240 ec87256_2519_1_265 (ec87256_2519_1_459 p)

private theorem ec87256_2519_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_151 (ec87256_2519_1_376 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_151 (ec87256_2519_1_47 p) (ec87256_2519_1_376 p) (ec87256_2519_1_460 p)

private theorem ec87256_2519_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_151 (ec87256_2519_1_47 p) (ec87256_2519_1_376 p) (ec87256_2519_1_460 p)

private theorem ec87256_2519_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_47 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_151 (ec87256_2519_1_47 p) (ec87256_2519_1_376 p) (ec87256_2519_1_460 p)

private theorem ec87256_2519_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_112 p) ec87256_2519_1_205 → @Eq Real (ec87256_2519_1_47 p) (ec87256_2519_1_112 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_239 ec87256_2519_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_401 p (ec87256_2519_1_47 p) (ec87256_2519_1_112 p) ec87256_2519_1_239 ec87256_2519_1_205 (ec87256_2519_1_465 p)

private theorem ec87256_2519_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_250 ec87256_2519_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_443 p (ec87256_2519_1_419 p)

private theorem ec87256_2519_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_250 ec87256_2519_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_467 p (ec87256_2519_1_48 p).1

private theorem ec87256_2519_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_161 p) ec87256_2519_1_241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_47 p) (ec87256_2519_1_161 p)) (Nat.add ec87256_2519_1_238 ec87256_2519_1_241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_409 p (ec87256_2519_1_47 p) (ec87256_2519_1_161 p) ec87256_2519_1_238 ec87256_2519_1_241 (ec87256_2519_1_464 p)

private theorem ec87256_2519_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_146 (ec87256_2519_1_371 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_146 (ec87256_2519_1_173 p) (ec87256_2519_1_371 p) (ec87256_2519_1_463 p)

private theorem ec87256_2519_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_146 (ec87256_2519_1_173 p) (ec87256_2519_1_371 p) (ec87256_2519_1_463 p)

private theorem ec87256_2519_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_146 (ec87256_2519_1_173 p) (ec87256_2519_1_371 p) (ec87256_2519_1_463 p)

private theorem ec87256_2519_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679)) ec87256_2519_1_331) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_331 Bool.false (nat_lit 327679) (ec87256_2519_1_468 p)

private theorem ec87256_2519_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_47 p) (ec87256_2519_1_161 p)) ec87256_2519_1_318 → @Eq Real (ec87256_2519_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_47 p) (ec87256_2519_1_161 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_236 ec87256_2519_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_401 p (ec87256_2519_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_47 p) (ec87256_2519_1_161 p)) ec87256_2519_1_236 ec87256_2519_1_318 (ec87256_2519_1_471 p)

private theorem ec87256_2519_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_139 (ec87256_2519_1_132 p) (ec87256_2519_1_369 p) (ec87256_2519_1_470 p)

private theorem ec87256_2519_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_139 (ec87256_2519_1_369 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_139 (ec87256_2519_1_132 p) (ec87256_2519_1_369 p) (ec87256_2519_1_470 p)

private theorem ec87256_2519_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_139 (ec87256_2519_1_132 p) (ec87256_2519_1_369 p) (ec87256_2519_1_470 p)

private theorem ec87256_2519_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_332 ec87256_2519_1_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_332 ec87256_2519_1_316 Bool.false Bool.false (ec87256_2519_1_473 p)

private theorem ec87256_2519_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_51 ec87256_2519_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_132 p) ec87256_2519_1_51) (Nat.add ec87256_2519_1_235 ec87256_2519_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_409 p (ec87256_2519_1_132 p) ec87256_2519_1_51 ec87256_2519_1_235 ec87256_2519_1_185 (ec87256_2519_1_477 p)

private theorem ec87256_2519_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_137 p) ec87256_2519_1_230 → @Eq Real (ec87256_2519_1_137 p) (ec87256_2519_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_232 ec87256_2519_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (ec87256_2519_1_132 p) (ec87256_2519_1_137 p) ec87256_2519_1_232 ec87256_2519_1_230 (ec87256_2519_1_475 p)

private theorem ec87256_2519_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_135 (ec87256_2519_1_367 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_135 (ec87256_2519_1_137 p) (ec87256_2519_1_367 p) (ec87256_2519_1_476 p)

private theorem ec87256_2519_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_135 (ec87256_2519_1_137 p) (ec87256_2519_1_367 p) (ec87256_2519_1_476 p)

private theorem ec87256_2519_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_135 (ec87256_2519_1_137 p) (ec87256_2519_1_367 p) (ec87256_2519_1_476 p)

private theorem ec87256_2519_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_161 p) (ec87256_2519_1_158 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_240 ec87256_2519_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_462 p (ec87256_2519_1_395 p ec87256_2519_1_175 (ec87256_2519_1_158 p) (ec87256_2519_1_392 p) (ec87256_2519_1_415 p))

private theorem ec87256_2519_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_240 ec87256_2519_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_484 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2519_1_155 p)).2

private theorem ec87256_2519_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_173 p) ec87256_2519_1_237 → @LT.lt Real Real.instLT (ec87256_2519_1_137 p) (ec87256_2519_1_173 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_231 ec87256_2519_1_237) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_408 p (ec87256_2519_1_137 p) (ec87256_2519_1_173 p) ec87256_2519_1_231 ec87256_2519_1_237 (ec87256_2519_1_482 p)

private theorem ec87256_2519_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_20 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_129 (ec87256_2519_1_20 p) (ec87256_2519_1_366 p) (ec87256_2519_1_481 p)

private theorem ec87256_2519_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_129 (ec87256_2519_1_20 p) (ec87256_2519_1_366 p) (ec87256_2519_1_481 p)

private theorem ec87256_2519_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_129 (ec87256_2519_1_366 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_129 (ec87256_2519_1_20 p) (ec87256_2519_1_366 p) (ec87256_2519_1_481 p)

private theorem ec87256_2519_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14)) ec87256_2519_1_324) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_324 Bool.false (nat_lit 14) (ec87256_2519_1_485 p)

private theorem ec87256_2519_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_253 ec87256_2519_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_433 p (ec87256_2519_1_439 p)

private theorem ec87256_2519_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_253 ec87256_2519_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_491 p (ec87256_2519_1_43 p ec87256_2519_1_30 ((by decide +kernel))).2.2.1

private theorem ec87256_2519_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_88 p) (ec87256_2519_1_65 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_333 ec87256_2519_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_451 p (ec87256_2519_1_425 p)

private theorem ec87256_2519_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_17) ec87256_2519_1_269 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_20 p) ec87256_2519_1_17)) (Nat.add ec87256_2519_1_229 ec87256_2519_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_400 p (ec87256_2519_1_20 p) ec87256_2519_1_17 ec87256_2519_1_229 ec87256_2519_1_269 (ec87256_2519_1_488 p)

private theorem ec87256_2519_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_19 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_127 (ec87256_2519_1_19 p) (ec87256_2519_1_363 p) (ec87256_2519_1_489 p)

private theorem ec87256_2519_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_127 (ec87256_2519_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_127 (ec87256_2519_1_19 p) (ec87256_2519_1_363 p) (ec87256_2519_1_489 p)

private theorem ec87256_2519_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_19 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_127 (ec87256_2519_1_19 p) (ec87256_2519_1_363 p) (ec87256_2519_1_489 p)

private theorem ec87256_2519_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_333 ec87256_2519_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_493 p ((ec87256_2519_1_125 p).2.2.2.2.2.2.1 ((ec87256_2519_1_120 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) ec87256_2519_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_81 p) (nat_lit 0) ec87256_2519_1_41 (ec87256_2519_1_147 p) (ec87256_2519_1_280 p) (nat_lit 0) ((by decide +kernel)) (ec87256_2519_1_195 p Bool.true Bool.false (ec87256_2519_1_164 p Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2519_1_145 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) (nat_lit 0) ec87256_2519_1_57 (ec87256_2519_1_149 p) (ec87256_2519_1_233 p) (ec87256_2519_1_257 p))) (ec87256_2519_1_360 p))) ((ec87256_2519_1_50 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_107 p) (ec87256_2519_1_26 p) (ec87256_2519_1_109 p) (ec87256_2519_1_5 p)))))

private theorem ec87256_2519_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14)) ec87256_2519_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_327 Bool.false (nat_lit 14) (ec87256_2519_1_492 p)

private theorem ec87256_2519_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_2519_1_19 p))) (Nat.mul (nat_lit 1000) ec87256_2519_1_226) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_19 p) ec87256_2519_1_226 (nat_lit 1000) (ec87256_2519_1_495 p)

private theorem ec87256_2519_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_121 (ec87256_2519_1_98 p) (ec87256_2519_1_359 p) (ec87256_2519_1_496 p)

private theorem ec87256_2519_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_121 (ec87256_2519_1_359 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_121 (ec87256_2519_1_98 p) (ec87256_2519_1_359 p) (ec87256_2519_1_496 p)

private theorem ec87256_2519_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_98 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_121 (ec87256_2519_1_98 p) (ec87256_2519_1_359 p) (ec87256_2519_1_496 p)

private theorem ec87256_2519_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679)) ec87256_2519_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_351 Bool.false (nat_lit 327679) (ec87256_2519_1_498 p)

private theorem ec87256_2519_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_330 ec87256_2519_1_329) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_330 ec87256_2519_1_329 Bool.false Bool.false (ec87256_2519_1_499 p)

private theorem ec87256_2519_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_98 p) ec87256_2519_1_224 → @Eq Real (ec87256_2519_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_2519_1_19 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_227 ec87256_2519_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_2519_1_19 p)) (ec87256_2519_1_98 p) ec87256_2519_1_227 ec87256_2519_1_224 (ec87256_2519_1_500 p)

private theorem ec87256_2519_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_20 p) ec87256_2519_1_228 → @Eq Real (ec87256_2519_1_20 p) (ec87256_2519_1_98 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_223 ec87256_2519_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (ec87256_2519_1_98 p) (ec87256_2519_1_20 p) ec87256_2519_1_223 ec87256_2519_1_228 (ec87256_2519_1_503 p)

private theorem ec87256_2519_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_116 (ec87256_2519_1_99 p) (ec87256_2519_1_354 p) (ec87256_2519_1_502 p)

private theorem ec87256_2519_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_116 (ec87256_2519_1_99 p) (ec87256_2519_1_354 p) (ec87256_2519_1_502 p)

private theorem ec87256_2519_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_116 (ec87256_2519_1_354 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_116 (ec87256_2519_1_99 p) (ec87256_2519_1_354 p) (ec87256_2519_1_502 p)

private theorem ec87256_2519_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_20 p) ec87256_2519_1_17)) (Nat.add ec87256_2519_1_229 ec87256_2519_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_494 p (ec87256_2519_1_399 p ec87256_2519_1_179 ec87256_2519_1_17 (ec87256_2519_1_393 p) (ec87256_2519_1_398 p))

private theorem ec87256_2519_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_2519_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_254 ec87256_2519_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_444 p (ec87256_2519_1_441 p)

private theorem ec87256_2519_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_254 ec87256_2519_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_512 p (ec87256_2519_1_43 p ec87256_2519_1_24 ((by decide +kernel))).2.2.1

private theorem ec87256_2519_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_348 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_353 ec87256_2519_1_348) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_353 ec87256_2519_1_348 Bool.false Bool.false (ec87256_2519_1_504 p)

private theorem ec87256_2519_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_51 ec87256_2519_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_99 p) ec87256_2519_1_51) (Nat.add ec87256_2519_1_222 ec87256_2519_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_409 p (ec87256_2519_1_99 p) ec87256_2519_1_51 ec87256_2519_1_222 ec87256_2519_1_185 (ec87256_2519_1_508 p)

private theorem ec87256_2519_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_117 p) ec87256_2519_1_220 → @Eq Real (ec87256_2519_1_117 p) (ec87256_2519_1_99 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_221 ec87256_2519_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (ec87256_2519_1_99 p) (ec87256_2519_1_117 p) ec87256_2519_1_221 ec87256_2519_1_220 (ec87256_2519_1_509 p)

private theorem ec87256_2519_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_105 (ec87256_2519_1_117 p) (ec87256_2519_1_342 p) (ec87256_2519_1_510 p)

private theorem ec87256_2519_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_105 (ec87256_2519_1_117 p) (ec87256_2519_1_342 p) (ec87256_2519_1_510 p)

private theorem ec87256_2519_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_105 (ec87256_2519_1_342 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_105 (ec87256_2519_1_117 p) (ec87256_2519_1_342 p) (ec87256_2519_1_510 p)

private theorem ec87256_2519_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_88 p) ec87256_2519_1_262 → @Eq Real (ec87256_2519_1_88 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_20 p) ec87256_2519_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_320 ec87256_2519_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_20 p) ec87256_2519_1_17) (ec87256_2519_1_88 p) ec87256_2519_1_320 ec87256_2519_1_262 (ec87256_2519_1_511 p)

private theorem ec87256_2519_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 21474836479999)) ec87256_2519_1_323) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_323 Bool.false (nat_lit 21474836479999) (ec87256_2519_1_513 p)

private theorem ec87256_2519_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_19 p) ec87256_2519_1_225 → @LE.le Real Real.instLE (ec87256_2519_1_117 p) (ec87256_2519_1_19 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_219 ec87256_2519_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_403 p (ec87256_2519_1_117 p) (ec87256_2519_1_19 p) ec87256_2519_1_219 ec87256_2519_1_225 (ec87256_2519_1_517 p)

private theorem ec87256_2519_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_96 (ec87256_2519_1_336 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_96 (ec87256_2519_1_100 p) (ec87256_2519_1_336 p) (ec87256_2519_1_519 p)

private theorem ec87256_2519_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_100 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_96 (ec87256_2519_1_100 p) (ec87256_2519_1_336 p) (ec87256_2519_1_519 p)

private theorem ec87256_2519_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_100 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_96 (ec87256_2519_1_100 p) (ec87256_2519_1_336 p) (ec87256_2519_1_519 p)

private theorem ec87256_2519_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_51 ec87256_2519_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_100 p) ec87256_2519_1_51) (Nat.add ec87256_2519_1_217 ec87256_2519_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_409 p (ec87256_2519_1_100 p) ec87256_2519_1_51 ec87256_2519_1_217 ec87256_2519_1_185 (ec87256_2519_1_525 p)

private theorem ec87256_2519_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_118 p) ec87256_2519_1_214 → @Eq Real (ec87256_2519_1_118 p) (ec87256_2519_1_100 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_218 ec87256_2519_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (ec87256_2519_1_100 p) (ec87256_2519_1_118 p) ec87256_2519_1_218 ec87256_2519_1_214 (ec87256_2519_1_524 p)

private theorem ec87256_2519_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_94 (ec87256_2519_1_118 p) (ec87256_2519_1_322 p) (ec87256_2519_1_523 p)

private theorem ec87256_2519_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_94 (ec87256_2519_1_118 p) (ec87256_2519_1_322 p) (ec87256_2519_1_523 p)

private theorem ec87256_2519_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_94 (ec87256_2519_1_322 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_94 (ec87256_2519_1_118 p) (ec87256_2519_1_322 p) (ec87256_2519_1_523 p)

private theorem ec87256_2519_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_80 (ec87256_2519_1_313 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_80 ec87256_2519_1_18 (ec87256_2519_1_313 p) (ec87256_2519_1_530 p)

private theorem ec87256_2519_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_80 ec87256_2519_1_18 (ec87256_2519_1_313 p) (ec87256_2519_1_530 p)

private theorem ec87256_2519_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_80 ec87256_2519_1_18 (ec87256_2519_1_313 p) (ec87256_2519_1_530 p)

private theorem ec87256_2519_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_42 p) ec87256_2519_1_250 → @LE.le Real Real.instLE (ec87256_2519_1_118 p) (ec87256_2519_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_215 ec87256_2519_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_403 p (ec87256_2519_1_118 p) (ec87256_2519_1_42 p) ec87256_2519_1_215 ec87256_2519_1_250 (ec87256_2519_1_529 p)

private theorem ec87256_2519_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2519_1_18)) (Nat.mul (nat_lit 10) ec87256_2519_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p ec87256_2519_1_18 ec87256_2519_1_212 (nat_lit 10) (ec87256_2519_1_533 p)

private theorem ec87256_2519_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_18) (Nat.mul (nat_lit 256) ec87256_2519_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_405 p ec87256_2519_1_18 ec87256_2519_1_211 (nat_lit 256) (ec87256_2519_1_532 p)

private theorem ec87256_2519_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_77 (ec87256_2519_1_293 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_77 ec87256_2519_1_14 (ec87256_2519_1_293 p) (ec87256_2519_1_531 p)

private theorem ec87256_2519_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_77 ec87256_2519_1_14 (ec87256_2519_1_293 p) (ec87256_2519_1_531 p)

private theorem ec87256_2519_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_77 ec87256_2519_1_14 (ec87256_2519_1_293 p) (ec87256_2519_1_531 p)

private theorem ec87256_2519_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_14 ec87256_2519_1_210 → @Eq Real ec87256_2519_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2519_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_213 ec87256_2519_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2519_1_18) ec87256_2519_1_14 ec87256_2519_1_213 ec87256_2519_1_210 (ec87256_2519_1_535 p)

private theorem ec87256_2519_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_2519_1_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_248 ec87256_2519_1_242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_456 p (ec87256_2519_1_454 p)

private theorem ec87256_2519_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_248 ec87256_2519_1_242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_541 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_2519_1_32 p) ec87256_2519_1_31 ((by decide +kernel))).2.2.1

private theorem ec87256_2519_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_74 (ec87256_2519_1_283 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_74 ec87256_2519_1_13 (ec87256_2519_1_283 p) (ec87256_2519_1_537 p)

private theorem ec87256_2519_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_74 ec87256_2519_1_13 (ec87256_2519_1_283 p) (ec87256_2519_1_537 p)

private theorem ec87256_2519_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_74 ec87256_2519_1_13 (ec87256_2519_1_283 p) (ec87256_2519_1_537 p)

private theorem ec87256_2519_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_69 (ec87256_2519_1_112 p) (ec87256_2519_1_266 p) (ec87256_2519_1_543 p)

private theorem ec87256_2519_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_69 (ec87256_2519_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_69 (ec87256_2519_1_112 p) (ec87256_2519_1_266 p) (ec87256_2519_1_543 p)

private theorem ec87256_2519_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_69 (ec87256_2519_1_112 p) (ec87256_2519_1_266 p) (ec87256_2519_1_543 p)

private theorem ec87256_2519_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_150 ec87256_2519_1_203 → @Eq Real ec87256_2519_1_150 ec87256_2519_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_208 ec87256_2519_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p ec87256_2519_1_13 ec87256_2519_1_150 ec87256_2519_1_208 ec87256_2519_1_203 (ec87256_2519_1_544 p)

private theorem ec87256_2519_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14073748835511322214399)) ec87256_2519_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_319 Bool.false (nat_lit 14073748835511322214399) (ec87256_2519_1_542 p)

private theorem ec87256_2519_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_63 (ec87256_2519_1_204 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_63 ec87256_2519_1_150 (ec87256_2519_1_204 p) (ec87256_2519_1_547 p)

private theorem ec87256_2519_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_63 ec87256_2519_1_150 (ec87256_2519_1_204 p) (ec87256_2519_1_547 p)

private theorem ec87256_2519_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_63 ec87256_2519_1_150 (ec87256_2519_1_204 p) (ec87256_2519_1_547 p)

private theorem ec87256_2519_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_113 p) ec87256_2519_1_256 → @Eq Real (ec87256_2519_1_112 p) (ec87256_2519_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_206 ec87256_2519_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_401 p (ec87256_2519_1_112 p) (ec87256_2519_1_113 p) ec87256_2519_1_206 ec87256_2519_1_256 (ec87256_2519_1_546 p)

private theorem ec87256_2519_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_321 ec87256_2519_1_326) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_321 ec87256_2519_1_326 Bool.false Bool.false (ec87256_2519_1_550 p)

private theorem ec87256_2519_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_88 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_20 p) ec87256_2519_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_320 ec87256_2519_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_520 p (ec87256_2519_1_421 p)

private theorem ec87256_2519_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (ec87256_2519_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_49 (ec87256_2519_1_79 p) ec87256_2519_1_163 (ec87256_2519_1_551 p)

private theorem ec87256_2519_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2519_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_49 (ec87256_2519_1_79 p) ec87256_2519_1_163 (ec87256_2519_1_551 p)

private theorem ec87256_2519_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_49 ec87256_2519_1_163 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_49 (ec87256_2519_1_79 p) ec87256_2519_1_163 (ec87256_2519_1_551 p)

private theorem ec87256_2519_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_320 ec87256_2519_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_556 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec87256_2519_1_81 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 3) (nat_lit 1) (ec87256_2519_1_78 p) ((by decide +kernel))).1 (ec87256_2519_1_257 p))

private theorem ec87256_2519_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_39 p) ec87256_2519_1_246 → @LE.le Real Real.instLE ec87256_2519_1_150 (ec87256_2519_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_200 ec87256_2519_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_403 p ec87256_2519_1_150 (ec87256_2519_1_39 p) ec87256_2519_1_200 ec87256_2519_1_246 (ec87256_2519_1_552 p)

private theorem ec87256_2519_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_28 ec87256_2519_1_16 ec87256_2519_1_148 (ec87256_2519_1_559 p)

private theorem ec87256_2519_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_28 ec87256_2519_1_16 ec87256_2519_1_148 (ec87256_2519_1_559 p)

private theorem ec87256_2519_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_28 ec87256_2519_1_148 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_28 ec87256_2519_1_16 ec87256_2519_1_148 (ec87256_2519_1_559 p)

private theorem ec87256_2519_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2519_1_79 p)) (Nat.mul (nat_lit 2) ec87256_2519_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_405 p (ec87256_2519_1_79 p) ec87256_2519_1_198 (nat_lit 2) (ec87256_2519_1_557 p)

private theorem ec87256_2519_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_79 p))) (Nat.mul (nat_lit 3) ec87256_2519_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p (ec87256_2519_1_79 p) ec87256_2519_1_197 (nat_lit 3) (ec87256_2519_1_558 p)

private theorem ec87256_2519_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679)) ec87256_2519_1_346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_346 Bool.false (nat_lit 327679) (ec87256_2519_1_560 p)

private theorem ec87256_2519_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_47 p) (ec87256_2519_1_161 p)) (Nat.add ec87256_2519_1_238 ec87256_2519_1_241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_469 p (ec87256_2519_1_458 p)

private theorem ec87256_2519_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 ec87256_2519_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p ec87256_2519_1_2 ec87256_2519_1_97 ec87256_2519_1_68 (ec87256_2519_1_564 p)

private theorem ec87256_2519_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) ec87256_2519_1_2 ec87256_2519_1_68 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_396 p ec87256_2519_1_2 ec87256_2519_1_97 ec87256_2519_1_68 (ec87256_2519_1_564 p)

private theorem ec87256_2519_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 ec87256_2519_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p ec87256_2519_1_2 ec87256_2519_1_97 ec87256_2519_1_68 (ec87256_2519_1_564 p)

private theorem ec87256_2519_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2519_1_16)) (Nat.mul (nat_lit 10) ec87256_2519_1_194) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p ec87256_2519_1_16 ec87256_2519_1_194 (nat_lit 10) (ec87256_2519_1_562 p)

private theorem ec87256_2519_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (ec87256_2519_1_132 p) ec87256_2519_1_235 → @Eq Real (ec87256_2519_1_132 p) (ec87256_2519_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_201 ec87256_2519_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (ec87256_2519_1_87 p) (ec87256_2519_1_132 p) ec87256_2519_1_201 ec87256_2519_1_235 (ec87256_2519_1_566 p)

private theorem ec87256_2519_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_399 p (nat_lit 1) ec87256_2519_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1353049336013822579121605104)) (ec87256_2519_1_570 p)

private theorem ec87256_2519_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)) ec87256_2519_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_395 p (nat_lit 1) ec87256_2519_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1353049336013822579121605104)) (ec87256_2519_1_570 p)

private theorem ec87256_2519_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) ec87256_2519_1_97)) (Nat.mul (nat_lit 405) ec87256_2519_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_411 p (nat_lit 405) (ec87256_2519_1_569 p)

private theorem ec87256_2519_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2519_1_97) (Nat.mul (nat_lit 100) ec87256_2519_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_405 p ec87256_2519_1_97 ec87256_2519_1_187 (nat_lit 100) (ec87256_2519_1_571 p)

private theorem ec87256_2519_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_2519_1_97)) (Nat.mul (nat_lit 594) ec87256_2519_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_411 p (nat_lit 594) (ec87256_2519_1_569 p)

private theorem ec87256_2519_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_16 ec87256_2519_1_193 → @Eq Real ec87256_2519_1_16 ec87256_2519_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_186 ec87256_2519_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p ec87256_2519_1_97 ec87256_2519_1_16 ec87256_2519_1_186 ec87256_2519_1_193 (ec87256_2519_1_569 p)

private theorem ec87256_2519_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2519_1_14) ec87256_2519_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2519_1_38 ec87256_2519_1_14)) (Nat.add ec87256_2519_1_199 ec87256_2519_1_209) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_400 p ec87256_2519_1_38 ec87256_2519_1_14 ec87256_2519_1_199 ec87256_2519_1_209 (ec87256_2519_1_572 p)

private theorem ec87256_2519_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_2519_1_34) (Nat.mul (nat_lit 1048576) ec87256_2519_1_184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_405 p ec87256_2519_1_34 ec87256_2519_1_184 (nat_lit 1048576) (ec87256_2519_1_575 p)

private theorem ec87256_2519_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_2519_1_34)) (Nat.mul (nat_lit 69) ec87256_2519_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_407 p ec87256_2519_1_34 ec87256_2519_1_183 (nat_lit 69) (ec87256_2519_1_574 p)

private theorem ec87256_2519_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_18) ec87256_2519_1_216 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_191 ec87256_2519_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_403 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_18) ec87256_2519_1_191 ec87256_2519_1_216 (ec87256_2519_1_578 p)

private theorem ec87256_2519_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_17) ec87256_2519_1_270 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_192 ec87256_2519_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_403 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_17) ec87256_2519_1_192 ec87256_2519_1_270 (ec87256_2519_1_576 p)

private theorem ec87256_2519_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2519_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add (nat_lit 0) ec87256_2519_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_408 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2519_1_34 (nat_lit 0) ec87256_2519_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_2519_1_397 p)) (ec87256_2519_1_575 p)

private theorem ec87256_2519_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add (nat_lit 0) ec87256_2519_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_585 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec87256_2519_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2519_1_97) ec87256_2519_1_190 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_2519_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2519_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_188 ec87256_2519_1_190) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_408 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_2519_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2519_1_97) ec87256_2519_1_188 ec87256_2519_1_190 (ec87256_2519_1_582 p)

private theorem ec87256_2519_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 96504355471734203628804415)) ec87256_2519_1_189) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_189 Bool.true (nat_lit 96504355471734203628804415) (ec87256_2519_1_586 p)

private theorem ec87256_2519_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_158 p) (ec87256_2519_1_86 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_267 ec87256_2519_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_417 p (ec87256_2519_1_565 p)

private theorem ec87256_2519_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_267 ec87256_2519_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_589 p (ec87256_2519_1_56 p (ec87256_2519_1_122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.ABC.Effective.Params.H p)) (ec87256_2519_1_158 p) (ec87256_2519_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec87256_2519_1_76 p (ec87256_2519_1_122 p)) (ec87256_2519_1_158 p) (ec87256_2519_1_171 p) (ec87256_2519_1_59 p (ec87256_2519_1_122 p) (ec87256_2519_1_95 p) (ec87256_2519_1_153 p) (ec87256_2519_1_171 p) (ec87256_2519_1_58 p) (ec87256_2519_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec87256_2519_1_53 p) ec87256_2519_1_34 (ec87256_2519_1_153 p) (ec87256_2519_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec87256_2519_1_153 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec87256_2519_1_122 p) (ec87256_2519_1_53 p) (ec87256_2519_1_153 p) (ec87256_2519_1_95 p) (ec87256_2519_1_171 p) (ec87256_2519_1_124 p) (ec87256_2519_1_58 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec87256_2519_1_53 p) (ec87256_2519_1_153 p) ec87256_2519_1_34 (ec87256_2519_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec87256_2519_1_153 p))))) (ec87256_2519_1_64 p (nat_lit 2) (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_79 p) (ec87256_2519_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec87256_2519_1_122 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec87256_2519_1_90 (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2)))))

private theorem ec87256_2519_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_192 ec87256_2519_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_584 p (ec87256_2519_1_405 p ec87256_2519_1_17 ec87256_2519_1_268 (nat_lit 256) (ec87256_2519_1_395 p ec87256_2519_1_179 ec87256_2519_1_17 (ec87256_2519_1_393 p) (ec87256_2519_1_398 p)))

private theorem ec87256_2519_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_192 ec87256_2519_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_591 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec87256_2519_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_2519_1_118 p) (ec87256_2519_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_215 ec87256_2519_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_534 p (ec87256_2519_1_435 p)

private theorem ec87256_2519_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_215 ec87256_2519_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_593 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_2519_1_107 p) (ec87256_2519_1_26 p) (ec87256_2519_1_5 p) (ec87256_2519_1_109 p))

private theorem ec87256_2519_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14)) ec87256_2519_1_307) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_307 Bool.false (nat_lit 14) (ec87256_2519_1_590 p)

private theorem ec87256_2519_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec87256_2519_1_137 p) (ec87256_2519_1_173 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_231 ec87256_2519_1_237) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_486 p (ec87256_2519_1_472 p)

private theorem ec87256_2519_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec87256_2519_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_308 Bool.false (nat_lit 1279) (ec87256_2519_1_592 p)

private theorem ec87256_2519_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 214748364799672274)) ec87256_2519_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_310 Bool.false (nat_lit 214748364799672274) (ec87256_2519_1_594 p)

private theorem ec87256_2519_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_314 ec87256_2519_1_279) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_314 ec87256_2519_1_279 Bool.false Bool.false (ec87256_2519_1_595 p)

private theorem ec87256_2519_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_137 p) (ec87256_2519_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_232 ec87256_2519_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_480 p (ec87256_2519_1_483 p)

private theorem ec87256_2519_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_232 ec87256_2519_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_600 p (ec87256_2519_1_131 p).2

private theorem ec87256_2519_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_312 ec87256_2519_1_299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_312 ec87256_2519_1_299 Bool.false Bool.false (ec87256_2519_1_598 p)

private theorem ec87256_2519_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_112 p) (ec87256_2519_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_206 ec87256_2519_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_554 p (ec87256_2519_1_429 p)

private theorem ec87256_2519_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_206 ec87256_2519_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_603 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec87256_2519_1_101 p) (ec87256_2519_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec87256_2519_1_30))

private theorem ec87256_2519_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14)) ec87256_2519_1_309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_309 Bool.false (nat_lit 14) (ec87256_2519_1_601 p)

private theorem ec87256_2519_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14)) ec87256_2519_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_305 Bool.false (nat_lit 14) (ec87256_2519_1_604 p)

private theorem ec87256_2519_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_306 ec87256_2519_1_315) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_306 ec87256_2519_1_315 Bool.false Bool.false (ec87256_2519_1_606 p)

private theorem ec87256_2519_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_330 ec87256_2519_1_329) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_505 p (ec87256_2519_1_490 p)

private theorem ec87256_2519_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_20 p) (ec87256_2519_1_98 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_223 ec87256_2519_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_507 p (ec87256_2519_1_487 p)

private theorem ec87256_2519_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_223 ec87256_2519_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_609 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_93 p) (ec87256_2519_1_21 p))

private theorem ec87256_2519_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec87256_2519_1_150 (ec87256_2519_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_200 ec87256_2519_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_561 p (ec87256_2519_1_448 p)

private theorem ec87256_2519_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679)) ec87256_2519_1_302) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_302 Bool.false (nat_lit 327679) (ec87256_2519_1_610 p)

private theorem ec87256_2519_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_200 ec87256_2519_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_611 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec87256_2519_1_143 (ec87256_2519_1_32 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167 (Nat.add ec87256_2519_1_72 ec87256_2519_1_91) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2519_1_143 (nat_lit 0) (ec87256_2519_1_36 ec87256_2519_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec87256_2519_1_174) (ec87256_2519_1_177 ec87256_2519_1_4 ec87256_2519_1_143 ec87256_2519_1_67 ec87256_2519_1_176) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2519_1_174 ec87256_2519_1_72 ec87256_2519_1_91 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2519_1_174 ec87256_2519_1_60 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2519_1_174 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2519_1_34 (nat_lit 0) ec87256_2519_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec87256_2519_1_174) (ec87256_2519_1_178 (nat_lit 1) ec87256_2519_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_2519_1_287) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_2519_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec87256_2519_1_34) ec87256_2519_1_143 ec87256_2519_1_54 ec87256_2519_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2519_1_174 ec87256_2519_1_34 ec87256_2519_1_45 (nat_lit 10000000000) (ec87256_2519_1_177 (nat_lit 1) ec87256_2519_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_2519_1_287)) (ec87256_2519_1_178 ec87256_2519_1_4 ec87256_2519_1_143 ec87256_2519_1_67 ec87256_2519_1_176) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec87256_2519_1_143 ec87256_2519_1_34 Bool.false (nat_lit 10000000000) (nat_lit 0) ec87256_2519_1_126)))))

private theorem ec87256_2519_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_361 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_364 ec87256_2519_1_361) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_364 ec87256_2519_1_361 Bool.false Bool.false (ec87256_2519_1_608 p)

private theorem ec87256_2519_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 4222124650653396664319999)) ec87256_2519_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_298 Bool.false (nat_lit 4222124650653396664319999) (ec87256_2519_1_613 p)

private theorem ec87256_2519_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_2519_1_19 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_227 ec87256_2519_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_506 p (ec87256_2519_1_501 p)

private theorem ec87256_2519_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_227 ec87256_2519_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_616 p (ec87256_2519_1_73 p).2.1

private theorem ec87256_2519_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679)) ec87256_2519_1_301) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_301 Bool.false (nat_lit 327679) (ec87256_2519_1_617 p)

private theorem ec87256_2519_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_47 p) (ec87256_2519_1_112 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_239 ec87256_2519_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_466 p (ec87256_2519_1_548 p)

private theorem ec87256_2519_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_2519_1_117 p) (ec87256_2519_1_19 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_219 ec87256_2519_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_522 p (ec87256_2519_1_497 p)

private theorem ec87256_2519_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_239 ec87256_2519_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_619 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec87256_2519_1_22 p) (ec87256_2519_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (OAI.NumberTheory.ABC.Effective.Params.Q p) (ec87256_2519_1_92 p) (ec87256_2519_1_11 p).2.2.2.2.2.2))

private theorem ec87256_2519_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_219 ec87256_2519_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_620 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_2519_1_104 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_2519_1_12 p) (ec87256_2519_1_110 p))

private theorem ec87256_2519_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 14)) ec87256_2519_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_294 Bool.false (nat_lit 14) (ec87256_2519_1_621 p)

private theorem ec87256_2519_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679999)) ec87256_2519_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_296 Bool.false (nat_lit 327679999) (ec87256_2519_1_622 p)

private theorem ec87256_2519_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_297 ec87256_2519_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_297 ec87256_2519_1_289 Bool.false Bool.false (ec87256_2519_1_623 p)

private theorem ec87256_2519_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_117 p) (ec87256_2519_1_99 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_221 ec87256_2519_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_516 p (ec87256_2519_1_518 p)

private theorem ec87256_2519_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_221 ec87256_2519_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_626 p (ec87256_2519_1_106 p).2

private theorem ec87256_2519_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679999)) ec87256_2519_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_292 Bool.false (nat_lit 327679999) (ec87256_2519_1_627 p)

private theorem ec87256_2519_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_295 ec87256_2519_1_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_295 ec87256_2519_1_303 Bool.false Bool.false (ec87256_2519_1_628 p)

private theorem ec87256_2519_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_47 p) (ec87256_2519_1_161 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_236 ec87256_2519_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_474 p (ec87256_2519_1_568 p)

private theorem ec87256_2519_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_132 p) (ec87256_2519_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_201 ec87256_2519_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_573 p (ec87256_2519_1_477 p)

private theorem ec87256_2519_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_201 ec87256_2519_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_631 p (ec87256_2519_1_56 p (ec87256_2519_1_81 p) (ec87256_2519_1_15 p) (ec87256_2519_1_132 p) (ec87256_2519_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec87256_2519_1_76 p (ec87256_2519_1_81 p)) (ec87256_2519_1_132 p) (ec87256_2519_1_159 p) (ec87256_2519_1_59 p (ec87256_2519_1_81 p) (ec87256_2519_1_95 p) (ec87256_2519_1_128 p) (ec87256_2519_1_159 p) (ec87256_2519_1_58 p) (ec87256_2519_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec87256_2519_1_81 p) (ec87256_2519_1_95 p) ec87256_2519_1_34 (ec87256_2519_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec87256_2519_1_95 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec87256_2519_1_81 p) (ec87256_2519_1_53 p) (ec87256_2519_1_128 p) (ec87256_2519_1_95 p) (ec87256_2519_1_159 p) (ec87256_2519_1_84 p) (ec87256_2519_1_58 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec87256_2519_1_81 p) ec87256_2519_1_34 (ec87256_2519_1_95 p) (ec87256_2519_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec87256_2519_1_95 p))))) (ec87256_2519_1_64 p (nat_lit 3) (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_79 p) (ec87256_2519_1_83 p)) (ec87256_2519_1_152 p))

private theorem ec87256_2519_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2519_1_118 p) (ec87256_2519_1_100 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_218 ec87256_2519_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_527 p (ec87256_2519_1_528 p)

private theorem ec87256_2519_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_218 ec87256_2519_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_633 p (ec87256_2519_1_108 p).2

private theorem ec87256_2519_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 9)) ec87256_2519_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_290 Bool.false (nat_lit 9) (ec87256_2519_1_632 p)

private theorem ec87256_2519_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 214748364799672274)) ec87256_2519_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_288 Bool.false (nat_lit 214748364799672274) (ec87256_2519_1_634 p)

private theorem ec87256_2519_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_132 p) ec87256_2519_1_51) (Nat.add ec87256_2519_1_235 ec87256_2519_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_479 p (ec87256_2519_1_581 p)

private theorem ec87256_2519_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_321 ec87256_2519_1_326) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_555 p (ec87256_2519_1_521 p)

private theorem ec87256_2519_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_353 ec87256_2519_1_348) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_514 p (ec87256_2519_1_567 p)

private theorem ec87256_2519_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_2519_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2519_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_213 ec87256_2519_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_540 p (ec87256_2519_1_539 p)

private theorem ec87256_2519_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_213 ec87256_2519_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_640 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec87256_2519_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 4222124650653396664319999)) ec87256_2519_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_284 Bool.false (nat_lit 4222124650653396664319999) (ec87256_2519_1_641 p)

private theorem ec87256_2519_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_332 ec87256_2519_1_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_478 p (ec87256_2519_1_597 p)

private theorem ec87256_2519_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_99 p) ec87256_2519_1_51) (Nat.add ec87256_2519_1_222 ec87256_2519_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_515 p (ec87256_2519_1_581 p)

private theorem ec87256_2519_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_2519_1_150 ec87256_2519_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_208 ec87256_2519_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_549 p (ec87256_2519_1_553 p)

private theorem ec87256_2519_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_208 ec87256_2519_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_645 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec87256_2519_1_143 Bool.false (nat_lit 10000000000) (nat_lit 1) ec87256_2519_1_126)

private theorem ec87256_2519_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_100 p) ec87256_2519_1_51) (Nat.add ec87256_2519_1_217 ec87256_2519_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_526 p (ec87256_2519_1_581 p)

private theorem ec87256_2519_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 4222124650653396664319999)) ec87256_2519_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_276 Bool.false (nat_lit 4222124650653396664319999) (ec87256_2519_1_646 p)

private theorem ec87256_2519_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2519_1_38 ec87256_2519_1_14)) (Nat.add ec87256_2519_1_199 ec87256_2519_1_209) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_580 p (ec87256_2519_1_538 p)

private theorem ec87256_2519_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_2519_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2519_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_191 ec87256_2519_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_583 p (ec87256_2519_1_536 p)

private theorem ec87256_2519_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_191 ec87256_2519_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_650 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec87256_2519_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2519_1_397 p) ec87256_2519_1_13 ec87256_2519_1_207 → @Eq Real ec87256_2519_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2519_1_38 ec87256_2519_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_275 ec87256_2519_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2519_1_38 ec87256_2519_1_14) ec87256_2519_1_13 ec87256_2519_1_275 ec87256_2519_1_207 (ec87256_2519_1_649 p)

private theorem ec87256_2519_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 164926744166148307199999)) ec87256_2519_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_277 Bool.false (nat_lit 164926744166148307199999) (ec87256_2519_1_651 p)

private theorem ec87256_2519_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_132 p) ec87256_2519_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_261 ec87256_2519_1_286) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_432 p (ec87256_2519_1_637 p)

private theorem ec87256_2519_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_261 ec87256_2519_1_286) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_654 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_2519_1_132 p)).2.1 ((ec87256_2519_1_125 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p) ec87256_2519_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_81 p) (nat_lit 0) ec87256_2519_1_41 (ec87256_2519_1_147 p) (ec87256_2519_1_280 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec87256_2519_1_195 p Bool.false Bool.false (ec87256_2519_1_164 p Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_2519_1_145 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) (nat_lit 0) ec87256_2519_1_57 (ec87256_2519_1_149 p) (ec87256_2519_1_233 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_93 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2519_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec87256_2519_1_119 p)))) (ec87256_2519_1_360 p))) ((ec87256_2519_1_50 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.k p)).1)))

private theorem ec87256_2519_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_281 ec87256_2519_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_281 ec87256_2519_1_300 Bool.false Bool.false (ec87256_2519_1_653 p)

private theorem ec87256_2519_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 4)) ec87256_2519_1_339) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_339 Bool.true (nat_lit 4) (ec87256_2519_1_655 p)

private theorem ec87256_2519_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_2519_1_16 ec87256_2519_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_186 ec87256_2519_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_579 p (ec87256_2519_1_563 p)

private theorem ec87256_2519_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_186 ec87256_2519_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_658 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec87256_2519_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_340 ec87256_2519_1_196) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_340 ec87256_2519_1_196 Bool.true Bool.true (ec87256_2519_1_657 p)

private theorem ec87256_2519_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 42221246506533966643199999)) ec87256_2519_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_271 Bool.false (nat_lit 42221246506533966643199999) (ec87256_2519_1_659 p)

private theorem ec87256_2519_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_274 ec87256_2519_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_274 ec87256_2519_1_291 Bool.false Bool.false (ec87256_2519_1_661 p)

private theorem ec87256_2519_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_2519_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2519_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_188 ec87256_2519_1_190) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_587 p (ec87256_2519_1_577 p)

private theorem ec87256_2519_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_188 ec87256_2519_1_190) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_663 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec87256_2519_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 1401877325412260611205183)) ec87256_2519_1_272) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_272 Bool.true (nat_lit 1401877325412260611205183) (ec87256_2519_1_664 p)

private theorem ec87256_2519_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_273 ec87256_2519_1_304) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_273 ec87256_2519_1_304 Bool.true Bool.false (ec87256_2519_1_665 p)

private theorem ec87256_2519_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_99 p) ec87256_2519_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_251 ec87256_2519_1_282) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_450 p (ec87256_2519_1_644 p)

private theorem ec87256_2519_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_251 ec87256_2519_1_282) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_667 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_2519_1_99 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_2519_1_26 p) ec87256_2519_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec87256_2519_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 327679999)) ec87256_2519_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_337 Bool.true (nat_lit 327679999) (ec87256_2519_1_668 p)

private theorem ec87256_2519_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_338 ec87256_2519_1_343) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_338 ec87256_2519_1_343 Bool.true Bool.false (ec87256_2519_1_669 p)

private theorem ec87256_2519_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2519_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2519_1_100 p) ec87256_2519_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_244 ec87256_2519_1_278) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_461 p (ec87256_2519_1_647 p)

private theorem ec87256_2519_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_244 ec87256_2519_1_278) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_671 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_2519_1_100 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_2519_1_32 p) ec87256_2519_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec87256_2519_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 214748364799672274)) ec87256_2519_1_334) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_334 Bool.true (nat_lit 214748364799672274) (ec87256_2519_1_672 p)

private theorem ec87256_2519_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_306 ec87256_2519_1_315) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_607 p (ec87256_2519_1_605 p)

private theorem ec87256_2519_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_357 ec87256_2519_1_362) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_357 ec87256_2519_1_362 Bool.false Bool.false (ec87256_2519_1_674 p)

private theorem ec87256_2519_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_312 ec87256_2519_1_299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_602 p (ec87256_2519_1_624 p)

private theorem ec87256_2519_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_365 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_356 ec87256_2519_1_365) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_356 ec87256_2519_1_365 Bool.false Bool.true (ec87256_2519_1_676 p)

private theorem ec87256_2519_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_2519_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2519_1_38 ec87256_2519_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_275 ec87256_2519_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_652 p (ec87256_2519_1_545 p)

private theorem ec87256_2519_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_275 ec87256_2519_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_678 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec87256_2519_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.mul (Nat.succ (nat_lit 4222124650653396664319999)) ec87256_2519_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_404 p ec87256_2519_1_325 Bool.false (nat_lit 4222124650653396664319999) (ec87256_2519_1_679 p)

private theorem ec87256_2519_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_328 ec87256_2519_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_328 ec87256_2519_1_285 Bool.false Bool.false (ec87256_2519_1_680 p)

private theorem ec87256_2519_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_295 ec87256_2519_1_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_629 p (ec87256_2519_1_618 p)

private theorem ec87256_2519_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_314 ec87256_2519_1_279) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_599 p (ec87256_2519_1_648 p)

private theorem ec87256_2519_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_340 ec87256_2519_1_196) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_660 p (ec87256_2519_1_588 p)

private theorem ec87256_2519_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_297 ec87256_2519_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_625 p (ec87256_2519_1_636 p)

private theorem ec87256_2519_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_364 ec87256_2519_1_361) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_614 p (ec87256_2519_1_643 p)

private theorem ec87256_2519_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_345 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_352 ec87256_2519_1_345) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_352 ec87256_2519_1_345 Bool.true Bool.true (ec87256_2519_1_684 p)

private theorem ec87256_2519_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_349 ec87256_2519_1_355) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_349 ec87256_2519_1_355 Bool.false Bool.false (ec87256_2519_1_685 p)

private theorem ec87256_2519_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_281 ec87256_2519_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_656 p (ec87256_2519_1_615 p)

private theorem ec87256_2519_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_273 ec87256_2519_1_304) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_666 p (ec87256_2519_1_612 p)

private theorem ec87256_2519_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_274 ec87256_2519_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_662 p (ec87256_2519_1_635 p)

private theorem ec87256_2519_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_344 ec87256_2519_1_350) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_344 ec87256_2519_1_350 Bool.false Bool.false (ec87256_2519_1_691 p)

private theorem ec87256_2519_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_357 ec87256_2519_1_362) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_675 p (ec87256_2519_1_638 p)

private theorem ec87256_2519_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_381 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_378 ec87256_2519_1_381) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_378 ec87256_2519_1_381 Bool.false Bool.false (ec87256_2519_1_693 p)

private theorem ec87256_2519_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_328 ec87256_2519_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_681 p (ec87256_2519_1_642 p)

private theorem ec87256_2519_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_358 ec87256_2519_1_347) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_358 ec87256_2519_1_347 Bool.false Bool.false (ec87256_2519_1_695 p)

private theorem ec87256_2519_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_349 ec87256_2519_1_355) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_688 p (ec87256_2519_1_682 p)

private theorem ec87256_2519_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_352 ec87256_2519_1_345) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_687 p (ec87256_2519_1_690 p)

private theorem ec87256_2519_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_372 ec87256_2519_1_374) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_372 ec87256_2519_1_374 Bool.true Bool.false (ec87256_2519_1_698 p)

private theorem ec87256_2519_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_344 ec87256_2519_1_350) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_692 p (ec87256_2519_1_683 p)

private theorem ec87256_2519_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_375 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_370 ec87256_2519_1_375) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_370 ec87256_2519_1_375 Bool.false Bool.false (ec87256_2519_1_700 p)

private theorem ec87256_2519_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_378 ec87256_2519_1_381) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_694 p (ec87256_2519_1_686 p)

private theorem ec87256_2519_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_358 ec87256_2519_1_347) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_696 p (ec87256_2519_1_689 p)

private theorem ec87256_2519_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_372 ec87256_2519_1_374) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_699 p (ec87256_2519_1_697 p)

private theorem ec87256_2519_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_391 ec87256_2519_1_410) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_391 ec87256_2519_1_410 Bool.true Bool.false (ec87256_2519_1_704 p)

private theorem ec87256_2519_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_370 ec87256_2519_1_375) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_701 p (ec87256_2519_1_703 p)

private theorem ec87256_2519_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_412 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_390 ec87256_2519_1_412) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_390 ec87256_2519_1_412 Bool.false Bool.true (ec87256_2519_1_706 p)

private theorem ec87256_2519_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_391 ec87256_2519_1_410) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_705 p (ec87256_2519_1_702 p)

private theorem ec87256_2519_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) ec87256_2519_1_414 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2519_1_397 p) (Nat.add ec87256_2519_1_413 ec87256_2519_1_414) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_402 p ec87256_2519_1_413 ec87256_2519_1_414 Bool.true Bool.true (ec87256_2519_1_708 p)

private theorem ec87256_2519_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2519_1_170 p) (ec87256_2519_1_133 p)) → @LT.lt Real Real.instLT (ec87256_2519_1_133 p) (ec87256_2519_1_170 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2519_1_170 p) (ec87256_2519_1_133 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec87256_2519_1_170 p) (ec87256_2519_1_133 p) h

private theorem ec87256_2519_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2519_1_170 p) (ec87256_2519_1_133 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2519_1_170 p) (ec87256_2519_1_133 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p) (Nat.add ec87256_2519_1_413 ec87256_2519_1_414) (ec87256_2519_1_709 p (ec87256_2519_1_707 p (ec87256_2519_1_402 p ec87256_2519_1_379 ec87256_2519_1_387 Bool.true Bool.true (ec87256_2519_1_677 p (ec87256_2519_1_402 p ec87256_2519_1_317 ec87256_2519_1_335 Bool.true Bool.true (ec87256_2519_1_404 p ec87256_2519_1_311 Bool.true (nat_lit 14) (ec87256_2519_1_596 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec87256_2519_1_133 p) (ec87256_2519_1_170 p) (ec87256_2519_1_710 p h) (ec87256_2519_1_134 p)))) (ec87256_2519_1_673 p))) (ec87256_2519_1_402 p ec87256_2519_1_368 ec87256_2519_1_373 Bool.true Bool.false (ec87256_2519_1_670 p (ec87256_2519_1_404 p ec87256_2519_1_341 Bool.false (nat_lit 14) (ec87256_2519_1_630 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec87256_2519_1_22 p) (ec87256_2519_1_157 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_133 p) (ec87256_2519_1_170 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2519_1_133 p) (ec87256_2519_1_134 p)) (ec87256_2519_1_710 p h)))))) (ec87256_2519_1_639 p))))) ((by decide +kernel))

private theorem ec87256_2610_1_14 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec87256_2610_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_14 p).1

private theorem ec87256_2610_1_26 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec87256_2610_1_44 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec87256_2610_1_77 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2610_1_45 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_45 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2610_1_45 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_45 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_45 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_45 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2610_1_45 p) → @LE.le Real Real.instLE (ec87256_2610_1_45 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_45 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_2610_1_45 p)

private theorem ec87256_2610_1_102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec87256_2610_1_69

private theorem ec87256_2610_1_108 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec87256_2610_1_69

private theorem ec87256_2610_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec87256_2610_1_69

private theorem ec87256_2610_1_116 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_69) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec87256_2610_1_69 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec87256_2610_1_69

private theorem ec87256_2610_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 s ec87256_2610_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec87256_2610_1_69

private theorem ec87256_2610_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2610_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2610_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_2610_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2610_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_26 p ec87256_2610_1_34 ((by decide +kernel))).2

private theorem ec87256_2610_1_192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2610_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_2610_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_166 p).2.1

private theorem ec87256_2610_1_207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2610_1_48 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_48 p) ec87256_2610_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_48 p) ec87256_2610_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_2610_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_48 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_2610_1_48 p) → @LE.le Real Real.instLE (ec87256_2610_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_48 p) ec87256_2610_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_2610_1_48 p) ec87256_2610_1_28 ((by decide +kernel))).2

private theorem ec87256_2610_1_209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_2610_1_45 p) ec87256_2610_1_43)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_2610_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_45 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_77 p ec87256_2610_1_43 ((by decide +kernel))).2.2.1

private theorem ec87256_2610_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2610_1_225 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2610_1_225 p))) (ec87256_2610_1_225 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2610_1_225 p)

private theorem ec87256_2610_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2610_1_225 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_232 p).1

private theorem ec87256_2610_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2610_1_243 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2610_1_243 p))) (ec87256_2610_1_243 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2610_1_243 p)

private theorem ec87256_2610_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2610_1_244 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2610_1_244 p))) (ec87256_2610_1_244 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2610_1_244 p)

private theorem ec87256_2610_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_2610_1_244 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_255 p).1

private theorem ec87256_2610_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2610_1_243 p))) (ec87256_2610_1_243 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_248 p).2

private theorem ec87256_2610_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_2610_1_244 p))) (ec87256_2610_1_244 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_2610_1_255 p).2

private theorem ec87256_2610_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec87256_2610_1_226 ec87256_2610_1_40) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec87256_2610_1_40) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec87256_2610_1_40) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec87256_2610_1_226 ec87256_2610_1_40 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec87256_2610_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_244 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_244 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_2610_1_244 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_2610_1_45 p) ec87256_2610_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec87256_2610_1_354 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314

private theorem ec87256_2610_1_357 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314

private theorem ec87256_2610_1_359 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314

private theorem ec87256_2610_1_360 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 ec87256_2610_1_65 ec87256_2610_1_314 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314

private theorem ec87256_2610_1_363 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_358 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_358 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2610_1_358

private theorem ec87256_2610_1_364 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_358 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_2610_1_358

private theorem ec87256_2610_1_367 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_358

private theorem ec87256_2610_1_375 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340

private theorem ec87256_2610_1_376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340

private theorem ec87256_2610_1_377 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340 ec87256_2610_1_42 ec87256_2610_1_340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340

private theorem ec87256_2610_1_383 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_378 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_2610_1_378

private theorem ec87256_2610_1_386 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_378

private theorem ec87256_2610_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_247 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_2610_1_247 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_2610_1_21 p) (ec87256_2610_1_258 p)

private theorem ec87256_2610_1_410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374

private theorem ec87256_2610_1_411 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 ec87256_2610_1_105 ec87256_2610_1_374 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374

private theorem ec87256_2610_1_412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374

private theorem ec87256_2610_1_413 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374

private theorem ec87256_2610_1_418 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_417

private theorem ec87256_2610_1_419 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2610_1_417

private theorem ec87256_2610_1_420 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_417

private theorem ec87256_2610_1_421 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2610_1_417

private theorem ec87256_2610_1_422 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_2610_1_417

private theorem ec87256_2610_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_45 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_2610_1_256 p) (ec87256_2610_1_45 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec87256_2610_1_248 p).1

private theorem ec87256_2610_1_424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390

private theorem ec87256_2610_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390

private theorem ec87256_2610_1_427 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390

private theorem ec87256_2610_1_428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391

private theorem ec87256_2610_1_429 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391

private theorem ec87256_2610_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 ec87256_2610_1_76 ec87256_2610_1_390 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390

private theorem ec87256_2610_1_432 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391

private theorem ec87256_2610_1_434 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 ec87256_2610_1_70 ec87256_2610_1_391 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391

private theorem ec87256_2610_1_436 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_435

private theorem ec87256_2610_1_437 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_435 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_2610_1_435

private theorem ec87256_2610_1_438 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_425 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_425 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2610_1_425

private theorem ec87256_2610_1_439 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_425 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_2610_1_425

private theorem ec87256_2610_1_440 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_425

private theorem ec87256_2610_1_443 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399

private theorem ec87256_2610_1_444 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399

private theorem ec87256_2610_1_446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399 ec87256_2610_1_47 ec87256_2610_1_399 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399

private theorem ec87256_2610_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)

private theorem ec87256_2610_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_61 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)

private theorem ec87256_2610_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) ec87256_2610_1_61 (ec87256_2610_1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)

private theorem ec87256_2610_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_61 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)

private theorem ec87256_2610_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2610_1_458 p)

private theorem ec87256_2610_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2610_1_458 p)

private theorem ec87256_2610_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_458 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_2610_1_458 p)

private theorem ec87256_2610_1_479 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2610_1_59) ec87256_2610_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_2610_1_59)) (Nat.mul n ec87256_2610_1_159) :=
  ec87256_2610_1_420 ec87256_2610_1_59 ec87256_2610_1_159

private theorem ec87256_2610_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 d t :=
  ec87256_2610_1_114 ec87256_2610_1_463

private theorem ec87256_2610_1_482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 ec87256_2610_1_69 ec87256_2610_1_463 :=
  ec87256_2610_1_123 ec87256_2610_1_463

private theorem ec87256_2610_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_69 d) :=
  ec87256_2610_1_108 ec87256_2610_1_463

private theorem ec87256_2610_1_484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_69 d) :=
  ec87256_2610_1_102 ec87256_2610_1_463

private theorem ec87256_2610_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_485

private theorem ec87256_2610_1_487 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_485 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_2610_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_2610_1_485

private theorem ec87256_2610_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_114 (ec87256_2610_1_469 p)

private theorem ec87256_2610_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_69 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_102 (ec87256_2610_1_469 p)

private theorem ec87256_2610_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) ec87256_2610_1_69 (ec87256_2610_1_469 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_123 (ec87256_2610_1_469 p)

private theorem ec87256_2610_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_69 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_108 (ec87256_2610_1_469 p)

private theorem ec87256_2610_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2610_1_490 p)

private theorem ec87256_2610_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_490 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_2610_1_490 p)

private theorem ec87256_2610_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)

private theorem ec87256_2610_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)

private theorem ec87256_2610_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)

private theorem ec87256_2610_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) ec87256_2610_1_98 (ec87256_2610_1_505 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)

private theorem ec87256_2610_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_517 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_2610_1_517 p)

private theorem ec87256_2610_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2610_1_517 p)

private theorem ec87256_2610_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2610_1_517 p)

private theorem ec87256_2610_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_517 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2610_1_517 p)

private theorem ec87256_2610_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2610_1_517 p)

private theorem ec87256_2610_1_536 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 ec87256_2610_1_32 ec87256_2610_1_231 :=
  ec87256_2610_1_357 ec87256_2610_1_32 ec87256_2610_1_24 ec87256_2610_1_231 ec87256_2610_1_360

private theorem ec87256_2610_1_546 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340 ec87256_2610_1_20 ec87256_2610_1_133 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340 ec87256_2610_1_20 ec87256_2610_1_239 ec87256_2610_1_133 ec87256_2610_1_377

private theorem ec87256_2610_1_562 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 ec87256_2610_1_71 ec87256_2610_1_315 :=
  ec87256_2610_1_412 ec87256_2610_1_71 ec87256_2610_1_22 ec87256_2610_1_315 ec87256_2610_1_411

private theorem ec87256_2610_1_563 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 ec87256_2610_1_33 ec87256_2610_1_341 :=
  ec87256_2610_1_426 ec87256_2610_1_33 ec87256_2610_1_25 ec87256_2610_1_341 ec87256_2610_1_430

private theorem ec87256_2610_1_564 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 ec87256_2610_1_29 ec87256_2610_1_342 :=
  ec87256_2610_1_432 ec87256_2610_1_29 ec87256_2610_1_24 ec87256_2610_1_342 ec87256_2610_1_434

private theorem ec87256_2610_1_569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 ec87256_2610_1_15 ec87256_2610_1_132 :=
  ec87256_2610_1_357 ec87256_2610_1_15 ec87256_2610_1_22 ec87256_2610_1_132 ec87256_2610_1_536

private theorem ec87256_2610_1_570 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399 ec87256_2610_1_2 ec87256_2610_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399 ec87256_2610_1_2 ec87256_2610_1_336 ec87256_2610_1_154 ec87256_2610_1_446

private theorem ec87256_2610_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) ec87256_2610_1_46 (ec87256_2610_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_453 p ec87256_2610_1_46 (ec87256_2610_1_63 p) (ec87256_2610_1_355 p) (ec87256_2610_1_455 p)

private theorem ec87256_2610_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 ec87256_2610_1_36 ec87256_2610_1_407 :=
  ec87256_2610_1_481 ec87256_2610_1_36 ec87256_2610_1_23 ec87256_2610_1_407 ec87256_2610_1_482

private theorem ec87256_2610_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) ec87256_2610_1_36 ec87256_2610_1_407 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_489 p ec87256_2610_1_36 (ec87256_2610_1_63 p) ec87256_2610_1_407 (ec87256_2610_1_493 p)

private theorem ec87256_2610_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 ec87256_2610_1_35 ec87256_2610_1_234 :=
  ec87256_2610_1_412 ec87256_2610_1_35 ec87256_2610_1_25 ec87256_2610_1_234 ec87256_2610_1_562

private theorem ec87256_2610_1_586 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 ec87256_2610_1_17 ec87256_2610_1_150 :=
  ec87256_2610_1_432 ec87256_2610_1_17 ec87256_2610_1_239 ec87256_2610_1_150 ec87256_2610_1_564

private theorem ec87256_2610_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 ec87256_2610_1_3 ec87256_2610_1_137 :=
  ec87256_2610_1_426 ec87256_2610_1_3 ec87256_2610_1_239 ec87256_2610_1_137 ec87256_2610_1_563

private theorem ec87256_2610_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) ec87256_2610_1_62 ec87256_2610_1_400 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_518 p ec87256_2610_1_62 (ec87256_2610_1_262 p) ec87256_2610_1_400 (ec87256_2610_1_520 p)

private theorem ec87256_2610_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) ec87256_2610_1_8 ec87256_2610_1_141 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_453 p ec87256_2610_1_8 (ec87256_2610_1_262 p) ec87256_2610_1_141 (ec87256_2610_1_571 p)

private theorem ec87256_2610_1_598 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 ec87256_2610_1_7 ec87256_2610_1_151 :=
  ec87256_2610_1_412 ec87256_2610_1_7 ec87256_2610_1_23 ec87256_2610_1_151 ec87256_2610_1_583

private theorem ec87256_2610_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 ec87256_2610_1_463 ec87256_2610_1_4 ec87256_2610_1_146 :=
  ec87256_2610_1_481 ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146 ec87256_2610_1_577

private theorem ec87256_2610_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_2610_1_69 (ec87256_2610_1_469 p) ec87256_2610_1_4 ec87256_2610_1_146 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_489 p ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146 (ec87256_2610_1_578 p)

private theorem ec87256_2610_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_250 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)

private theorem ec87256_2610_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)

private theorem ec87256_2610_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_250 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)

private theorem ec87256_2610_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_250 (ec87256_2610_1_601 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)

private theorem ec87256_2610_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_2610_1_604 p)

private theorem ec87256_2610_1_617 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2610_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_105 (nat_lit 1)) :=
  ec87256_2610_1_413 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec87256_2610_1_598

private theorem ec87256_2610_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) ec87256_2610_1_59 ec87256_2610_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_2610_1_59) (Nat.mul n ec87256_2610_1_282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_611 p ec87256_2610_1_59 ec87256_2610_1_282

private theorem ec87256_2610_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) ec87256_2610_1_41 ec87256_2610_1_266 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_518 p ec87256_2610_1_41 ec87256_2610_1_239 ec87256_2610_1_266 (ec87256_2610_1_594 p)

private theorem ec87256_2610_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) ec87256_2610_1_18 ec87256_2610_1_130 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_518 p ec87256_2610_1_18 ec87256_2610_1_79 ec87256_2610_1_130 (ec87256_2610_1_623 p)

private theorem ec87256_2610_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)) ec87256_2610_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_98 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_516 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec87256_2610_1_629 p)

private theorem ec87256_2610_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)

private theorem ec87256_2610_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)

private theorem ec87256_2610_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)

private theorem ec87256_2610_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_332 (ec87256_2610_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)

private theorem ec87256_2610_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_2610_1_638 p)

private theorem ec87256_2610_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_236 (ec87256_2610_1_597 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_236 (ec87256_2610_1_263 p) (ec87256_2610_1_597 p) (ec87256_2610_1_608 p)

private theorem ec87256_2610_1_652 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_336 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399 (Nat.add ec87256_2610_1_162 ec87256_2610_1_223) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_336 (nat_lit 0) (ec87256_2610_1_58 ec87256_2610_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec87256_2610_1_447) (ec87256_2610_1_443 ec87256_2610_1_2 ec87256_2610_1_336 ec87256_2610_1_154 ec87256_2610_1_446) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2610_1_447 ec87256_2610_1_162 ec87256_2610_1_223 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2610_1_447 ec87256_2610_1_112 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_447 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_59 (nat_lit 0) ec87256_2610_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec87256_2610_1_447) (ec87256_2610_1_444 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_2610_1_570) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_2610_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec87256_2610_1_59) ec87256_2610_1_336 ec87256_2610_1_99 ec87256_2610_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_2610_1_447 ec87256_2610_1_59 ec87256_2610_1_75 (nat_lit 10000000000) (ec87256_2610_1_443 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_2610_1_570)) (ec87256_2610_1_444 ec87256_2610_1_2 ec87256_2610_1_336 ec87256_2610_1_154 ec87256_2610_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec87256_2610_1_336 ec87256_2610_1_59 Bool.false (nat_lit 10000000000) (nat_lit 0) ec87256_2610_1_296)))

private theorem ec87256_2610_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_221 (ec87256_2610_1_593 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_221 (ec87256_2610_1_27 p) (ec87256_2610_1_593 p) (ec87256_2610_1_650 p)

private theorem ec87256_2610_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)) (ec87256_2610_1_27 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_250 ec87256_2610_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_607 p ec87256_2610_1_221 (ec87256_2610_1_27 p) (ec87256_2610_1_593 p) (ec87256_2610_1_650 p)

private theorem ec87256_2610_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_324 (ec87256_2610_1_631 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_324 (ec87256_2610_1_27 p) (ec87256_2610_1_631 p) (ec87256_2610_1_639 p)

private theorem ec87256_2610_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_215 (ec87256_2610_1_580 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_215 (ec87256_2610_1_244 p) (ec87256_2610_1_580 p) (ec87256_2610_1_653 p)

private theorem ec87256_2610_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_194 (ec87256_2610_1_573 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_194 (ec87256_2610_1_275 p) (ec87256_2610_1_573 p) (ec87256_2610_1_656 p)

private theorem ec87256_2610_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_309 (ec87256_2610_1_630 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_309 (ec87256_2610_1_244 p) (ec87256_2610_1_630 p) (ec87256_2610_1_655 p)

private theorem ec87256_2610_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_175 (ec87256_2610_1_561 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_175 (ec87256_2610_1_240 p) (ec87256_2610_1_561 p) (ec87256_2610_1_657 p)

private theorem ec87256_2610_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_145 (ec87256_2610_1_542 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_145 (ec87256_2610_1_243 p) (ec87256_2610_1_542 p) (ec87256_2610_1_659 p)

private theorem ec87256_2610_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_100 (ec87256_2610_1_498 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_100 (ec87256_2610_1_269 p) (ec87256_2610_1_498 p) (ec87256_2610_1_660 p)

private theorem ec87256_2610_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_297 (ec87256_2610_1_626 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_297 (ec87256_2610_1_275 p) (ec87256_2610_1_626 p) (ec87256_2610_1_658 p)

private theorem ec87256_2610_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_74 (ec87256_2610_1_397 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_74 (ec87256_2610_1_237 p) (ec87256_2610_1_397 p) (ec87256_2610_1_661 p)

private theorem ec87256_2610_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_31 (ec87256_2610_1_249 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_31 ec87256_2610_1_239 (ec87256_2610_1_249 p) (ec87256_2610_1_663 p)

private theorem ec87256_2610_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_285 (ec87256_2610_1_625 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_285 (ec87256_2610_1_243 p) (ec87256_2610_1_625 p) (ec87256_2610_1_662 p)

private theorem ec87256_2610_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)) ec87256_2610_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_250 ec87256_2610_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_607 p ec87256_2610_1_0 ec87256_2610_1_59 (ec87256_2610_1_163 p) (ec87256_2610_1_664 p)

private theorem ec87256_2610_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) ec87256_2610_1_0 (ec87256_2610_1_163 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_606 p ec87256_2610_1_0 ec87256_2610_1_59 (ec87256_2610_1_163 p) (ec87256_2610_1_664 p)

private theorem ec87256_2610_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_271 (ec87256_2610_1_620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_271 (ec87256_2610_1_269 p) (ec87256_2610_1_620 p) (ec87256_2610_1_665 p)

private theorem ec87256_2610_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_253 (ec87256_2610_1_603 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_253 (ec87256_2610_1_227 p) (ec87256_2610_1_603 p) (ec87256_2610_1_668 p)

private theorem ec87256_2610_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_238 (ec87256_2610_1_599 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_238 (ec87256_2610_1_237 p) (ec87256_2610_1_599 p) (ec87256_2610_1_669 p)

private theorem ec87256_2610_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_224 (ec87256_2610_1_592 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_224 (ec87256_2610_1_264 p) (ec87256_2610_1_592 p) (ec87256_2610_1_670 p)

private theorem ec87256_2610_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_264 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_224) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_224 (ec87256_2610_1_264 p) (ec87256_2610_1_592 p) (ec87256_2610_1_670 p)

private theorem ec87256_2610_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_264 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_224) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_224 (ec87256_2610_1_264 p) (ec87256_2610_1_592 p) (ec87256_2610_1_670 p)

private theorem ec87256_2610_1_674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_417 (Nat.add ec87256_2610_1_326 ec87256_2610_1_511) (Bool.or Bool.true Bool.true) :=
  ec87256_2610_1_421 ec87256_2610_1_326 ec87256_2610_1_511 Bool.true Bool.true (ec87256_2610_1_419 ec87256_2610_1_308 Bool.true (nat_lit 12799) (ec87256_2610_1_418 ec87256_2610_1_82 ec87256_2610_1_55 ec87256_2610_1_167 ec87256_2610_1_212 (ec87256_2610_1_479 (nat_lit 69) ec87256_2610_1_617) (ec87256_2610_1_422 ec87256_2610_1_25 ec87256_2610_1_199 (nat_lit 100) (ec87256_2610_1_410 ec87256_2610_1_35 ec87256_2610_1_25 ec87256_2610_1_234 ec87256_2610_1_562)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390 (Nat.add ec87256_2610_1_273 ec87256_2610_1_290) ec87256_2610_1_82 ec87256_2610_1_55 (Nat.mul (nat_lit 69) ec87256_2610_1_118) (Nat.mul (nat_lit 100) ec87256_2610_1_174) (ec87256_2610_1_437 ec87256_2610_1_59 ec87256_2610_1_118 (nat_lit 69) (ec87256_2610_1_424 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec87256_2610_1_587)) (ec87256_2610_1_436 ec87256_2610_1_25 ec87256_2610_1_174 (nat_lit 100) (ec87256_2610_1_427 ec87256_2610_1_33 ec87256_2610_1_25 ec87256_2610_1_341 ec87256_2610_1_430)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2610_1_435 ec87256_2610_1_273 ec87256_2610_1_290 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_435 ec87256_2610_1_82 ec87256_2610_1_252 ec87256_2610_1_147 ec87256_2610_1_170 (ec87256_2610_1_436 ec87256_2610_1_59 ec87256_2610_1_101 (nat_lit 69) (ec87256_2610_1_427 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec87256_2610_1_587)) (ec87256_2610_1_437 ec87256_2610_1_239 ec87256_2610_1_136 (nat_lit 100) (ec87256_2610_1_424 ec87256_2610_1_3 ec87256_2610_1_239 ec87256_2610_1_137 ec87256_2610_1_563)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2610_1_435 ec87256_2610_1_270 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_2610_1_435 ec87256_2610_1_239 ec87256_2610_1_25 ec87256_2610_1_138 ec87256_2610_1_172 (ec87256_2610_1_427 ec87256_2610_1_3 ec87256_2610_1_239 ec87256_2610_1_137 ec87256_2610_1_563) (ec87256_2610_1_424 ec87256_2610_1_33 ec87256_2610_1_25 ec87256_2610_1_341 ec87256_2610_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec87256_2610_1_421 ec87256_2610_1_334 ec87256_2610_1_398 Bool.true Bool.false (ec87256_2610_1_419 ec87256_2610_1_322 Bool.true (nat_lit 99) (ec87256_2610_1_418 ec87256_2610_1_85 ec87256_2610_1_51 ec87256_2610_1_191 ec87256_2610_1_222 (ec87256_2610_1_479 (nat_lit 20493) ec87256_2610_1_617) (ec87256_2610_1_422 ec87256_2610_1_22 ec87256_2610_1_219 (nat_lit 1280) (ec87256_2610_1_410 ec87256_2610_1_71 ec87256_2610_1_22 ec87256_2610_1_315 ec87256_2610_1_411)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314 (Nat.add ec87256_2610_1_305 ec87256_2610_1_306) ec87256_2610_1_85 ec87256_2610_1_51 (Nat.mul (nat_lit 20493) ec87256_2610_1_120) (Nat.mul (nat_lit 1280) ec87256_2610_1_160) (ec87256_2610_1_364 ec87256_2610_1_59 ec87256_2610_1_120 (nat_lit 20493) (ec87256_2610_1_359 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec87256_2610_1_569)) (ec87256_2610_1_367 ec87256_2610_1_22 ec87256_2610_1_160 (nat_lit 1280) (ec87256_2610_1_354 ec87256_2610_1_15 ec87256_2610_1_22 ec87256_2610_1_132 ec87256_2610_1_536)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2610_1_358 ec87256_2610_1_305 ec87256_2610_1_306 Bool.true Bool.false (ec87256_2610_1_363 ec87256_2610_1_286 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_358 ec87256_2610_1_85 ec87256_2610_1_56 ec87256_2610_1_134 ec87256_2610_1_195 (ec87256_2610_1_367 ec87256_2610_1_59 ec87256_2610_1_117 (nat_lit 20493) (ec87256_2610_1_354 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec87256_2610_1_569)) (ec87256_2610_1_364 ec87256_2610_1_24 ec87256_2610_1_176 (nat_lit 12800) (ec87256_2610_1_359 ec87256_2610_1_32 ec87256_2610_1_24 ec87256_2610_1_231 ec87256_2610_1_360)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391 (Nat.add ec87256_2610_1_292 ec87256_2610_1_317) ec87256_2610_1_85 ec87256_2610_1_56 (Nat.mul (nat_lit 20493) ec87256_2610_1_107) (Nat.mul (nat_lit 12800) ec87256_2610_1_188) (ec87256_2610_1_439 ec87256_2610_1_59 ec87256_2610_1_107 (nat_lit 20493) (ec87256_2610_1_429 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec87256_2610_1_586)) (ec87256_2610_1_440 ec87256_2610_1_24 ec87256_2610_1_188 (nat_lit 12800) (ec87256_2610_1_428 ec87256_2610_1_29 ec87256_2610_1_24 ec87256_2610_1_342 ec87256_2610_1_434)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2610_1_425 ec87256_2610_1_292 ec87256_2610_1_317 Bool.true Bool.false (ec87256_2610_1_438 ec87256_2610_1_268 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_425 ec87256_2610_1_82 ec87256_2610_1_252 ec87256_2610_1_156 ec87256_2610_1_179 (ec87256_2610_1_440 ec87256_2610_1_59 ec87256_2610_1_109 (nat_lit 69) (ec87256_2610_1_428 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec87256_2610_1_586)) (ec87256_2610_1_439 ec87256_2610_1_239 ec87256_2610_1_149 (nat_lit 100) (ec87256_2610_1_429 ec87256_2610_1_17 ec87256_2610_1_239 ec87256_2610_1_150 ec87256_2610_1_564)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec87256_2610_1_438 ec87256_2610_1_301 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec87256_2610_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_2610_1_239) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2610_1_24) ec87256_2610_1_182 ec87256_2610_1_201 (ec87256_2610_1_440 ec87256_2610_1_239 ec87256_2610_1_129 (nat_lit 594) (ec87256_2610_1_428 ec87256_2610_1_17 ec87256_2610_1_239 ec87256_2610_1_150 ec87256_2610_1_564)) (ec87256_2610_1_439 ec87256_2610_1_24 ec87256_2610_1_181 (nat_lit 256) (ec87256_2610_1_429 ec87256_2610_1_29 ec87256_2610_1_24 ec87256_2610_1_342 ec87256_2610_1_434)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec87256_2610_1_363 ec87256_2610_1_289 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_2610_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2610_1_24) ec87256_2610_1_22 ec87256_2610_1_204 ec87256_2610_1_155 (ec87256_2610_1_367 ec87256_2610_1_24 ec87256_2610_1_168 (nat_lit 10) (ec87256_2610_1_354 ec87256_2610_1_32 ec87256_2610_1_24 ec87256_2610_1_231 ec87256_2610_1_360)) (ec87256_2610_1_359 ec87256_2610_1_15 ec87256_2610_1_22 ec87256_2610_1_132 ec87256_2610_1_536) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec87256_2610_1_419 ec87256_2610_1_394 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_2610_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2610_1_50 ec87256_2610_1_22) ec87256_2610_1_23 ec87256_2610_1_330 ec87256_2610_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec87256_2610_1_417 ec87256_2610_1_50 ec87256_2610_1_22 ec87256_2610_1_211 ec87256_2610_1_214 (ec87256_2610_1_420 ec87256_2610_1_25 ec87256_2610_1_206 (nat_lit 10) (ec87256_2610_1_413 ec87256_2610_1_35 ec87256_2610_1_25 ec87256_2610_1_234 ec87256_2610_1_562)) (ec87256_2610_1_413 ec87256_2610_1_71 ec87256_2610_1_22 ec87256_2610_1_315 ec87256_2610_1_411)) (ec87256_2610_1_410 ec87256_2610_1_7 ec87256_2610_1_23 ec87256_2610_1_151 ec87256_2610_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec87256_2610_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) ec87256_2610_1_566 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_478 ec87256_2610_1_566) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_478 ec87256_2610_1_566 Bool.false Bool.false (ec87256_2610_1_614 p ec87256_2610_1_471 Bool.false (nat_lit 65535999999) (ec87256_2610_1_615 p (ec87256_2610_1_243 p) (ec87256_2610_1_269 p) ec87256_2610_1_331 ec87256_2610_1_321 (ec87256_2610_1_605 p ec87256_2610_1_145 (ec87256_2610_1_243 p) (ec87256_2610_1_542 p) (ec87256_2610_1_659 p)) (ec87256_2610_1_607 p ec87256_2610_1_100 (ec87256_2610_1_269 p) (ec87256_2610_1_498 p) (ec87256_2610_1_660 p)) (ec87256_2610_1_259 p)))

private theorem ec87256_2610_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_225 p) ec87256_2610_1_88) ec87256_2610_1_502 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2610_1_237 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_225 p) ec87256_2610_1_88) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_441 ec87256_2610_1_502) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_643 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2610_1_237 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_225 p) ec87256_2610_1_88) ec87256_2610_1_441 ec87256_2610_1_502 (ec87256_2610_1_640 p (ec87256_2610_1_237 p) ec87256_2610_1_431 (nat_lit 65536) (ec87256_2610_1_635 p ec87256_2610_1_238 (ec87256_2610_1_237 p) (ec87256_2610_1_599 p) (ec87256_2610_1_669 p)))

private theorem ec87256_2610_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_84 (ec87256_2610_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_295 ec87256_2610_1_329) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_613 p ec87256_2610_1_84 (ec87256_2610_1_243 p) ec87256_2610_1_295 ec87256_2610_1_329 (ec87256_2610_1_612 p ec87256_2610_1_59 ec87256_2610_1_281 (nat_lit 18446744073709551616) (ec87256_2610_1_605 p ec87256_2610_1_0 ec87256_2610_1_59 (ec87256_2610_1_163 p) (ec87256_2610_1_664 p))) (ec87256_2610_1_607 p ec87256_2610_1_145 (ec87256_2610_1_243 p) (ec87256_2610_1_542 p) (ec87256_2610_1_659 p))

private theorem ec87256_2610_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2610_1_67 p)) ec87256_2610_1_416 → @Eq Real (ec87256_2610_1_264 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2610_1_67 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_409 ec87256_2610_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_642 p (ec87256_2610_1_264 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2610_1_67 p)) ec87256_2610_1_409 ec87256_2610_1_416 (ec87256_2610_1_672 p)

private theorem ec87256_2610_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_216 (ec87256_2610_1_67 p) (ec87256_2610_1_584 p) (ec87256_2610_1_671 p)

private theorem ec87256_2610_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_216 (ec87256_2610_1_67 p) (ec87256_2610_1_584 p) (ec87256_2610_1_671 p)

private theorem ec87256_2610_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_216 (ec87256_2610_1_584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_216 (ec87256_2610_1_67 p) (ec87256_2610_1_584 p) (ec87256_2610_1_671 p)

private theorem ec87256_2610_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec87256_2610_1_279 p) (ec87256_2610_1_313 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_387 ec87256_2610_1_476) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_613 p (ec87256_2610_1_279 p) (ec87256_2610_1_313 p) ec87256_2610_1_387 ec87256_2610_1_476 (ec87256_2610_1_612 p (ec87256_2610_1_263 p) ec87256_2610_1_379 (nat_lit 65536) (ec87256_2610_1_605 p ec87256_2610_1_236 (ec87256_2610_1_263 p) (ec87256_2610_1_597 p) (ec87256_2610_1_608 p))) (ec87256_2610_1_610 p (ec87256_2610_1_244 p) ec87256_2610_1_88 ec87256_2610_1_362 ec87256_2610_1_298 (ec87256_2610_1_607 p ec87256_2610_1_215 (ec87256_2610_1_244 p) (ec87256_2610_1_580 p) (ec87256_2610_1_653 p)) (ec87256_2610_1_621 p (nat_lit 1048576) (ec87256_2610_1_666 p)))

private theorem ec87256_2610_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_387 ec87256_2610_1_476) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_682 p (ec87256_2610_1_346 p)

private theorem ec87256_2610_1_684 :
    @LT.lt Real Real.instLT ec87256_2610_1_89 ec87256_2610_1_54 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374 (Nat.add ec87256_2610_1_326 ec87256_2610_1_511) ec87256_2610_1_89 ec87256_2610_1_54 (Nat.mul (nat_lit 5865) ec87256_2610_1_148) (Nat.mul (nat_lit 256) ec87256_2610_1_169) (ec87256_2610_1_422 ec87256_2610_1_59 ec87256_2610_1_148 (nat_lit 5865) (ec87256_2610_1_410 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec87256_2610_1_598)) (ec87256_2610_1_420 ec87256_2610_1_23 ec87256_2610_1_169 (nat_lit 256) (ec87256_2610_1_413 ec87256_2610_1_7 ec87256_2610_1_23 ec87256_2610_1_151 ec87256_2610_1_583)) (nat_lit 499) ((by decide +kernel)) ec87256_2610_1_674

private theorem ec87256_2610_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_2610_1_269 p) (ec87256_2610_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_323 ec87256_2610_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_616 p (ec87256_2610_1_269 p) (ec87256_2610_1_67 p) ec87256_2610_1_323 ec87256_2610_1_272 (ec87256_2610_1_605 p ec87256_2610_1_100 (ec87256_2610_1_269 p) (ec87256_2610_1_498 p) (ec87256_2610_1_660 p)) (ec87256_2610_1_607 p (nat_lit 1) (ec87256_2610_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699611162218800)) (ec87256_2610_1_667 p))

private theorem ec87256_2610_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_323 ec87256_2610_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_685 p (ec87256_2610_1_423 p)

private theorem ec87256_2610_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.mul (Nat.succ (nat_lit 99)) ec87256_2610_1_544) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_614 p ec87256_2610_1_544 Bool.true (nat_lit 99) (ec87256_2610_1_683 p)

private theorem ec87256_2610_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.mul (Nat.succ (nat_lit 65535999999)) ec87256_2610_1_442) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_614 p ec87256_2610_1_442 Bool.false (nat_lit 65535999999) (ec87256_2610_1_686 p)

private theorem ec87256_2610_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_2610_1_67 p))) (Nat.mul (nat_lit 10000) ec87256_2610_1_403) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_640 p (ec87256_2610_1_67 p) ec87256_2610_1_403 (nat_lit 10000) (ec87256_2610_1_679 p)

private theorem ec87256_2610_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2610_1_67 p)) (Nat.mul (nat_lit 3) ec87256_2610_1_404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_644 p (ec87256_2610_1_67 p) ec87256_2610_1_404 (nat_lit 3) (ec87256_2610_1_680 p)

private theorem ec87256_2610_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_263 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_198 (ec87256_2610_1_263 p) (ec87256_2610_1_575 p) (ec87256_2610_1_681 p)

private theorem ec87256_2610_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_198 (ec87256_2610_1_575 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_198 (ec87256_2610_1_263 p) (ec87256_2610_1_575 p) (ec87256_2610_1_681 p)

private theorem ec87256_2610_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_263 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_198 (ec87256_2610_1_263 p) (ec87256_2610_1_575 p) (ec87256_2610_1_681 p)

private theorem ec87256_2610_1_694 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_485 (Nat.add ec87256_2610_1_139 ec87256_2610_1_200) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_485 ec87256_2610_1_89 ec87256_2610_1_54 ec87256_2610_1_139 ec87256_2610_1_200 (ec87256_2610_1_486 ec87256_2610_1_59 ec87256_2610_1_113 (nat_lit 5865) (ec87256_2610_1_484 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec87256_2610_1_600)) (ec87256_2610_1_487 ec87256_2610_1_23 ec87256_2610_1_189 (nat_lit 256) (ec87256_2610_1_483 ec87256_2610_1_36 ec87256_2610_1_23 ec87256_2610_1_407 ec87256_2610_1_482)) ec87256_2610_1_684

private theorem ec87256_2610_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) ec87256_2610_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_545 ec87256_2610_1_470) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_545 ec87256_2610_1_470 Bool.true Bool.true (ec87256_2610_1_687 p)

private theorem ec87256_2610_1_696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_485 ec87256_2610_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_485 (Nat.add ec87256_2610_1_284 ec87256_2610_1_291) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_2610_1_485 ec87256_2610_1_284 ec87256_2610_1_291 Bool.true Bool.false ec87256_2610_1_694

private theorem ec87256_2610_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_252 ec87256_2610_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_316 ec87256_2610_1_299) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_613 p ec87256_2610_1_252 ec87256_2610_1_92 ec87256_2610_1_316 ec87256_2610_1_299 (ec87256_2610_1_612 p ec87256_2610_1_239 ec87256_2610_1_302 (nat_lit 100) (ec87256_2610_1_605 p ec87256_2610_1_31 ec87256_2610_1_239 (ec87256_2610_1_249 p) (ec87256_2610_1_663 p))) (ec87256_2610_1_621 p (nat_lit 70) (ec87256_2610_1_666 p))

private theorem ec87256_2610_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_316 ec87256_2610_1_299) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_697 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec87256_2610_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_263 p) ec87256_2610_1_395 → @Eq Real (ec87256_2610_1_263 p) (ec87256_2610_1_124 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_415 ec87256_2610_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_648 p (ec87256_2610_1_124 p) (ec87256_2610_1_263 p) ec87256_2610_1_415 ec87256_2610_1_395 (ec87256_2610_1_689 p)

private theorem ec87256_2610_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_237 p) (ec87256_2610_1_57 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_477 ec87256_2610_1_433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_648 p (ec87256_2610_1_57 p) (ec87256_2610_1_237 p) ec87256_2610_1_477 ec87256_2610_1_433 (ec87256_2610_1_640 p (ec87256_2610_1_27 p) ec87256_2610_1_472 (nat_lit 6) (ec87256_2610_1_635 p ec87256_2610_1_324 (ec87256_2610_1_27 p) (ec87256_2610_1_631 p) (ec87256_2610_1_639 p))) (ec87256_2610_1_637 p ec87256_2610_1_238 (ec87256_2610_1_237 p) (ec87256_2610_1_599 p) (ec87256_2610_1_669 p))

private theorem ec87256_2610_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2610_1_263 p))) (Nat.mul (nat_lit 65536) ec87256_2610_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_640 p (ec87256_2610_1_263 p) ec87256_2610_1_396 (nat_lit 65536) (ec87256_2610_1_691 p)

private theorem ec87256_2610_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_477 ec87256_2610_1_433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_700 p (ec87256_2610_1_192 p)

private theorem ec87256_2610_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_178 (ec87256_2610_1_241 p) (ec87256_2610_1_567 p) (ec87256_2610_1_692 p)

private theorem ec87256_2610_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_178 (ec87256_2610_1_241 p) (ec87256_2610_1_567 p) (ec87256_2610_1_692 p)

private theorem ec87256_2610_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_178 (ec87256_2610_1_567 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_178 (ec87256_2610_1_241 p) (ec87256_2610_1_567 p) (ec87256_2610_1_692 p)

private theorem ec87256_2610_1_706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_2610_1_485 (Nat.add ec87256_2610_1_284 ec87256_2610_1_291) (Bool.or Bool.true Bool.false) :=
  ec87256_2610_1_696 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_2610_1_485 ec87256_2610_1_277 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_2610_1_485 ec87256_2610_1_23 ec87256_2610_1_345 ec87256_2610_1_177 ec87256_2610_1_158 (ec87256_2610_1_484 ec87256_2610_1_36 ec87256_2610_1_23 ec87256_2610_1_407 ec87256_2610_1_482) (ec87256_2610_1_483 ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146 ec87256_2610_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec87256_2610_1_336 Bool.false (nat_lit 10000000000) (nat_lit 1) ec87256_2610_1_296)))

private theorem ec87256_2610_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec87256_2610_1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_549 Bool.false (nat_lit 65535) (ec87256_2610_1_702 p)

private theorem ec87256_2610_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_269 p) (ec87256_2610_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_457 ec87256_2610_1_449) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_648 p (ec87256_2610_1_243 p) (ec87256_2610_1_269 p) ec87256_2610_1_457 ec87256_2610_1_449 (ec87256_2610_1_635 p ec87256_2610_1_285 (ec87256_2610_1_243 p) (ec87256_2610_1_625 p) (ec87256_2610_1_662 p)) (ec87256_2610_1_637 p ec87256_2610_1_271 (ec87256_2610_1_269 p) (ec87256_2610_1_620 p) (ec87256_2610_1_665 p))

private theorem ec87256_2610_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_457 ec87256_2610_1_449) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_708 p (ec87256_2610_1_259 p)

private theorem ec87256_2610_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_313 p) ec87256_2610_1_534 → @LT.lt Real Real.instLT (ec87256_2610_1_279 p) (ec87256_2610_1_313 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_402 ec87256_2610_1_534) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_643 p (ec87256_2610_1_279 p) (ec87256_2610_1_313 p) ec87256_2610_1_402 ec87256_2610_1_534 (ec87256_2610_1_701 p)

private theorem ec87256_2610_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_227 p) ec87256_2610_1_445 → @Eq Real (ec87256_2610_1_241 p) (ec87256_2610_1_227 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_393 ec87256_2610_1_445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_642 p (ec87256_2610_1_241 p) (ec87256_2610_1_227 p) ec87256_2610_1_393 ec87256_2610_1_445 (ec87256_2610_1_704 p)

private theorem ec87256_2610_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_144 (ec87256_2610_1_66 p) (ec87256_2610_1_556 p) (ec87256_2610_1_705 p)

private theorem ec87256_2610_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_144 (ec87256_2610_1_66 p) (ec87256_2610_1_556 p) (ec87256_2610_1_705 p)

private theorem ec87256_2610_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_144 (ec87256_2610_1_556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_144 (ec87256_2610_1_66 p) (ec87256_2610_1_556 p) (ec87256_2610_1_705 p)

private theorem ec87256_2610_1_715 :
    @LT.lt Real Real.instLT ec87256_2610_1_89 ec87256_2610_1_356 :=
  ec87256_2610_1_116 ec87256_2610_1_463 (Nat.add ec87256_2610_1_284 ec87256_2610_1_291) ec87256_2610_1_89 ec87256_2610_1_356 ec87256_2610_1_143 (Nat.mul (nat_lit 256) ec87256_2610_1_135) (ec87256_2610_1_487 ec87256_2610_1_59 ec87256_2610_1_104 (nat_lit 5865) (ec87256_2610_1_483 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec87256_2610_1_600)) (ec87256_2610_1_486 ec87256_2610_1_345 ec87256_2610_1_135 (nat_lit 256) (ec87256_2610_1_484 ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146 ec87256_2610_1_577)) (nat_lit 0) ((by decide +kernel)) ec87256_2610_1_706

private theorem ec87256_2610_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 257698037759993)) ec87256_2610_1_547) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_547 Bool.false (nat_lit 257698037759993) (ec87256_2610_1_709 p)

private theorem ec87256_2610_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_550 ec87256_2610_1_539) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_550 ec87256_2610_1_539 Bool.false Bool.false (ec87256_2610_1_707 p)

private theorem ec87256_2610_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_267 p) ec87256_2610_1_351 → @Eq Real (ec87256_2610_1_66 p) (ec87256_2610_1_267 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_388 ec87256_2610_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_642 p (ec87256_2610_1_66 p) (ec87256_2610_1_267 p) ec87256_2610_1_388 ec87256_2610_1_351 (ec87256_2610_1_713 p)

private theorem ec87256_2610_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_241 p) ec87256_2610_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_66 p) (ec87256_2610_1_241 p)) (Nat.add ec87256_2610_1_389 ec87256_2610_1_392) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_647 p (ec87256_2610_1_66 p) (ec87256_2610_1_241 p) ec87256_2610_1_389 ec87256_2610_1_392 (ec87256_2610_1_712 p)

private theorem ec87256_2610_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_122 (ec87256_2610_1_328 p) (ec87256_2610_1_526 p) (ec87256_2610_1_714 p)

private theorem ec87256_2610_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_122 (ec87256_2610_1_328 p) (ec87256_2610_1_526 p) (ec87256_2610_1_714 p)

private theorem ec87256_2610_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_122 (ec87256_2610_1_526 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_122 (ec87256_2610_1_328 p) (ec87256_2610_1_526 p) (ec87256_2610_1_714 p)

private theorem ec87256_2610_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_60 (ec87256_2610_1_225 p) (ec87256_2610_1_475 p) (ec87256_2610_1_722 p)

private theorem ec87256_2610_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_60 (ec87256_2610_1_475 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_60 (ec87256_2610_1_225 p) (ec87256_2610_1_475 p) (ec87256_2610_1_722 p)

private theorem ec87256_2610_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_225 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_60 (ec87256_2610_1_225 p) (ec87256_2610_1_475 p) (ec87256_2610_1_722 p)

private theorem ec87256_2610_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_548 ec87256_2610_1_554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_548 ec87256_2610_1_554 Bool.false Bool.false (ec87256_2610_1_716 p)

private theorem ec87256_2610_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_2610_1_237 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_240 p) ec87256_2610_1_254) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_310 ec87256_2610_1_473) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_616 p (ec87256_2610_1_237 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_240 p) ec87256_2610_1_254) ec87256_2610_1_310 ec87256_2610_1_473 (ec87256_2610_1_605 p ec87256_2610_1_74 (ec87256_2610_1_237 p) (ec87256_2610_1_397 p) (ec87256_2610_1_661 p)) (ec87256_2610_1_610 p (ec87256_2610_1_240 p) ec87256_2610_1_254 ec87256_2610_1_339 ec87256_2610_1_307 (ec87256_2610_1_607 p ec87256_2610_1_175 (ec87256_2610_1_240 p) (ec87256_2610_1_561 p) (ec87256_2610_1_657 p)) (ec87256_2610_1_611 p ec87256_2610_1_239 ec87256_2610_1_300 (nat_lit 1) (ec87256_2610_1_607 p ec87256_2610_1_31 ec87256_2610_1_239 (ec87256_2610_1_249 p) (ec87256_2610_1_663 p))))

private theorem ec87256_2610_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_66 p) (ec87256_2610_1_241 p)) ec87256_2610_1_523 → @Eq Real (ec87256_2610_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_66 p) (ec87256_2610_1_241 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_380 ec87256_2610_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_642 p (ec87256_2610_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_66 p) (ec87256_2610_1_241 p)) ec87256_2610_1_380 ec87256_2610_1_523 (ec87256_2610_1_720 p)

private theorem ec87256_2610_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_490 p) (Nat.add ec87256_2610_1_139 ec87256_2610_1_185) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2610_1_490 p) ec87256_2610_1_89 ec87256_2610_1_356 ec87256_2610_1_139 ec87256_2610_1_185 (ec87256_2610_1_495 p ec87256_2610_1_59 ec87256_2610_1_113 (nat_lit 5865) (ec87256_2610_1_492 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec87256_2610_1_602 p))) (ec87256_2610_1_496 p ec87256_2610_1_345 ec87256_2610_1_158 (nat_lit 256) (ec87256_2610_1_494 p ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146 (ec87256_2610_1_578 p))) ec87256_2610_1_715

private theorem ec87256_2610_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_503 ec87256_2610_1_488) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_503 ec87256_2610_1_488 Bool.false Bool.false (ec87256_2610_1_614 p ec87256_2610_1_499 Bool.false (nat_lit 99) (ec87256_2610_1_615 p (ec87256_2610_1_244 p) (ec87256_2610_1_275 p) ec87256_2610_1_368 ec87256_2610_1_350 (ec87256_2610_1_605 p ec87256_2610_1_215 (ec87256_2610_1_244 p) (ec87256_2610_1_580 p) (ec87256_2610_1_653 p)) (ec87256_2610_1_607 p ec87256_2610_1_194 (ec87256_2610_1_275 p) (ec87256_2610_1_573 p) (ec87256_2610_1_656 p)) (ec87256_2610_1_260 p))) (ec87256_2610_1_614 p ec87256_2610_1_480 Bool.false (nat_lit 6553599) (ec87256_2610_1_615 p (ec87256_2610_1_124 p) (ec87256_2610_1_263 p) ec87256_2610_1_287 ec87256_2610_1_382 (ec87256_2610_1_612 p (ec87256_2610_1_67 p) ec87256_2610_1_276 (nat_lit 10000) (ec87256_2610_1_605 p (nat_lit 1) (ec87256_2610_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699611162218800)) (ec87256_2610_1_667 p))) (ec87256_2610_1_607 p ec87256_2610_1_236 (ec87256_2610_1_263 p) (ec87256_2610_1_597 p) (ec87256_2610_1_608 p)) (ec87256_2610_1_209 p)))

private theorem ec87256_2610_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_490 p) ec87256_2610_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_490 p) (Nat.add ec87256_2610_1_274 ec87256_2610_1_293) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2610_1_490 p) ec87256_2610_1_274 ec87256_2610_1_293 Bool.true Bool.false (ec87256_2610_1_729 p)

private theorem ec87256_2610_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_39 (ec87256_2610_1_242 p) (ec87256_2610_1_361 p) (ec87256_2610_1_724 p)

private theorem ec87256_2610_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_39 (ec87256_2610_1_242 p) (ec87256_2610_1_361 p) (ec87256_2610_1_724 p)

private theorem ec87256_2610_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_39 (ec87256_2610_1_361 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_39 (ec87256_2610_1_242 p) (ec87256_2610_1_361 p) (ec87256_2610_1_724 p)

private theorem ec87256_2610_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) ec87256_2610_1_88 ec87256_2610_1_352 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_225 p) ec87256_2610_1_88) (Nat.add ec87256_2610_1_371 ec87256_2610_1_352) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_647 p (ec87256_2610_1_225 p) ec87256_2610_1_88 ec87256_2610_1_371 ec87256_2610_1_352 (ec87256_2610_1_723 p)

private theorem ec87256_2610_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_242 p) ec87256_2610_1_366 → @Eq Real (ec87256_2610_1_242 p) (ec87256_2610_1_225 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_372 ec87256_2610_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_648 p (ec87256_2610_1_225 p) (ec87256_2610_1_242 p) ec87256_2610_1_372 ec87256_2610_1_366 (ec87256_2610_1_725 p)

private theorem ec87256_2610_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) ec87256_2610_1_5 ec87256_2610_1_142 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_636 p ec87256_2610_1_5 (ec87256_2610_1_267 p) ec87256_2610_1_142 (ec87256_2610_1_734 p)

private theorem ec87256_2610_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (ec87256_2610_1_267 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 ec87256_2610_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p ec87256_2610_1_5 (ec87256_2610_1_267 p) ec87256_2610_1_142 (ec87256_2610_1_734 p)

private theorem ec87256_2610_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_2610_1_267 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 ec87256_2610_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p ec87256_2610_1_5 (ec87256_2610_1_267 p) ec87256_2610_1_142 (ec87256_2610_1_734 p)

private theorem ec87256_2610_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_328 p) ec87256_2610_1_384 → @LT.lt Real Real.instLT (ec87256_2610_1_242 p) (ec87256_2610_1_328 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_365 ec87256_2610_1_384) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_643 p (ec87256_2610_1_242 p) (ec87256_2610_1_328 p) ec87256_2610_1_365 ec87256_2610_1_384 (ec87256_2610_1_733 p)

private theorem ec87256_2610_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_2610_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_635 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003422998303685258588717072)) (ec87256_2610_1_737 p)

private theorem ec87256_2610_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) ec87256_2610_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_637 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003422998303685258588717072)) (ec87256_2610_1_737 p)

private theorem ec87256_2610_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_264 p) ec87256_2610_1_414 → @Eq Real (ec87256_2610_1_267 p) (ec87256_2610_1_264 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_349 ec87256_2610_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_642 p (ec87256_2610_1_267 p) (ec87256_2610_1_264 p) ec87256_2610_1_349 ec87256_2610_1_414 (ec87256_2610_1_739 p)

private theorem ec87256_2610_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_490 p) (Nat.add ec87256_2610_1_274 ec87256_2610_1_293) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_731 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_2610_1_490 p) ec87256_2610_1_278 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_2610_1_490 p) ec87256_2610_1_345 (ec87256_2610_1_63 p) ec87256_2610_1_135 ec87256_2610_1_189 (ec87256_2610_1_492 p ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146 (ec87256_2610_1_578 p)) (ec87256_2610_1_494 p ec87256_2610_1_36 (ec87256_2610_1_63 p) ec87256_2610_1_407 (ec87256_2610_1_493 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec87256_2610_1_336 (ec87256_2610_1_48 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec87256_2610_1_652)))

private theorem ec87256_2610_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p))) (Nat.mul (nat_lit 2) ec87256_2610_1_448) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (Nat.add (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec87256_2610_1_448) ec87256_2610_1_371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) s → @LE.le Real Real.instLE (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p)) ec87256_2610_1_371 (Nat.mul (nat_lit 2) ec87256_2610_1_448) (ec87256_2610_1_723 p)

private theorem ec87256_2610_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_2610_1_59) (Nat.mul (nat_lit 1048576) ec87256_2610_1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_644 p ec87256_2610_1_59 ec87256_2610_1_343 (nat_lit 1048576) (ec87256_2610_1_742 p)

private theorem ec87256_2610_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec87256_2610_1_59)) (Nat.mul (nat_lit 18446744073709551616) ec87256_2610_1_338) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_640 p ec87256_2610_1_59 ec87256_2610_1_338 (nat_lit 18446744073709551616) (ec87256_2610_1_741 p)

private theorem ec87256_2610_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_2610_1_269 p) (ec87256_2610_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_450 ec87256_2610_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_641 p (ec87256_2610_1_269 p) (ec87256_2610_1_67 p) ec87256_2610_1_450 ec87256_2610_1_404 (ec87256_2610_1_635 p ec87256_2610_1_271 (ec87256_2610_1_269 p) (ec87256_2610_1_620 p) (ec87256_2610_1_665 p)) (ec87256_2610_1_680 p)

private theorem ec87256_2610_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_450 ec87256_2610_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_748 p (ec87256_2610_1_423 p)

private theorem ec87256_2610_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_506 ec87256_2610_1_452) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_506 ec87256_2610_1_452 Bool.false Bool.false (ec87256_2610_1_614 p ec87256_2610_1_500 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec87256_2610_1_604 p) (ec87256_2610_1_240 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec87256_2610_1_27 p)) ec87256_2610_1_344 ec87256_2610_1_381 (ec87256_2610_1_605 p ec87256_2610_1_175 (ec87256_2610_1_240 p) (ec87256_2610_1_561 p) (ec87256_2610_1_657 p)) (ec87256_2610_1_611 p (ec87256_2610_1_27 p) ec87256_2610_1_370 (nat_lit 5) (ec87256_2610_1_654 p)) (ec87256_2610_1_26 p ec87256_2610_1_37 ((by decide +kernel))).2.2.1)) (ec87256_2610_1_688 p)

private theorem ec87256_2610_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add (nat_lit 0) ec87256_2610_1_343) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_643 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_59 (nat_lit 0) ec87256_2610_1_343 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_2610_1_638 p)) (ec87256_2610_1_742 p)

private theorem ec87256_2610_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add (nat_lit 0) ec87256_2610_1_343) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_751 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec87256_2610_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (ec87256_2610_1_243 p) ec87256_2610_1_459 → @LT.lt Real Real.instLT ec87256_2610_1_84 (ec87256_2610_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_353 ec87256_2610_1_459) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_643 p ec87256_2610_1_84 (ec87256_2610_1_243 p) ec87256_2610_1_353 ec87256_2610_1_459 (ec87256_2610_1_747 p)

private theorem ec87256_2610_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_89 (ec87256_2610_1_103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_116 (ec87256_2610_1_469 p) (Nat.add ec87256_2610_1_274 ec87256_2610_1_293) ec87256_2610_1_89 (ec87256_2610_1_103 p) ec87256_2610_1_143 (Nat.mul (nat_lit 256) ec87256_2610_1_177) (ec87256_2610_1_496 p ec87256_2610_1_59 ec87256_2610_1_104 (nat_lit 5865) (ec87256_2610_1_494 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec87256_2610_1_602 p))) (ec87256_2610_1_495 p (ec87256_2610_1_63 p) ec87256_2610_1_177 (nat_lit 256) (ec87256_2610_1_492 p ec87256_2610_1_36 (ec87256_2610_1_63 p) ec87256_2610_1_407 (ec87256_2610_1_493 p))) (nat_lit 0) ((by decide +kernel)) (ec87256_2610_1_744 p)

private theorem ec87256_2610_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 257698037759993)) ec87256_2610_1_541) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_541 Bool.false (nat_lit 257698037759993) (ec87256_2610_1_749 p)

private theorem ec87256_2610_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 4753689750855749575147782444941311)) ec87256_2610_1_347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_347 Bool.true (nat_lit 4753689750855749575147782444941311) (ec87256_2610_1_752 p)

private theorem ec87256_2610_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) (Nat.add ec87256_2610_1_153 ec87256_2610_1_197) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_2610_1_458 p) ec87256_2610_1_89 (ec87256_2610_1_103 p) ec87256_2610_1_153 ec87256_2610_1_197 (ec87256_2610_1_461 p ec87256_2610_1_59 ec87256_2610_1_119 (nat_lit 5865) (ec87256_2610_1_454 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec87256_2610_1_596 p))) (ec87256_2610_1_462 p (ec87256_2610_1_63 p) ec87256_2610_1_186 (nat_lit 256) (ec87256_2610_1_456 p ec87256_2610_1_46 (ec87256_2610_1_63 p) (ec87256_2610_1_355 p) (ec87256_2610_1_455 p))) (ec87256_2610_1_754 p)

private theorem ec87256_2610_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_319 ec87256_2610_1_451) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_319 ec87256_2610_1_451 Bool.true Bool.true (ec87256_2610_1_614 p ec87256_2610_1_294 Bool.true (nat_lit 1208925819614629174706071142329) (ec87256_2610_1_613 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_59 (nat_lit 0) ec87256_2610_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_2610_1_604 p)) (ec87256_2610_1_666 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec87256_2610_1_698 p)

private theorem ec87256_2610_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) (Nat.mul (Nat.succ (nat_lit 299)) ec87256_2610_1_288) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_460 p ec87256_2610_1_288 Bool.true (nat_lit 299) (ec87256_2610_1_757 p)

private theorem ec87256_2610_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) ec87256_2610_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) (Nat.add ec87256_2610_1_304 ec87256_2610_1_303) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_2610_1_458 p) ec87256_2610_1_304 ec87256_2610_1_303 Bool.true Bool.false (ec87256_2610_1_759 p)

private theorem ec87256_2610_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_369 ec87256_2610_1_513) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_369 ec87256_2610_1_513 Bool.true Bool.false (ec87256_2610_1_756 p)

private theorem ec87256_2610_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_543 ec87256_2610_1_555) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_543 ec87256_2610_1_555 Bool.false Bool.false (ec87256_2610_1_755 p)

private theorem ec87256_2610_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_458 p) (Nat.add ec87256_2610_1_304 ec87256_2610_1_303) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_760 p (ec87256_2610_1_460 p ec87256_2610_1_283 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_2610_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_2610_1_63 p)) (ec87256_2610_1_262 p) ec87256_2610_1_196 ec87256_2610_1_140 (ec87256_2610_1_461 p (ec87256_2610_1_63 p) ec87256_2610_1_184 (nat_lit 300) (ec87256_2610_1_454 p ec87256_2610_1_46 (ec87256_2610_1_63 p) (ec87256_2610_1_355 p) (ec87256_2610_1_455 p))) (ec87256_2610_1_456 p ec87256_2610_1_8 (ec87256_2610_1_262 p) ec87256_2610_1_141 (ec87256_2610_1_571 p)) (ec87256_2610_1_207 p).2.1))

private theorem ec87256_2610_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_241 p) (ec87256_2610_1_227 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_393 ec87256_2610_1_445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_711 p (ec87256_2610_1_637 p ec87256_2610_1_253 (ec87256_2610_1_227 p) (ec87256_2610_1_603 p) (ec87256_2610_1_668 p))

private theorem ec87256_2610_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_393 ec87256_2610_1_445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_764 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_2610_1_227 p)).2

private theorem ec87256_2610_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_86 (ec87256_2610_1_280 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p) (Nat.add ec87256_2610_1_304 ec87256_2610_1_303) ec87256_2610_1_86 (ec87256_2610_1_280 p) (Nat.mul (nat_lit 439875) ec87256_2610_1_111) (Nat.mul (nat_lit 64) ec87256_2610_1_157) (ec87256_2610_1_462 p ec87256_2610_1_59 ec87256_2610_1_111 (nat_lit 439875) (ec87256_2610_1_456 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec87256_2610_1_596 p))) (ec87256_2610_1_461 p (ec87256_2610_1_262 p) ec87256_2610_1_157 (nat_lit 64) (ec87256_2610_1_454 p ec87256_2610_1_8 (ec87256_2610_1_262 p) ec87256_2610_1_141 (ec87256_2610_1_571 p))) (nat_lit 3) ((by decide +kernel)) (ec87256_2610_1_763 p)

private theorem ec87256_2610_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_244 p) ec87256_2610_1_88) (Nat.add ec87256_2610_1_467 ec87256_2610_1_352) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_647 p (ec87256_2610_1_244 p) ec87256_2610_1_88 ec87256_2610_1_467 ec87256_2610_1_352 (ec87256_2610_1_637 p ec87256_2610_1_309 (ec87256_2610_1_244 p) (ec87256_2610_1_630 p) (ec87256_2610_1_655 p)) (ec87256_2610_1_746 p)

private theorem ec87256_2610_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 1)) ec87256_2610_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_535 Bool.false (nat_lit 1) (ec87256_2610_1_765 p)

private theorem ec87256_2610_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_264 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2610_1_67 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_409 ec87256_2610_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_678 p (ec87256_2610_1_690 p)

private theorem ec87256_2610_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_409 ec87256_2610_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_769 p (ec87256_2610_1_77 p ec87256_2610_1_38 ((by decide +kernel))).2.2.1

private theorem ec87256_2610_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.add ec87256_2610_1_180 ec87256_2610_1_229) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_525 p ec87256_2610_1_86 (ec87256_2610_1_280 p) ec87256_2610_1_180 ec87256_2610_1_229 (ec87256_2610_1_522 p ec87256_2610_1_59 ec87256_2610_1_152 (nat_lit 439875) (ec87256_2610_1_519 p (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec87256_2610_1_629 p))) (ec87256_2610_1_521 p (ec87256_2610_1_262 p) ec87256_2610_1_210 (nat_lit 64) (ec87256_2610_1_516 p ec87256_2610_1_62 (ec87256_2610_1_262 p) ec87256_2610_1_400 (ec87256_2610_1_520 p))) (ec87256_2610_1_766 p)

private theorem ec87256_2610_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.mul (Nat.succ (nat_lit 9)) ec87256_2610_1_325) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_524 p ec87256_2610_1_325 Bool.true (nat_lit 9) (ec87256_2610_1_771 p)

private theorem ec87256_2610_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) ec87256_2610_1_208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.add ec87256_2610_1_337 ec87256_2610_1_208) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_527 p ec87256_2610_1_337 ec87256_2610_1_208 Bool.true Bool.true (ec87256_2610_1_772 p)

private theorem ec87256_2610_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 1)) ec87256_2610_1_538) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_538 Bool.false (nat_lit 1) (ec87256_2610_1_770 p)

private theorem ec87256_2610_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.add ec87256_2610_1_337 ec87256_2610_1_208) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_773 p (ec87256_2610_1_524 p ec87256_2610_1_171 Bool.true (nat_lit 4370077) (ec87256_2610_1_525 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_59 (nat_lit 0) ec87256_2610_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_2610_1_517 p)) (ec87256_2610_1_632 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec87256_2610_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_263 p) (ec87256_2610_1_124 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_415 ec87256_2610_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_699 p (ec87256_2610_1_693 p)

private theorem ec87256_2610_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_415 ec87256_2610_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_776 p (ec87256_2610_1_209 p)

private theorem ec87256_2610_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_84 (ec87256_2610_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_353 ec87256_2610_1_459) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_753 p (ec87256_2610_1_637 p ec87256_2610_1_285 (ec87256_2610_1_243 p) (ec87256_2610_1_625 p) (ec87256_2610_1_662 p))

private theorem ec87256_2610_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_548 ec87256_2610_1_554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_726 p (ec87256_2610_1_645 p ec87256_2610_1_551 Bool.false (nat_lit 393215) (ec87256_2610_1_648 p (ec87256_2610_1_244 p) (ec87256_2610_1_275 p) ec87256_2610_1_468 ec87256_2610_1_464 (ec87256_2610_1_635 p ec87256_2610_1_309 (ec87256_2610_1_244 p) (ec87256_2610_1_630 p) (ec87256_2610_1_655 p)) (ec87256_2610_1_637 p ec87256_2610_1_297 (ec87256_2610_1_275 p) (ec87256_2610_1_626 p) (ec87256_2610_1_658 p)) (ec87256_2610_1_260 p)))

private theorem ec87256_2610_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 25769803775)) ec87256_2610_1_533) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_533 Bool.false (nat_lit 25769803775) (ec87256_2610_1_777 p)

private theorem ec87256_2610_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_478 ec87256_2610_1_566) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_675 p (ec87256_2610_1_730 p)

private theorem ec87256_2610_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_537 ec87256_2610_1_540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_537 ec87256_2610_1_540 Bool.false Bool.false (ec87256_2610_1_780 p)

private theorem ec87256_2610_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (Nat.add (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec87256_2610_1_448) ec87256_2610_1_371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) s → @LE.le Real Real.instLE (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_745 p (ec87256_2610_1_640 p (ec87256_2610_1_227 p) ec87256_2610_1_448 (nat_lit 2) (ec87256_2610_1_635 p ec87256_2610_1_253 (ec87256_2610_1_227 p) (ec87256_2610_1_603 p) (ec87256_2610_1_668 p)))

private theorem ec87256_2610_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (Nat.add (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec87256_2610_1_448) ec87256_2610_1_371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) s → @LE.le Real Real.instLE (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_783 p (nat_lit 0)

private theorem ec87256_2610_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) s → @LE.le Real Real.instLE (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_784 p ((by decide +kernel))

private theorem ec87256_2610_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) Bool.true → @LE.le Real Real.instLE (ec87256_2610_1_225 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2610_1_227 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_785 p Bool.true

private theorem ec87256_2610_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_66 p) (ec87256_2610_1_241 p)) (Nat.add ec87256_2610_1_389 ec87256_2610_1_392) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_719 p (ec87256_2610_1_703 p)

private theorem ec87256_2610_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_497 ec87256_2610_1_560) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_497 ec87256_2610_1_560 Bool.false Bool.false (ec87256_2610_1_614 p ec87256_2610_1_491 Bool.false (nat_lit 99) (ec87256_2610_1_615 p (ec87256_2610_1_57 p) (ec87256_2610_1_237 p) ec87256_2610_1_385 ec87256_2610_1_311 (ec87256_2610_1_612 p (ec87256_2610_1_27 p) ec87256_2610_1_373 (nat_lit 6) (ec87256_2610_1_605 p ec87256_2610_1_221 (ec87256_2610_1_27 p) (ec87256_2610_1_593 p) (ec87256_2610_1_650 p))) (ec87256_2610_1_607 p ec87256_2610_1_74 (ec87256_2610_1_237 p) (ec87256_2610_1_397 p) (ec87256_2610_1_661 p)) (ec87256_2610_1_192 p))) (ec87256_2610_1_750 p)

private theorem ec87256_2610_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_267 p) (ec87256_2610_1_264 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_349 ec87256_2610_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_743 p (ec87256_2610_1_673 p)

private theorem ec87256_2610_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_349 ec87256_2610_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_789 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec87256_2610_1_246 p) (ec87256_2610_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec87256_2610_1_38))

private theorem ec87256_2610_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_517 p) (Nat.add ec87256_2610_1_401 ec87256_2610_1_405) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_527 p ec87256_2610_1_401 ec87256_2610_1_405 Bool.true Bool.true (ec87256_2610_1_527 p ec87256_2610_1_220 ec87256_2610_1_327 Bool.false Bool.true (ec87256_2610_1_524 p ec87256_2610_1_205 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_2610_1_517 p) ec87256_2610_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_187 (nat_lit 0) (ec87256_2610_1_519 p ec87256_2610_1_18 ec87256_2610_1_79 ec87256_2610_1_130 (ec87256_2610_1_623 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec87256_2610_1_517 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec87256_2610_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec87256_2610_1_524 p ec87256_2610_1_312 Bool.true (nat_lit 4095) (ec87256_2610_1_525 p ec87256_2610_1_257 ec87256_2610_1_90 ec87256_2610_1_217 ec87256_2610_1_190 (ec87256_2610_1_522 p ec87256_2610_1_239 ec87256_2610_1_202 (nat_lit 10) (ec87256_2610_1_519 p ec87256_2610_1_41 ec87256_2610_1_239 ec87256_2610_1_266 (ec87256_2610_1_594 p))) (ec87256_2610_1_521 p ec87256_2610_1_59 ec87256_2610_1_161 (nat_lit 7) (ec87256_2610_1_632 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340 (Nat.add ec87256_2610_1_131 ec87256_2610_1_106) ec87256_2610_1_257 ec87256_2610_1_90 (Nat.mul (nat_lit 10) ec87256_2610_1_121) (Nat.mul (nat_lit 7) ec87256_2610_1_64) (ec87256_2610_1_383 ec87256_2610_1_239 ec87256_2610_1_121 (nat_lit 10) (ec87256_2610_1_376 ec87256_2610_1_20 ec87256_2610_1_239 ec87256_2610_1_133 ec87256_2610_1_377)) (ec87256_2610_1_386 ec87256_2610_1_59 ec87256_2610_1_64 (nat_lit 7) (ec87256_2610_1_375 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec87256_2610_1_546)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_2610_1_378 ec87256_2610_1_252 ec87256_2610_1_92 ec87256_2610_1_131 ec87256_2610_1_106 (ec87256_2610_1_386 ec87256_2610_1_239 ec87256_2610_1_115 (nat_lit 100) (ec87256_2610_1_375 ec87256_2610_1_20 ec87256_2610_1_239 ec87256_2610_1_133 ec87256_2610_1_377)) (ec87256_2610_1_383 ec87256_2610_1_59 ec87256_2610_1_68 (nat_lit 70) (ec87256_2610_1_376 (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec87256_2610_1_546)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec87256_2610_1_775 p)

private theorem ec87256_2610_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) ec87256_2610_1_595 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_581 ec87256_2610_1_595) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_581 ec87256_2610_1_595 Bool.false Bool.true (ec87256_2610_1_788 p)

private theorem ec87256_2610_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 1)) ec87256_2610_1_515) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_515 Bool.false (nat_lit 1) (ec87256_2610_1_790 p)

private theorem ec87256_2610_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_543 ec87256_2610_1_555) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_762 p (ec87256_2610_1_645 p ec87256_2610_1_553 Bool.false (nat_lit 393215) (ec87256_2610_1_641 p (ec87256_2610_1_275 p) (ec87256_2610_1_27 p) ec87256_2610_1_466 ec87256_2610_1_474 (ec87256_2610_1_635 p ec87256_2610_1_297 (ec87256_2610_1_275 p) (ec87256_2610_1_626 p) (ec87256_2610_1_658 p)) (ec87256_2610_1_637 p ec87256_2610_1_324 (ec87256_2610_1_27 p) (ec87256_2610_1_631 p) (ec87256_2610_1_639 p)) (ec87256_2610_1_406 p)))

private theorem ec87256_2610_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_528 ec87256_2610_1_510) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_528 ec87256_2610_1_510 Bool.false Bool.false (ec87256_2610_1_793 p)

private theorem ec87256_2610_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_320 (ec87256_2610_1_262 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p) (Nat.add ec87256_2610_1_401 ec87256_2610_1_405) ec87256_2610_1_320 (ec87256_2610_1_262 p) (Nat.add ec87256_2610_1_183 ec87256_2610_1_213) (ec87256_2610_1_128 ec87256_2610_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_2610_1_517 p) ec87256_2610_1_79 ec87256_2610_1_251 ec87256_2610_1_183 ec87256_2610_1_213 (ec87256_2610_1_516 p ec87256_2610_1_18 ec87256_2610_1_79 ec87256_2610_1_130 (ec87256_2610_1_623 p)) (ec87256_2610_1_521 p ec87256_2610_1_239 ec87256_2610_1_203 (nat_lit 64) (ec87256_2610_1_516 p ec87256_2610_1_41 ec87256_2610_1_239 ec87256_2610_1_266 (ec87256_2610_1_594 p)))) (ec87256_2610_1_519 p ec87256_2610_1_62 (ec87256_2610_1_262 p) ec87256_2610_1_400 (ec87256_2610_1_520 p)) (nat_lit 639) ((by decide +kernel)) (ec87256_2610_1_791 p)

private theorem ec87256_2610_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_66 p) (ec87256_2610_1_267 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_388 ec87256_2610_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_718 p (ec87256_2610_1_738 p)

private theorem ec87256_2610_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_388 ec87256_2610_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_797 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec87256_2610_1_30 p) (ec87256_2610_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (OAI.NumberTheory.ABC.Effective.Params.Q p) (ec87256_2610_1_228 p) (ec87256_2610_1_14 p).2.2.2.2.2.2.2))

private theorem ec87256_2610_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec87256_2610_1_242 p) (ec87256_2610_1_328 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_365 ec87256_2610_1_384) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_740 p (ec87256_2610_1_721 p)

private theorem ec87256_2610_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec87256_2610_1_243 p) ec87256_2610_1_84 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec87256_2610_1_243 p) ec87256_2610_1_84) (ec87256_2610_1_262 p) ec87256_2610_1_320 (ec87256_2610_1_44 (nat_lit 64) (ec87256_2610_1_243 p) ec87256_2610_1_59 ((ec87256_2610_1_207 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_2610_1_336 (ec87256_2610_1_48 p) ec87256_2610_1_652 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1))) (ec87256_2610_1_796 p)

private theorem ec87256_2610_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_2610_1_84 (ec87256_2610_1_243 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec87256_2610_1_243 p) ec87256_2610_1_84 (ec87256_2610_1_800 p)

private theorem ec87256_2610_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 1)) ec87256_2610_1_508) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_508 Bool.false (nat_lit 1) (ec87256_2610_1_798 p)

private theorem ec87256_2610_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_242 p) (ec87256_2610_1_225 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_372 ec87256_2610_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_736 p (ec87256_2610_1_732 p)

private theorem ec87256_2610_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_372 ec87256_2610_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_803 p (ec87256_2610_1_232 p).2

private theorem ec87256_2610_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 1)) ec87256_2610_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_504 Bool.false (nat_lit 1) (ec87256_2610_1_804 p)

private theorem ec87256_2610_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_2610_1_638 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_225 p) ec87256_2610_1_88) (Nat.add ec87256_2610_1_371 ec87256_2610_1_352) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_735 p (ec87256_2610_1_746 p)

private theorem ec87256_2610_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec87256_2610_1_279 p) (ec87256_2610_1_313 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_402 ec87256_2610_1_534) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_710 p (ec87256_2610_1_767 p)

private theorem ec87256_2610_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_402 ec87256_2610_1_534) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_807 p (ec87256_2610_1_346 p)

private theorem ec87256_2610_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 393215)) ec87256_2610_1_565) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_565 Bool.true (nat_lit 393215) (ec87256_2610_1_808 p)

private theorem ec87256_2610_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_550 ec87256_2610_1_539) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_717 p (ec87256_2610_1_768 p)

private theorem ec87256_2610_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_590 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_585 ec87256_2610_1_590) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_585 ec87256_2610_1_590 Bool.false Bool.false (ec87256_2610_1_810 p)

private theorem ec87256_2610_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_2610_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_66 p) (ec87256_2610_1_241 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_380 ec87256_2610_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_728 p (ec87256_2610_1_787 p)

private theorem ec87256_2610_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_295 ec87256_2610_1_329) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_677 p (ec87256_2610_1_801 p)

private theorem ec87256_2610_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.mul (Nat.succ (nat_lit 65535999999)) ec87256_2610_1_465) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_614 p ec87256_2610_1_465 Bool.true (nat_lit 65535999999) (ec87256_2610_1_813 p)

private theorem ec87256_2610_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2610_1_237 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_225 p) ec87256_2610_1_88) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_441 ec87256_2610_1_502) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_676 p (ec87256_2610_1_806 p)

private theorem ec87256_2610_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_441 ec87256_2610_1_502) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_815 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_2610_1_225 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2610_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 3))).1)

private theorem ec87256_2610_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_588 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_558 ec87256_2610_1_588) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_558 ec87256_2610_1_588 Bool.true Bool.true (ec87256_2610_1_816 p)

private theorem ec87256_2610_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_537 ec87256_2610_1_540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_782 p (ec87256_2610_1_774 p)

private theorem ec87256_2610_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_369 ec87256_2610_1_513) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_761 p (ec87256_2610_1_802 p)

private theorem ec87256_2610_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_591 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_552 ec87256_2610_1_591) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_552 ec87256_2610_1_591 Bool.true Bool.false (ec87256_2610_1_819 p)

private theorem ec87256_2610_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_545 ec87256_2610_1_470) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_695 p (ec87256_2610_1_814 p)

private theorem ec87256_2610_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_353 ec87256_2610_1_459) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_778 p (ec87256_2610_1_801 p)

private theorem ec87256_2610_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.mul (Nat.succ (nat_lit 257698037759993)) ec87256_2610_1_530) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_645 p ec87256_2610_1_530 Bool.true (nat_lit 257698037759993) (ec87256_2610_1_822 p)

private theorem ec87256_2610_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_507 ec87256_2610_1_574) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_609 p ec87256_2610_1_507 ec87256_2610_1_574 Bool.false Bool.true (ec87256_2610_1_614 p ec87256_2610_1_501 Bool.false (nat_lit 99) (ec87256_2610_1_616 p (ec87256_2610_1_275 p) (ec87256_2610_1_27 p) ec87256_2610_1_348 ec87256_2610_1_370 (ec87256_2610_1_605 p ec87256_2610_1_194 (ec87256_2610_1_275 p) (ec87256_2610_1_573 p) (ec87256_2610_1_656 p)) (ec87256_2610_1_654 p) (ec87256_2610_1_406 p))) (ec87256_2610_1_821 p)

private theorem ec87256_2610_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_528 ec87256_2610_1_510) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_795 p (ec87256_2610_1_805 p)

private theorem ec87256_2610_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_572 ec87256_2610_1_579) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_572 ec87256_2610_1_579 Bool.false Bool.false (ec87256_2610_1_825 p)

private theorem ec87256_2610_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_585 ec87256_2610_1_590) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_811 p (ec87256_2610_1_794 p)

private theorem ec87256_2610_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_634 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_627 ec87256_2610_1_634) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_627 ec87256_2610_1_634 Bool.false Bool.true (ec87256_2610_1_827 p)

private theorem ec87256_2610_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_552 ec87256_2610_1_591) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_820 p (ec87256_2610_1_779 p)

private theorem ec87256_2610_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_622 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_619 ec87256_2610_1_622) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_619 ec87256_2610_1_622 Bool.true Bool.false (ec87256_2610_1_829 p)

private theorem ec87256_2610_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_604 p) (Nat.add ec87256_2610_1_581 ec87256_2610_1_595) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_792 p (ec87256_2610_1_824 p)

private theorem ec87256_2610_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_572 ec87256_2610_1_579) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_826 p (ec87256_2610_1_818 p)

private theorem ec87256_2610_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_619 ec87256_2610_1_622) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_830 p (ec87256_2610_1_832 p)

private theorem ec87256_2610_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) ec87256_2610_1_651 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_2610_1_638 p) (Nat.add ec87256_2610_1_649 ec87256_2610_1_651) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_646 p ec87256_2610_1_649 ec87256_2610_1_651 Bool.true Bool.true (ec87256_2610_1_833 p)

private theorem ec87256_2610_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2610_1_318 p) (ec87256_2610_1_230 p)) → @LT.lt Real Real.instLT (ec87256_2610_1_230 p) (ec87256_2610_1_318 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2610_1_318 p) (ec87256_2610_1_230 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec87256_2610_1_318 p) (ec87256_2610_1_230 p) h

private theorem ec87256_2610_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2610_1_318 p) (ec87256_2610_1_230 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2610_1_318 p) (ec87256_2610_1_230 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p) (Nat.add ec87256_2610_1_624 ec87256_2610_1_628) (ec87256_2610_1_609 p ec87256_2610_1_624 ec87256_2610_1_628 Bool.true Bool.true (ec87256_2610_1_609 p ec87256_2610_1_576 ec87256_2610_1_582 Bool.true Bool.false (ec87256_2610_1_609 p ec87256_2610_1_531 ec87256_2610_1_514 Bool.false Bool.true (ec87256_2610_1_614 p ec87256_2610_1_529 Bool.false (nat_lit 99) (ec87256_2610_1_727 p (ec87256_2610_1_44 (nat_lit 1) (ec87256_2610_1_225 p) (ec87256_2610_1_227 p) ((ec87256_2610_1_166 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2610_1_247 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_2610_1_258 p) (ec87256_2610_1_21 p))) (ec87256_2610_1_786 p (ec87256_2610_1_834 p (ec87256_2610_1_828 p (ec87256_2610_1_646 p ec87256_2610_1_589 ec87256_2610_1_618 Bool.true Bool.true (ec87256_2610_1_646 p ec87256_2610_1_512 ec87256_2610_1_568 Bool.true Bool.true (ec87256_2610_1_645 p ec87256_2610_1_509 Bool.true (nat_lit 1) (ec87256_2610_1_799 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec87256_2610_1_230 p) (ec87256_2610_1_318 p) (ec87256_2610_1_835 p h) (ec87256_2610_1_235 p)))) (ec87256_2610_1_809 p)) (ec87256_2610_1_817 p (ec87256_2610_1_646 p ec87256_2610_1_559 ec87256_2610_1_532 Bool.false Bool.true (ec87256_2610_1_645 p ec87256_2610_1_557 Bool.false (nat_lit 1) (ec87256_2610_1_812 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec87256_2610_1_30 p) (ec87256_2610_1_233 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2610_1_230 p) (ec87256_2610_1_318 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_2610_1_230 p) (ec87256_2610_1_235 p)) (ec87256_2610_1_835 p h))))) (ec87256_2610_1_823 p)))))))))) (ec87256_2610_1_758 p)) (ec87256_2610_1_781 p)) (ec87256_2610_1_831 p)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem network_q842_oai (fold : Fold.SimultaneousTransport) (sgn : ∀ j x, |A j x| = 1)
    (strong : P.Strong p.σ.a p.q) :
    Nonempty (Fold.Network p P (y e A)) := by
  apply fold _ _ _ strong
  · intro j
    apply (y_le e A sgn _ e.z_none j).trans
    exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2519_1_170 p) (ec87256_2519_1_133 p)) (ec87256_2519_1_711 p)))
  · intro ℓ j
    apply (y_le e A sgn _ (e.z_some ℓ) j).trans
    exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec87256_2610_1_318 p) (ec87256_2610_1_230 p)) (ec87256_2610_1_836 p)))
  · intro ℓ j
    rw [y, y, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (e.z_congr ℓ x) _

/-! ## Price data -/

end OAI.NumberTheory.ABC.Effective.Assembly
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Assembly.network_q842_oai := @OAI.NumberTheory.ABC.Effective.Assembly.network_q842_oai
