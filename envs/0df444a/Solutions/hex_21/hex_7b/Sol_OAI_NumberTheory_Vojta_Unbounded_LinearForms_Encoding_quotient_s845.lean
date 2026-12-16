-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.quotient_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:50:18.273077+00:00
-- url     : https://prove2.me/submissions/c5a395df-fb96-4e82-af12-e095359cc895

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_a6.hex_40.Def_OAIQ845VU015
import Definitions.hex_b3.hex_2f.Def_OAIQ845VU018
import Theorems.hex_70.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe_s845
import Theorems.hex_49.hex_33.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_s845
import Theorems.hex_c3.hex_90.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe_s845
import Theorems.hex_9d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s845
import Theorems.hex_de.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add_s845
import Theorems.hex_d2.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_s845
import Theorems.hex_f9.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_s845
import Theorems.hex_c0.hex_ec.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_s845
import Theorems.hex_8d.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_s845
import Theorems.hex_8e.hex_b2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_s845
import Theorems.hex_ae.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_s845
import Theorems.hex_40.hex_3f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_s845
import Theorems.hex_d2.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_s845
import Theorems.hex_26.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_s845
import Theorems.hex_df.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s845
import Theorems.hex_56.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s845
import Theorems.hex_55.hex_93.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s845
import Theorems.hex_4a.hex_b1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s845
import Theorems.hex_af.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s845
import Theorems.hex_e3.hex_4e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s845
import Theorems.hex_04.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s845
import Theorems.hex_b9.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s845
import Theorems.hex_a6.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s845
import Theorems.hex_63.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s845
import Theorems.hex_c7.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s845
import Theorems.hex_2f.hex_df.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s845
import Theorems.hex_e6.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s845
import Theorems.hex_96.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s845
import Theorems.hex_2e.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s845
import Theorems.hex_b5.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s845
import Theorems.hex_9f.hex_a4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s845
import Theorems.hex_67.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s845
import Theorems.hex_a0.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s845
import Theorems.hex_6f.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe_s845
import Theorems.hex_54.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s845
import Theorems.hex_4a.hex_27.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s845
import Theorems.hex_d3.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s845
import Theorems.hex_5f.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt_s845
import Theorems.hex_63.hex_59.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_s845
import Theorems.hex_15.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_s845
import Theorems.hex_f7.hex_4c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_s845
import Theorems.hex_7a.hex_58.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_02.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_22.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_s845
import Theorems.hex_3a.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_s845
import Theorems.hex_b7.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_s845
import Theorems.hex_2f.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_s845
import Theorems.hex_81.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_s845
import Theorems.hex_d8.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s845
import Theorems.hex_a5.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s845
import Theorems.hex_58.hex_1f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s845
import Theorems.hex_3e.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s845
import Theorems.hex_29.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s845
import Theorems.hex_f6.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add_s845
import Theorems.hex_e3.hex_86.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul_s845
import Theorems.hex_f6.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845
import Theorems.hex_b4.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules_s845
import Theorems.hex_92.hex_3d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_s845
import Theorems.hex_fb.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s845
import Theorems.hex_06.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_s845
import Theorems.hex_bb.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s845
import Theorems.hex_ad.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s845
import Theorems.hex_d6.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s845
import Theorems.hex_e7.hex_a3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s845
import Theorems.hex_7e.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLt_s845
import Theorems.hex_d7.hex_68.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_Modest_sub_s845
import Theorems.hex_4a.hex_de.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_place_sub_s845

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

private theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem weak_le (b : Bool) (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ L b y) :
    L b x ≤ L b y := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e, L_eq] using hy
  · exact L_le p h

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ845VU.Transcendence_Packing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing in a finite-dimensional real normed space

Finitary versions convenient in estimates.
-/

section
namespace OAI.NumberTheory.Transcendence.Packing

open _root_.MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} {r R : ℝ}

/-- A finite packing in a closed ball. -/
theorem card_le (hr : 0 < r) (hR : 0 ≤ R) (s : Finset α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : (s : Set α).Pairwise fun x y => r ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := addHaar
  have : ProperSpace E := FiniteDimensional.proper_real E
  have vol (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball x t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball 0 1) := by
    simp [Measure.real, μ.addHaar_ball_of_pos x ht, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have sub : ⋃ x ∈ s, Metric.ball (f x) (r / 2) ⊆ Metric.ball c (r / 2 + R) :=
    Set.iUnion₂_subset fun x hx y hy =>
      (dist_triangle y (f x) c).trans_lt (add_lt_add_of_lt_of_le hy (hb x hx))
  have h := measureReal_mono (μ := μ) sub
  have disj : (s : Set α).PairwiseDisjoint (fun x => Metric.ball (f x) (r / 2)) :=
    fun _ hx _ hy hn => Metric.ball_disjoint_ball (by rw [add_halves]; exact hs hx hy hn)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball),
    vol _ _ (by positivity)] at h
  simp_rw [fun x => vol x (r/2) (by positivity)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < μ.real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' (by finiteness)
  rw [show r / 2 + R = (1 + 2 * R / r) * (r / 2) by field_simp, mul_pow] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hv) (by positivity)

end OAI.NumberTheory.Transcendence.Packing
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [OAI.ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

variable (k p)

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Translate

variable (a b : σ → R)

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]

end Weighted

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace MvPolynomial

/-! ## Norm bounds for evaluation. -/

variable {σ τ R S : Type*}

section Weighted

variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}

/-- Evaluation is bounded by the ℓ¹ seminorm at any polyradius bounding images of variables.
Does not require the given seminorms to be normalized. -/
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)

lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)

lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)

end Weighted

variable [SeminormedCommRing R] [SeminormedCommRing S]

variable {B : ℝ}

lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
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

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm

variable [Finite σ]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independent Taylor coefficients

Over a field, interpolation on values implies interpolation of jets after a controlled
increase in degree. Extract monomials whose jets form a basis. Consequently, at the point
provided by `generators`, jets on suitable monomials are linearly independent over ℤ.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}

/-! ## Quotient by the jet ideal -/

lemma trunc_eq_iff (hs : 0 < s) (p q : MvPolynomial ι R) :
    trunc s p = trunc s q ↔ coeffVec (s - 1) p = coeffVec (s - 1) q := by
  rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
  simp only [coeff_sub, sub_eq_zero]
  constructor
  · exact fun h => funext fun α => h _ (lt_of_le_of_lt α.le (by omega))
  · exact fun h α hα => congrFun h ⟨α, by omega⟩

lemma trunc_pow {p : MvPolynomial ι R} (hp : constantCoeff p = 0) (s : ℕ) :
    trunc s (p ^ s) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.pow_mem_pow ?_ _
  rw [← pow_one (idealOfVars ι R), mem_pow_idealOfVars_iff']
  intro α h
  have : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using h
  subst α
  exact hp

/-! ## Sparse polynomials -/

section

variable [Fintype κ] (idx : κ → Mon ι m)

lemma deg_sparse (x : κ → R) : (sparse idx x).totalDegree ≤ m :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans (idx j).le

lemma map_sparse (f : R →+* S) (x : κ → R) :
    map f (sparse idx x) = sparse idx (f ∘ x) := by simp [sparse]

lemma eval_sparse (x : κ → R) (z : κ → ι → R) (i : κ) :
    eval (z i) (sparse idx x) = (evalMat idx z *ᵥ x) i := by
  rw [sparse, map_sum]
  exact Finset.sum_congr rfl fun j _ => eval_monomial.trans (mul_comm ..)

end

/-! ## Interpolation -/

variable {idx : κ → Mon ι m}

section

variable [Fintype κ] [DecidableEq κ] {z : κ → ι → R}

/-- Polynomial indicating a single point to order `s`. -/
lemma exists_indicator (hz : IsUnit (evalMat idx z)) (s : ℕ) (j : κ) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) ∧
      ∀ i, trunc s (translate (z i) p) = if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hz
    (fun i => if i = j then 1 else 0)
  let e := sparse idx x
  refine ⟨1 - (1 - e ^ s) ^ s, ?_, ?_⟩
  · have bound (q : MvPolynomial ι R) (n) (h : q.totalDegree ≤ n) :
        (1 - q ^ s).totalDegree ≤ s * n :=
      (totalDegree_sub ..).trans (max_le (by simp)
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ h)))
    exact bound _ _ (bound _ _ (deg_sparse ..))
  · intro i
    have he : constantCoeff (translate (z i) e) = if i = j then 1 else 0 := by
      rw [constantCoeff_translate, eval_sparse, hx]
    simp only [map_sub (translate (z i)), map_one (translate (z i)), map_pow (translate (z i))]
    rw [map_sub, map_one]
    split_ifs at he ⊢
    · rw [trunc_pow, sub_zero]
      rw [map_sub, map_one, map_pow, he, one_pow, sub_self]
    · rw [map_pow, map_sub, map_one, trunc_pow he, sub_zero, one_pow, sub_self]

/-- Interpolate arbitrary jets. -/
lemma interpolate [Finite ι] (hz : IsUnit (evalMat idx z)) (hs : 0 < s)
    (y : κ → Mon ι (s - 1) → R) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) + s ∧
      ∀ i, coeffVec (s - 1) (translate (z i) p) = y i := by
  choose e de he using exists_indicator hz s
  refine ⟨∑ j, e j * translate (-z j) (fromCoeffs (y j)), ?_, fun i => ?_⟩
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans
      (add_le_add (de j) ((totalDegree_translate_le ..).trans ?_))
    exact (totalDegree_fromCoeffs _).trans (Nat.sub_le ..)
  · refine Eq.trans ?_ (coeffVec_fromCoeffs _)
    rw [← trunc_eq_iff hs]
    simp [he, translate_translate]

end

lemma jetMat_sparse [Fintype ν] (s : ℕ) (q : ν → Mon ι m) (x : ν → R)
    (z : κ → ι → R) (i : κ) (α : Mon ι (s - 1)) :
    coeffVec _ (translate (z i) (sparse q x)) α = (jetMat s q z *ᵥ x) (i, α) := by
  rw [sparse, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show monomial (q j).val (x j) = x j • monomial (q j).val (1 : R)
      by simp [smul_monomial],
    map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm ..

variable {K : Type*} [Field K]

lemma jetMat_minor [Fintype κ] [DecidableEq κ] [Finite ι] [DecidableEq ι]
    {z : κ → ι → K} (hz : IsUnit (evalMat idx z)) (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s), IsUnit (jetMat s q z) := by
  let M := s * (s * m) + s
  let A := jetMat (m := M) s id z
  have surj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨p, dp, hp⟩ := interpolate hz hs (fun i α => y (i, α))
    refine ⟨coeffVec M p, ?_⟩
    funext ⟨i, α⟩
    have he : sparse id (coeffVec M p) = p := fromCoeffs_coeffVec dp
    unfold A
    rw [← jetMat_sparse, he, hp]
  have hrank : A.rank = Fintype.card (κ × Mon ι (s - 1)) := by
    change Function.Surjective A.mulVecLin at surj
    rw [Matrix.rank, LinearMap.range_eq_top.mpr surj]
    simp
  obtain ⟨q, hq⟩ := A.exists_independent_cols hrank.ge
  exact ⟨q, Matrix.linearIndependent_cols_iff_isUnit.mp hq⟩

/-! ## Jet at an integral point -/

lemma expandAt_apply (b : ι → R) (p : MvPolynomial ι ℤ) :
    expandAt b p = translate b (map (Int.castRingHom R) p) := rfl

lemma map_expandAt (f : R →+* S) (b : ι → R) (p : MvPolynomial ι ℤ) :
    map f (expandAt b p) = expandAt (f ∘ b) p := by
  rw [expandAt_apply, expandAt_apply, map_translate, map_map,
    RingHom.ext_int (f.comp _) (Int.castRingHom S)]

lemma jetAt_apply (s : ℕ) (b : ι → R) (p : MvPolynomial ι ℤ) :
    jetAt s b p = coeffVec (s - 1) (expandAt b p) := rfl

variable [CharZero K] [Fintype κ] [DecidableEq κ] {b : ι → R} {σ : κ → R →+* K}

lemma inj_via_matrix (A : Matrix κ κ K) (hA : IsUnit A) (x y : κ → ℤ)
    (h : A *ᵥ (Int.castRingHom K ∘ x) = A *ᵥ (Int.castRingHom K ∘ y)) :
    x = y := by
  funext i
  exact Int.cast_injective (α := K) (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hA h) i)

/-- Evaluations at `b` are independent. -/
lemma injective_value_sparse (hz : IsUnit (evalMat idx fun i => σ i ∘ b)) :
    Function.Injective (fun x => constantCoeff (expandAt b (sparse idx x))) := by
  intro x y h
  apply inj_via_matrix _ hz
  funext i
  rw [← eval_sparse, ← eval_sparse]
  have hh := congrArg (σ i) h
  simp only [← constantCoeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, constantCoeff_translate, map_sparse] using hh

/-- Sufficiently many independent jet evaluations. -/
lemma injective_jet_sparse [Finite ι] (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s),
      Function.Injective (fun x => jetAt s b (sparse q x)) := by
  classical
  obtain ⟨q, hq⟩ := jetMat_minor hz hs
  refine ⟨q, fun x y h => inj_via_matrix _ hq x y ?_⟩
  funext ⟨i, α⟩
  rw [← jetMat_sparse, ← jetMat_sparse]
  have hh := congrArg (σ i) (congrFun h α)
  simp only [jetAt_apply, coeffVec_apply, ← coeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, map_sparse, coeffVec_apply] using hh

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallQuotient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A quotient with small coefficients

We want integer polynomials `P` and `Q` with `Q/P` having Taylor coefficients
matching a given integral constant up to the desired order. The packing argument
allows a bigger box for the coefficients of `Q` than for `P`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : Type*} [Field L] [NumberField L]

local notation "d" => Module.finrank ℚ L

/-! ## Collision lemma -/

section
open scoped Classical

open NumberField.mixedEmbedding in
lemma norm_mixed_le_iff (x : L) (B : ℝ) :
    ‖mixedEmbedding L x‖ ≤ B ↔ ∀ v : InfinitePlace L, v x ≤ B := by
  simp [norm_eq_sup'_normAtPlace, normAtPlace_apply]

lemma one_le_dist_mixed {x y : 𝓞 L} (h : x ≠ y) :
    1 ≤ dist (mixedEmbedding L (x : L)) (mixedEmbedding L (y : L)) := by
  change 1 ≤ dist (mixedEmbedding L (algebraMap (𝓞 L) L x))
    (mixedEmbedding L (algebraMap (𝓞 L) L y))
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (sub_ne_zero.mpr h)
  exact hσ.trans ((norm_mixed_le_iff ..).mp le_rfl (InfinitePlace.mk σ))

lemma packing {A I : Type*} [Fintype A] [Fintype I] (f : A → I → 𝓞 L)
    (hf : Function.Injective f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ a i (v : InfinitePlace L), v (f a i : L) ≤ B) :
    (Fintype.card A : ℝ) ≤ (1 + 2 * B) ^ (Fintype.card I * d) := by
  let g a i := mixedEmbedding L (f a i : L)
  have bound (a : A) (_ : a ∈ Finset.univ) : dist (g a) 0 ≤ B := by
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    exact fun i => (norm_mixed_le_iff ..).mpr (hb a i)
  have sep {a b : A} (hne : a ≠ b) : 1 ≤ dist (g a) (g b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hf.ne hne)
    exact (one_le_dist_mixed hi).trans (dist_le_pi_dist (g a) (g b) i)
  have h := OAI.NumberTheory.Transcendence.Packing.card_le zero_lt_one hB Finset.univ g 0 bound
    (fun _ _ _ _ => sep)
  rw [Module.finrank_pi_fintype, Finset.sum_const, mixedEmbedding.finrank] at h
  simpa using h

end

variable {R S : ℝ}

theorem _root_.ec43541_3918_1_18 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.false Bool.false Bool.false (nat_lit 0)

theorem _root_.ec43541_3918_1_42 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_14) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_3918_1_14 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_3918_1_14 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_14 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec43541_3918_1_14

theorem _root_.ec43541_3918_1_44 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_14) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_3918_1_14 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_3918_1_14 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec43541_3918_1_14 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_3918_1_14 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec43541_3918_1_14

theorem _root_.ec43541_3918_1_47 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_14) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_3918_1_14 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_3918_1_14 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_14 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec43541_3918_1_14

theorem _root_.ec43541_3918_1_49 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_14), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_3918_1_14 s ec43541_3918_1_14 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec43541_3918_1_14

theorem _root_.ec43541_3918_1_50 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_14) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_3918_1_14 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_3918_1_14 s «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec43541_3918_1_14

theorem _root_.ec43541_3918_1_176 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec43541_3918_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec43541_3918_1_28)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_3918_1_137 ec43541_3918_1_28 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 4))

theorem _root_.ec43541_3918_1_196 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_22 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190

theorem _root_.ec43541_3918_1_197 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190 ec43541_3918_1_22 ec43541_3918_1_190 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190

theorem _root_.ec43541_3918_1_198 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_22 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190

theorem _root_.ec43541_3918_1_200 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_3918_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_3918_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec43541_3918_1_199

theorem _root_.ec43541_3918_1_201 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_3918_1_199 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_3918_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec43541_3918_1_199

theorem _root_.ec43541_3918_1_227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190 ec43541_3918_1_8 ec43541_3918_1_100 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190 ec43541_3918_1_8 ec43541_3918_1_145 ec43541_3918_1_100 ec43541_3918_1_197

set_option maxRecDepth 4000000 in
lemma collision {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (p : A → I → 𝓞 L) (q : B → I → 𝓞 L) {E : ℝ}
    (hA : exp (d * R) ≤ Fintype.card A)
    (hB : exp ((d * Fintype.card I : ℕ) * S) ≤ Fintype.card B)
    (hp : ∀ a i (v : InfinitePlace L), v (p a i : L) ≤ exp (S + E))
    (hq : ∀ b i (v : InfinitePlace L), v (q b i : L) ≤ exp (S + E))
    (hi : Function.Injective q) (h : 0 ≤ S + E)
    (hR : Fintype.card I * (E + 4) < R) :
    ∃ a a' b b', a ≠ a' ∧ q b - q b' = p a - p a' := by
  let f (x : A × B) := q x.2 - p x.1
  have hb x i v : (v : InfinitePlace L) (f x i : L) ≤ exp (S + E) + exp (S + E) :=
    (place_sub_s845 ..).trans (add_le_add (hq x.2 i v) (hp x.1 i v))
  have hni : ¬ Function.Injective f := by
    intro hf
    have bound := packing f hf (by positivity) hb
    rw [Fintype.card_prod, Nat.cast_mul] at bound
    refine lt_irrefl _ (lt_of_le_of_lt
      ((mul_le_mul hA hB (exp_pos _).le (by positivity)).trans bound) ?_)
    have step : 1 + 2 * (exp (S + E) + exp (S + E)) ≤ exp (S + E + 4) := by exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (let cse_0 := ec43541_3918_1_32 S E;
let cse_1 := Real.exp cse_0;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 cse_0;
let cse_3 := cse_2.1;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 cse_0 ec43541_3918_1_137;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_0 ec43541_3918_1_137;
let cse_6 := ec43541_3918_1_32 cse_0 ec43541_3918_1_137;
let cse_7 := ec43541_3918_1_21 cse_0 ec43541_3918_1_94;
let cse_8 := Real.exp cse_6;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 cse_6;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_1;
let cse_11 := cse_9.2;
let cse_12 := cse_9.1;
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_8;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 cse_1 cse_1;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_1 cse_1;
let cse_16 := ec43541_3918_1_32 cse_1 cse_1;
let cse_17 := ec43541_3918_1_38 cse_6 cse_7;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_16;
let cse_19 := ec43541_3918_1_7 cse_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_20 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_3918_1_39 ec43541_3918_1_137 cse_17;
let cse_21 := ec43541_3918_1_23 cse_1 cse_19;
let cse_22 := @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec43541_3918_1_134 cse_16;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 28) ec43541_3918_1_67 cse_20;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec43541_3918_1_67 cse_20;
let cse_25 := ec43541_3918_1_42 cse_21;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 28) ec43541_3918_1_67 cse_20;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 28) ec43541_3918_1_67 cse_20;
let cse_28 := ec43541_3918_1_34 cse_21;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 28) ec43541_3918_1_67 cse_20;
let cse_30 := ec43541_3918_1_47 cse_21;
let cse_31 := ec43541_3918_1_49 cse_21;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_24;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_28;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec43541_3918_1_28 cse_22;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec43541_3918_1_28 cse_22;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_22;
let cse_37 := ec43541_3918_1_32 ec43541_3918_1_28 cse_22;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_24;
let cse_39 := ec43541_3918_1_9 cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28));
let cse_40 := ec43541_3918_1_7 cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_28 ec43541_3918_1_93;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_37;
let cse_43 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec43541_3918_1_13 cse_22 ec43541_3918_1_90;
let cse_44 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_3918_1_1 cse_37 ec43541_3918_1_88;
let cse_45 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec43541_3918_1_3 cse_37 ec43541_3918_1_87;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 128) ec43541_3918_1_17 cse_43;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 128) ec43541_3918_1_17 cse_43;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 128) ec43541_3918_1_17 cse_43;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec43541_3918_1_17 cse_43;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_49;
let cse_51 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec43541_3918_1_2 cse_42 ec43541_3918_1_97;
let cse_52 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_5 cse_42 ec43541_3918_1_99;
let cse_53 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec43541_3918_1_24 ec43541_3918_1_51 cse_51;
let cse_54 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_16 ec43541_3918_1_145 cse_52;
let cse_55 := ec43541_3918_1_21 cse_16 cse_39;
let cse_56 := ec43541_3918_1_23 cse_16 cse_40;
let cse_57 := ec43541_3918_1_47 cse_56;
let cse_58 := ec43541_3918_1_49 cse_56;
let cse_59 := ec43541_3918_1_34 cse_56;
let cse_60 := ec43541_3918_1_42 cse_56;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec43541_3918_1_48 ec43541_3918_1_145 cse_53;
let cse_62 := ec43541_3918_1_38 cse_1 cse_55;
let cse_63 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_33 cse_0 cse_54;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 440) ec43541_3918_1_78 cse_61;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 440) ec43541_3918_1_78 cse_61;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 440) ec43541_3918_1_78 cse_61;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 440) ec43541_3918_1_78 cse_61;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 440) ec43541_3918_1_78 cse_61;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_67;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_67;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_67;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_67;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_67;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 28) ec43541_3918_1_39 cse_62;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec43541_3918_1_39 cse_62;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 28) ec43541_3918_1_39 cse_62;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 28) ec43541_3918_1_39 cse_62;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 28) ec43541_3918_1_39 cse_62;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_75;
let cse_80 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec43541_3918_1_20 cse_22 cse_45;
let cse_81 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_3918_1_15 cse_22 cse_44;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_3918_1_45 cse_81;
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136) ec43541_3918_1_43 cse_80;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec43541_3918_1_45 cse_81;
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 136) ec43541_3918_1_43 cse_80;
let cse_86 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 136) ec43541_3918_1_43 cse_80;
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec43541_3918_1_45 cse_81;
let cse_88 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 136) ec43541_3918_1_43 cse_80;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec43541_3918_1_45 cse_81;
let cse_90 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 136) ec43541_3918_1_43 cse_80;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_22 cse_16 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec43541_3918_1_134 cse_16 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 2)));
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec43541_3918_1_45 cse_81;
let cse_93 := cse_29 ec43541_3918_1_39 ec43541_3918_1_137 cse_17 cse_23;
let cse_94 := cse_30 ec43541_3918_1_0 cse_1 cse_19 cse_31;
let cse_95 := ec43541_3918_1_50 cse_21 ec43541_3918_1_0 cse_1 cse_19 cse_31;
let cse_96 := cse_25 ec43541_3918_1_0 cse_1 cse_19 cse_31;
let cse_97 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_75 cse_36 cse_63;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 128) ec43541_3918_1_17 cse_43 ec43541_3918_1_13 cse_22 ec43541_3918_1_90 cse_47;
let cse_99 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_95 cse_13 cse_97;
let cse_100 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_111 cse_6 cse_99;
let cse_101 := cse_29 ec43541_3918_1_19 cse_6 cse_7 cse_93;
let cse_102 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_122 ec43541_3918_1_137 cse_100;
let cse_103 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) ec43541_3918_1_129 cse_10 cse_102;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 5600) ec43541_3918_1_135 cse_103;
let cse_105 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 5600) ec43541_3918_1_135 cse_103;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 5600) ec43541_3918_1_135 cse_103;
let cse_107 := ec43541_3918_1_50 cse_56 ec43541_3918_1_0 cse_16 cse_40 cse_58;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5600) ec43541_3918_1_135 cse_103;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 5600) ec43541_3918_1_135 cse_103;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_108;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_108;
let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_108;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_108;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_108;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_108;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_108;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_108;
let cse_118 := cse_117 ec43541_3918_1_145 ec43541_3918_1_163;
let cse_119 := cse_46 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) cse_98;
let cse_120 := cse_29 ec43541_3918_1_12 cse_0 ec43541_3918_1_94 cse_101;
let cse_121 := cse_65 ec43541_3918_1_48 ec43541_3918_1_145 cse_53 cse_66;
let cse_122 := cse_74 ec43541_3918_1_19 cse_1 cse_55 cse_78;
let cse_123 := cse_77 ec43541_3918_1_19 cse_1 cse_55 cse_78;
let cse_124 := cse_84 ec43541_3918_1_15 cse_22 cse_44 cse_87;
let cse_125 := cse_92 ec43541_3918_1_15 cse_22 cse_44 cse_87;
let cse_126 := cse_88 ec43541_3918_1_20 cse_22 cse_45 cse_90;
let cse_127 := cse_65 ec43541_3918_1_24 ec43541_3918_1_51 cse_51 cse_121;
let cse_128 := cse_77 ec43541_3918_1_12 cse_16 cse_39 cse_123;
let cse_129 := cse_88 ec43541_3918_1_3 cse_37 ec43541_3918_1_87 cse_126;
let cse_130 := cse_92 ec43541_3918_1_1 cse_37 ec43541_3918_1_88 cse_125;
let cse_131 := cse_65 ec43541_3918_1_2 cse_42 ec43541_3918_1_97 cse_127;
let cse_132 := cse_86 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136)) cse_129;
let cse_133 := cse_64 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440)) cse_131;
let cse_134 := cse_104 ec43541_3918_1_129 cse_10 cse_102 cse_106;
let cse_135 := cse_104 ec43541_3918_1_122 ec43541_3918_1_137 cse_100 cse_134;
let cse_136 := cse_104 ec43541_3918_1_111 cse_6 cse_99 cse_135;
let cse_137 := cse_104 ec43541_3918_1_95 cse_13 cse_97 cse_136;
let cse_138 := cse_104 ec43541_3918_1_75 cse_36 cse_63 cse_137;
let cse_139 := cse_104 ec43541_3918_1_33 cse_0 cse_54 cse_138;
let cse_140 := cse_105 ec43541_3918_1_16 ec43541_3918_1_145 cse_52 cse_139;
let cse_141 := cse_104 ec43541_3918_1_16 ec43541_3918_1_145 cse_52 cse_139;
let cse_142 := cse_104 ec43541_3918_1_5 cse_42 ec43541_3918_1_99 cse_141;
let cse_143 := cse_105 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5600)) cse_142;
@Classical.byContradiction (@LE.le Real Real.instLE cse_37 cse_8) fun (h_1 : Not (@LE.le Real Real.instLE cse_37 cse_8)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_37 cse_8 h_1;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false cse_8 cse_37 cse_0_1 cse_12;
  let cse_2_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_8 cse_37 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_8 cse_12) cse_0_1;
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 5600) ec43541_3918_1_135 cse_103 (Nat.add ec43541_3918_1_230 ec43541_3918_1_232) (cse_112 ec43541_3918_1_230 ec43541_3918_1_232 Bool.true Bool.true (cse_112 ec43541_3918_1_221 ec43541_3918_1_226 Bool.true Bool.true (cse_112 ec43541_3918_1_216 ec43541_3918_1_164 Bool.false Bool.true (cse_111 ec43541_3918_1_215 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_108 cse_10 cse_0 ec43541_3918_1_192 ec43541_3918_1_165 (cse_109 ec43541_3918_1_129 cse_10 cse_102 cse_106) (cse_105 ec43541_3918_1_33 cse_0 cse_54 cse_138) cse_2.2)) (cse_111 ec43541_3918_1_154 Bool.true (nat_lit 189) (cse_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_3918_1_28 (nat_lit 0) ec43541_3918_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_108) cse_143 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_112 ec43541_3918_1_205 ec43541_3918_1_217 Bool.true Bool.false (cse_111 ec43541_3918_1_204 Bool.true (nat_lit 2) (cse_114 ec43541_3918_1_150 ec43541_3918_1_55 ec43541_3918_1_169 ec43541_3918_1_155 (cse_116 ec43541_3918_1_145 ec43541_3918_1_162 (nat_lit 100) (cse_109 ec43541_3918_1_16 ec43541_3918_1_145 cse_52 cse_139)) (cse_117 ec43541_3918_1_28 ec43541_3918_1_146 (nat_lit 70) cse_143) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2)) (cse_111 ec43541_3918_1_214 Bool.false (nat_lit 99) (cse_113 cse_6 cse_13 ec43541_3918_1_183 ec43541_3918_1_179 (cse_109 ec43541_3918_1_111 cse_6 cse_99 cse_135) (cse_105 ec43541_3918_1_95 cse_13 cse_97 cse_136) cse_11)))) (cse_112 ec43541_3918_1_228 ec43541_3918_1_231 Bool.false Bool.true (cse_112 ec43541_3918_1_225 ec43541_3918_1_211 Bool.false Bool.false (cse_111 ec43541_3918_1_223 Bool.false (nat_lit 99) (cse_113 cse_5 cse_6 ec43541_3918_1_212 ec43541_3918_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_108 cse_0 ec43541_3918_1_137 ec43541_3918_1_167 ec43541_3918_1_187 (cse_109 ec43541_3918_1_33 cse_0 cse_54 cse_138) (cse_109 ec43541_3918_1_122 ec43541_3918_1_137 cse_100 cse_134)) (cse_105 ec43541_3918_1_111 cse_6 cse_99 cse_135) cse_4)) (cse_111 ec43541_3918_1_210 Bool.false (nat_lit 99) (cse_113 ec43541_3918_1_60 ec43541_3918_1_137 ec43541_3918_1_153 ec43541_3918_1_185 (cse_116 ec43541_3918_1_28 ec43541_3918_1_144 (nat_lit 4) (cse_109 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5600)) cse_142)) (cse_105 ec43541_3918_1_122 ec43541_3918_1_137 cse_100 cse_134) ec43541_3918_1_176))) (cse_112 ec43541_3918_1_209 ec43541_3918_1_229 Bool.true Bool.false (cse_111 ec43541_3918_1_206 Bool.true (nat_lit 99) (cse_114 cse_13 cse_42 ec43541_3918_1_178 ec43541_3918_1_148 (cse_109 ec43541_3918_1_95 cse_13 cse_97 cse_136) (cse_105 ec43541_3918_1_5 cse_42 ec43541_3918_1_99 cse_141) cse_1_1)) (cse_112 ec43541_3918_1_220 ec43541_3918_1_224 Bool.false Bool.false (cse_111 ec43541_3918_1_219 Bool.false (nat_lit 99) (cse_115 cse_42 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_36 ec43541_3918_1_156) ec43541_3918_1_152 ec43541_3918_1_208 (cse_109 ec43541_3918_1_5 cse_42 ec43541_3918_1_99 cse_141) (cse_110 cse_36 ec43541_3918_1_156 ec43541_3918_1_174 ec43541_3918_1_168 (cse_105 ec43541_3918_1_75 cse_36 cse_63 cse_137) (cse_118 (nat_lit 1) cse_140)) (ec43541_3918_1_18 (nat_lit 1) cse_37 cse_22 cse_2_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 16) ec43541_3918_1_45 cse_81 (Nat.add ec43541_3918_1_186 ec43541_3918_1_159) cse_37 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_22) (ec43541_3918_1_57 ec43541_3918_1_1) (Nat.mul (nat_lit 2) ec43541_3918_1_118) (cse_84 ec43541_3918_1_1 cse_37 ec43541_3918_1_88 cse_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_82 cse_22 ec43541_3918_1_118 (nat_lit 2) (cse_89 ec43541_3918_1_15 cse_22 cse_44 cse_87)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_82 ec43541_3918_1_186 ec43541_3918_1_159 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_82 cse_37 cse_34 ec43541_3918_1_84 ec43541_3918_1_157 (cse_89 ec43541_3918_1_1 cse_37 ec43541_3918_1_88 cse_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_82 ec43541_3918_1_28 cse_22 ec43541_3918_1_71 ec43541_3918_1_108 (cse_84 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_130) cse_124) cse_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_82 ec43541_3918_1_28 cse_22 ec43541_3918_1_69 ec43541_3918_1_108 (cse_89 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_130) cse_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 128) ec43541_3918_1_17 cse_43 (Nat.add ec43541_3918_1_139 ec43541_3918_1_105) ec43541_3918_1_28 cse_22 ec43541_3918_1_46 (ec43541_3918_1_30 ec43541_3918_1_13) cse_119 (cse_48 ec43541_3918_1_13 cse_22 ec43541_3918_1_90 cse_47) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_49 ec43541_3918_1_139 ec43541_3918_1_105 Bool.true Bool.true (cse_50 ec43541_3918_1_59 cse_22 ec43541_3918_1_68 ec43541_3918_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_49 ec43541_3918_1_28 ec43541_3918_1_35 (nat_lit 31) (cse_48 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) cse_98)) (cse_46 ec43541_3918_1_13 cse_22 ec43541_3918_1_90 cse_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 136) ec43541_3918_1_43 cse_80 (Nat.add ec43541_3918_1_149 ec43541_3918_1_188) ec43541_3918_1_59 cse_22 (Nat.mul (nat_lit 31) ec43541_3918_1_63) (ec43541_3918_1_52 ec43541_3918_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_83 ec43541_3918_1_28 ec43541_3918_1_63 (nat_lit 31) cse_132) (cse_85 ec43541_3918_1_20 cse_22 cse_45 cse_90) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_83 ec43541_3918_1_149 ec43541_3918_1_188 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_83 ec43541_3918_1_53 cse_37 ec43541_3918_1_86 ec43541_3918_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_83 ec43541_3918_1_28 ec43541_3918_1_74 (nat_lit 32) (cse_85 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136)) cse_129)) (cse_86 ec43541_3918_1_3 cse_37 ec43541_3918_1_87 cse_126) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_37 ec43541_3918_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_37 ec43541_3918_1_53) cse_42 ec43541_3918_1_181 (ec43541_3918_1_18 (nat_lit 5) cse_37 ec43541_3918_1_28 cse_2_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 440) ec43541_3918_1_78 cse_61 (Nat.add ec43541_3918_1_207 ec43541_3918_1_203) ec43541_3918_1_181 cse_42 (Nat.add ec43541_3918_1_123 ec43541_3918_1_138) (ec43541_3918_1_81 ec43541_3918_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_67 ec43541_3918_1_51 ec43541_3918_1_161 ec43541_3918_1_123 ec43541_3918_1_138 (cse_64 ec43541_3918_1_24 ec43541_3918_1_51 cse_51 cse_121) (cse_70 ec43541_3918_1_145 ec43541_3918_1_130 (nat_lit 5) (cse_64 ec43541_3918_1_48 ec43541_3918_1_145 cse_53 cse_66))) (cse_68 ec43541_3918_1_2 cse_42 ec43541_3918_1_97 cse_127) (nat_lit 9) ((by decide +kernel)) (cse_72 ec43541_3918_1_207 ec43541_3918_1_203 Bool.true Bool.true (cse_72 ec43541_3918_1_142 ec43541_3918_1_189 Bool.false Bool.true (cse_71 ec43541_3918_1_132 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_67 ec43541_3918_1_51 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_3918_1_124 (nat_lit 0) (cse_68 ec43541_3918_1_24 ec43541_3918_1_51 cse_51 cse_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_67) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec43541_3918_1_51 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)))) (cse_71 ec43541_3918_1_184 Bool.true (nat_lit 4) (cse_73 ec43541_3918_1_147 ec43541_3918_1_56 ec43541_3918_1_133 ec43541_3918_1_115 (cse_69 ec43541_3918_1_145 ec43541_3918_1_131 (nat_lit 10) (cse_68 ec43541_3918_1_48 ec43541_3918_1_145 cse_53 cse_66)) (cse_70 ec43541_3918_1_28 ec43541_3918_1_101 (nat_lit 7) cse_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190 (Nat.add ec43541_3918_1_91 ec43541_3918_1_65) ec43541_3918_1_147 ec43541_3918_1_56 (Nat.mul (nat_lit 10) ec43541_3918_1_76) (Nat.mul (nat_lit 7) ec43541_3918_1_36) (ec43541_3918_1_201 ec43541_3918_1_145 ec43541_3918_1_76 (nat_lit 10) (ec43541_3918_1_196 ec43541_3918_1_8 ec43541_3918_1_145 ec43541_3918_1_100 ec43541_3918_1_197)) (ec43541_3918_1_200 ec43541_3918_1_28 ec43541_3918_1_36 (nat_lit 7) (ec43541_3918_1_198 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec43541_3918_1_227)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec43541_3918_1_199 ec43541_3918_1_150 ec43541_3918_1_55 ec43541_3918_1_91 ec43541_3918_1_65 (ec43541_3918_1_200 ec43541_3918_1_145 ec43541_3918_1_66 (nat_lit 100) (ec43541_3918_1_198 ec43541_3918_1_8 ec43541_3918_1_145 ec43541_3918_1_100 ec43541_3918_1_197)) (ec43541_3918_1_201 ec43541_3918_1_28 ec43541_3918_1_41 (nat_lit 70) (ec43541_3918_1_196 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec43541_3918_1_227)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2))))) (cse_72 ec43541_3918_1_175 ec43541_3918_1_126 Bool.true Bool.true (cse_71 ec43541_3918_1_166 Bool.true (nat_lit 9) (cse_73 ec43541_3918_1_60 cse_42 ec43541_3918_1_116 ec43541_3918_1_107 (cse_69 ec43541_3918_1_28 ec43541_3918_1_98 (nat_lit 4) (cse_68 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440)) cse_131)) (cse_64 ec43541_3918_1_2 cse_42 ec43541_3918_1_97 cse_127) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 ec43541_3918_1_60 cse_13 cse_42 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec43541_3918_1_60 cse_6 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 28) ec43541_3918_1_67 cse_20 (Nat.add ec43541_3918_1_125 ec43541_3918_1_218) ec43541_3918_1_60 cse_6 (Nat.mul (nat_lit 4) ec43541_3918_1_89) (ec43541_3918_1_79 ec43541_3918_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_24 ec43541_3918_1_28 ec43541_3918_1_89 (nat_lit 4) (cse_27 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) cse_120)) (cse_26 ec43541_3918_1_19 cse_6 cse_7 cse_93) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_32 ec43541_3918_1_125 ec43541_3918_1_218 Bool.false Bool.false (cse_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_0 (nat_lit 0) ec43541_3918_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_24) (cse_27 ec43541_3918_1_12 cse_0 ec43541_3918_1_94 cse_101) h) (cse_32 ec43541_3918_1_180 ec43541_3918_1_202 Bool.false Bool.false (cse_38 ec43541_3918_1_60 ec43541_3918_1_137 ec43541_3918_1_119 ec43541_3918_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_24 ec43541_3918_1_28 ec43541_3918_1_92 (nat_lit 4) (cse_26 (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) cse_120)) (cse_27 ec43541_3918_1_39 ec43541_3918_1_137 cse_17 cse_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_3918_1_137 ec43541_3918_1_60 ec43541_3918_1_176)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_24 cse_5 cse_6 ec43541_3918_1_177 ec43541_3918_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_24 cse_0 ec43541_3918_1_137 ec43541_3918_1_110 ec43541_3918_1_127 (cse_26 ec43541_3918_1_12 cse_0 ec43541_3918_1_94 cse_101) (cse_26 ec43541_3918_1_39 ec43541_3918_1_137 cse_17 cse_23)) (cse_27 ec43541_3918_1_19 cse_6 cse_7 cse_93) cse_4)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 cse_13 cse_6 cse_11)) cse_1_1))) (cse_71 ec43541_3918_1_114 Bool.true (nat_lit 4) (cse_73 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_3918_1_28 (nat_lit 0) ec43541_3918_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_67) cse_133 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_83 cse_37 cse_34 ec43541_3918_1_102 ec43541_3918_1_158 (cse_85 ec43541_3918_1_3 cse_37 ec43541_3918_1_87 cse_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_83 ec43541_3918_1_28 cse_22 ec43541_3918_1_63 ec43541_3918_1_113 cse_132 (cse_86 ec43541_3918_1_20 cse_22 cse_45 cse_90)) cse_35)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_49 ec43541_3918_1_73 Bool.true (nat_lit 29) (cse_50 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_3918_1_28 (nat_lit 0) ec43541_3918_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_49) cse_119 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))))) (cse_111 ec43541_3918_1_222 Bool.false (nat_lit 99) (cse_115 cse_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_10 ec43541_3918_1_151) ec43541_3918_1_173 ec43541_3918_1_213 (cse_109 ec43541_3918_1_75 cse_36 cse_63 cse_137) (cse_110 cse_10 ec43541_3918_1_151 ec43541_3918_1_191 ec43541_3918_1_172 (cse_105 ec43541_3918_1_129 cse_10 cse_102 cse_106) (cse_118 (nat_lit 2) cse_140)) (ec43541_3918_1_18 (nat_lit 2) cse_22 cse_1 (ec43541_3918_1_44 cse_56 (Nat.add ec43541_3918_1_120 ec43541_3918_1_140) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_22 (nat_lit 0) ec43541_3918_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_59) (cse_57 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_107) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_59 ec43541_3918_1_120 ec43541_3918_1_140 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_59 ec43541_3918_1_93 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_59 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_16 (nat_lit 0) ec43541_3918_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_59) (cse_60 ec43541_3918_1_0 cse_16 cse_40 cse_58) (ec43541_3918_1_44 cse_21 (ec43541_3918_1_104 ec43541_3918_1_194) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_16 (nat_lit 0) ec43541_3918_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_28) (cse_30 (nat_lit 1) cse_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_95) (nat_lit 0) ((by decide +kernel)) (cse_41 ec43541_3918_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_1 (nat_lit 0) ec43541_3918_1_64 cse_33 cse_96 cse_3) (cse_41 ec43541_3918_1_171 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_1 (nat_lit 0) ec43541_3918_1_64 cse_33 cse_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_1 cse_3)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_28 cse_15 cse_16 ec43541_3918_1_136 ec43541_3918_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_28 cse_1 cse_1 ec43541_3918_1_72 ec43541_3918_1_72 cse_94 cse_94) (cse_25 (nat_lit 1) cse_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_95) cse_14)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_59 cse_18 cse_22 ec43541_3918_1_103 ec43541_3918_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_59 cse_16 ec43541_3918_1_72 (nat_lit 2) (cse_57 ec43541_3918_1_0 cse_16 cse_40 cse_58)) (cse_60 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_107) cse_91))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 28) ec43541_3918_1_39 cse_62 (Nat.add ec43541_3918_1_160 ec43541_3918_1_195) cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_1) (ec43541_3918_1_54 (nat_lit 1)) (Nat.mul (nat_lit 4) ec43541_3918_1_112) (cse_74 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) cse_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_75 cse_1 ec43541_3918_1_112 (nat_lit 4) (cse_76 ec43541_3918_1_19 cse_1 cse_55 cse_78)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_75 ec43541_3918_1_160 ec43541_3918_1_195 Bool.false Bool.false (cse_79 cse_22 cse_18 ec43541_3918_1_70 ec43541_3918_1_106 (cse_76 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) cse_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_75 cse_16 ec43541_3918_1_96 (nat_lit 2) (cse_74 ec43541_3918_1_12 cse_16 cse_39 cse_123)) cse_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_75 ec43541_3918_1_193 Bool.false (nat_lit 1) (cse_79 cse_16 cse_15 ec43541_3918_1_83 ec43541_3918_1_170 (cse_76 ec43541_3918_1_12 cse_16 cse_39 cse_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_75 cse_1 cse_1 ec43541_3918_1_109 ec43541_3918_1_109 cse_122 cse_122) cse_14))))))))))) ((by decide +kernel))))
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) step _) ?_
    rw [← exp_nat_mul, ← exp_add, exp_lt_exp]
    have hd : 0 < (d : ℝ) := by exact_mod_cast Module.finrank_pos
    push_cast
    linarith only [mul_lt_mul_of_pos_left hR hd]
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, he, hne⟩ := hni
  change q b - p a = q b' - p a' at he
  refine ⟨a, a', b, b', ?_, sub_eq_sub_iff_sub_eq_sub.mp he⟩
  rintro rfl
  have : b = b' := hi (sub_left_inj.mp he)
  exact hne (by rw [this])

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

omit [NumberField L] in
lemma coeff_bound (p : MvPolynomial ι ℤ) (α : ι →₀ ℕ) (v : InfinitePlace L)
    (hb : ∀ i, v (b i : L) ≤ exp U) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ ‖p‖ * (exp U + 1) ^ p.totalDegree := by
  let σ := v.embedding.comp (algebraMap (𝓞 L) L)
  rw [← v.norm_embedding_eq]
  change ‖σ (coeff α (expandAt b p))‖ ≤ _
  rw [← coeff_map, map_expandAt]
  refine (norm_coeff_le ..).trans ?_
  change ‖eval₂Hom C (fun i => C (σ (b i)) + X i) (map (Int.castRingHom ℂ) p)‖ ≤ _
  rw [eval₂Hom_map_hom]
  refine norm_eval₂Hom_le_pow ?_ (le_add_of_nonneg_left (exp_pos _).le) ?_ p
  · intro a
    rw [RingHom.comp_apply, norm_C]
    simp [Int.norm_eq_abs]
  · intro i
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X]
    change ‖v.embedding (b i : L)‖ + 1 ≤ _
    rw [v.norm_embedding_eq]
    gcongr
    exact hb i

/-! ## Boxes -/

lemma box_card (κ : Type*) [DecidableEq κ] [Fintype κ] (R : ℝ) :
    exp (Fintype.card κ * R) ≤ (Fintype.card (Box κ R) : ℝ) := by
  rw [exp_nat_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact Nat.le_ceil _

lemma boxVal_inj : Function.Injective (boxVal : Box κ R → _) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h i))

theorem _root_.ec43541_7572_1_11 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7572_1_7 → @LE.le Real Real.instLE ec43541_7572_1_7 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7572_1_7

theorem _root_.ec43541_7572_1_53 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec43541_7572_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec43541_7572_1_7)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_7572_1_13 ec43541_7572_1_7 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec43541_7572_1_4)

theorem _root_.ec43541_7572_1_85 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7572_1_13 :=
  ec43541_7572_1_11 ec43541_7572_1_13 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_7572_1_13 ec43541_7572_1_7 ec43541_7572_1_53)

theorem _root_.ec43541_7669_1_14 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.false Bool.false Bool.false

theorem _root_.ec43541_7669_1_18 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec43541_7669_1_14 (nat_lit 0)

theorem _root_.ec43541_7669_1_27 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0)

theorem _root_.ec43541_7669_1_31 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec43541_7669_1_18 (nat_lit 1)

theorem _root_.ec43541_7669_1_45 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec43541_7669_1_28 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec43541_7669_1_28 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec43541_7669_1_28

theorem _root_.ec43541_7669_1_53 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 → @LE.le Real Real.instLE ec43541_7669_1_28 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28

theorem _root_.ec43541_7669_1_58 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_47), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_7669_1_47 s ec43541_7669_1_47 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec43541_7669_1_47

theorem _root_.ec43541_7669_1_61 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_47) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_7669_1_47 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_47 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_47 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec43541_7669_1_47

theorem _root_.ec43541_7669_1_65 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_47) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_7669_1_47 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_7669_1_47 s «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec43541_7669_1_47

theorem _root_.ec43541_7669_1_68 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_47) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_47 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_47 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec43541_7669_1_47 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_47 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec43541_7669_1_47

theorem _root_.ec43541_7669_1_76 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_47) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_7669_1_47 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_47 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_47 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec43541_7669_1_47

theorem _root_.ec43541_7669_1_79 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_48 → @LE.le Real Real.instLE ec43541_7669_1_48 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_48

theorem _root_.ec43541_7669_1_100 :
    @LE.le Real Real.instLE ec43541_7669_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec43541_7669_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)

theorem _root_.ec43541_7669_1_103 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_48 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_7669_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)

theorem _root_.ec43541_7669_1_129 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec43541_7669_1_6 ec43541_7669_1_92 ec43541_7669_1_6 ec43541_7669_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 4) ec43541_7669_1_6 ec43541_7669_1_92

theorem _root_.ec43541_7669_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_7669_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec43541_7669_1_130

theorem _root_.ec43541_7669_1_169 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec43541_7669_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec43541_7669_1_28)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_7669_1_54 ec43541_7669_1_28 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec43541_7669_1_22)

theorem _root_.ec43541_7669_1_222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211 ec43541_7669_1_21 ec43541_7669_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211

theorem _root_.ec43541_7669_1_223 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_21 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211

theorem _root_.ec43541_7669_1_224 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_21 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211

theorem _root_.ec43541_7669_1_226 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_7669_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_7669_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec43541_7669_1_225

theorem _root_.ec43541_7669_1_227 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_7669_1_225 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec43541_7669_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec43541_7669_1_225

theorem _root_.ec43541_7669_1_251 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_54 :=
  ec43541_7669_1_53 ec43541_7669_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_7669_1_54 ec43541_7669_1_28 ec43541_7669_1_169)

theorem _root_.ec43541_7669_1_286 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211 ec43541_7669_1_11 ec43541_7669_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211 ec43541_7669_1_11 ec43541_7669_1_151 ec43541_7669_1_85 ec43541_7669_1_222

set_option maxRecDepth 4000000 in
omit [NumberField L] in
lemma modest_box [Fintype κ] (idx : κ → Mon ι m) (hm : m ≤ M) (hM : 1 ≤ M)
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : Fintype.card κ ≤ exp U) (x : Box κ R) :
    Modest b M (R + 8 * (M * U)) (sparse idx (boxVal x)) := by
  let p := sparse idx (boxVal x)
  have hd : p.totalDegree ≤ M := (deg_sparse ..).trans hm
  have hn : ‖p‖ ≤ exp U * exp R := by
    refine (norm_sum_le_of_le _ (n := fun _ => exp R) ?_).trans ?_
    · intro i _
      rw [norm_monomial, boxVal, Int.norm_natCast]
      exact (Nat.lt_ceil.mp (x i).isLt).le
    · simpa using mul_le_mul_of_nonneg_right hc (exp_pos R).le
  refine ⟨hd, hn.trans (by 
                             exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec43541_7572_1_4 M hM;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp R);
let cse_3 := ec43541_7572_1_9 (ec43541_7572_1_0 M) U;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec43541_7572_1_0 M);
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp U);
let cse_6 := ec43541_7572_1_9 (Real.exp U) (Real.exp R);
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec43541_7572_1_0 M) U;
let cse_8 := ec43541_7572_1_9 ec43541_7572_1_30 cse_3;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_3;
let cse_10 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64));
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_3;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (Real.exp U) (Real.exp R);
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_6;
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) ec43541_7572_1_8 cse_9 ec43541_7572_1_82;
let cse_15 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) R cse_8;
let cse_16 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_2 cse_8 cse_10;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 cse_15;
let cse_18 := Real.exp cse_15;
let cse_19 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) ec43541_7572_1_14 cse_4 cse_14;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_18;
let cse_21 := cse_7.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7572_1_13 (ec43541_7572_1_0 M) ec43541_7572_1_85 cse_1) (ec43541_7572_1_11 U OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hU);
let cse_22 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_6 cse_3 cse_16;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) ec43541_7572_1_18 cse_0 cse_19;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_10 U cse_22;
let cse_25 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) ec43541_7572_1_20 ec43541_7572_1_16 cse_23;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 4028) ec43541_7572_1_22 cse_25;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4028) ec43541_7572_1_22 cse_25;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 4028) ec43541_7572_1_22 cse_25;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 4028) ec43541_7572_1_22 cse_25;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 4028) ec43541_7572_1_22 cse_25;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_27;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_27;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_27;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_27;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_27;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_27;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_27;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_27;
let cse_39 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_15 cse_20 cse_24;
let cse_40 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_19 cse_15 cse_39;
let cse_41 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_21 cse_13 cse_40;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_23 cse_5 cse_41;
let cse_43 := cse_29 ec43541_7572_1_20 ec43541_7572_1_16 cse_23 cse_26;
let cse_44 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec43541_7572_1_26 cse_2 cse_42;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 64) ec43541_7572_1_34 cse_44;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 64) ec43541_7572_1_34 cse_44;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 64) ec43541_7572_1_34 cse_44;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec43541_7572_1_34 cse_44;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 64) ec43541_7572_1_34 cse_44;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_48;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_48;
let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_48;
let cse_53 := cse_29 ec43541_7572_1_18 cse_0 cse_19 cse_43;
let cse_54 := cse_29 ec43541_7572_1_14 cse_4 cse_14 cse_53;
let cse_55 := cse_29 ec43541_7572_1_8 cse_9 ec43541_7572_1_82 cse_54;
let cse_56 := cse_29 ec43541_7572_1_5 ec43541_7572_1_39 ec43541_7572_1_51 cse_55;
let cse_57 := cse_47 ec43541_7572_1_26 cse_2 cse_42 cse_49;
let cse_58 := cse_29 ec43541_7572_1_1 ec43541_7572_1_12 ec43541_7572_1_17 cse_56;
let cse_59 := cse_47 ec43541_7572_1_23 cse_5 cse_41 cse_57;
let cse_60 := cse_47 ec43541_7572_1_21 cse_13 cse_40 cse_59;
let cse_61 := cse_47 ec43541_7572_1_19 cse_15 cse_39 cse_60;
let cse_62 := cse_47 ec43541_7572_1_15 cse_20 cse_24 cse_61;
let cse_63 := cse_47 ec43541_7572_1_10 U cse_22 cse_62;
let cse_64 := cse_47 ec43541_7572_1_6 cse_3 cse_16 cse_63;
let cse_65 := cse_47 ec43541_7572_1_2 cse_8 cse_10 cse_64;
@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_6 cse_18) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_6 cse_18)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 4028) ec43541_7572_1_22 cse_25 (Nat.add ec43541_7572_1_100 ec43541_7572_1_105) (cse_31 ec43541_7572_1_100 ec43541_7572_1_105 Bool.true Bool.true (cse_31 ec43541_7572_1_95 ec43541_7572_1_77 Bool.false Bool.true (cse_36 ec43541_7572_1_92 Bool.false (nat_lit 99) (cse_38 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_9 ec43541_7572_1_47) cse_0 ec43541_7572_1_78 ec43541_7572_1_60 (cse_37 cse_9 ec43541_7572_1_47 ec43541_7572_1_49 ec43541_7572_1_45 (cse_30 ec43541_7572_1_8 cse_9 ec43541_7572_1_82 cse_54) (cse_34 ec43541_7572_1_39 ec43541_7572_1_41 (nat_lit 3) (cse_30 ec43541_7572_1_5 ec43541_7572_1_39 ec43541_7572_1_51 cse_55))) (cse_28 ec43541_7572_1_18 cse_0 cse_19 cse_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.false Bool.false Bool.false (nat_lit 3) (nat_lit 0) cse_3 U cse_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 64) ec43541_7572_1_34 cse_44 (Nat.add ec43541_7572_1_104 ec43541_7572_1_106) cse_11 U (Nat.mul (nat_lit 8) ec43541_7572_1_54) (ec43541_7572_1_36 ec43541_7572_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_48 cse_3 ec43541_7572_1_54 (nat_lit 8) (cse_46 ec43541_7572_1_6 cse_3 cse_16 cse_63)) (cse_45 ec43541_7572_1_10 U cse_22 cse_62) (nat_lit 0) ((by decide +kernel)) Bool.true (cse_50 ec43541_7572_1_104 ec43541_7572_1_106 Bool.false Bool.true (cse_50 ec43541_7572_1_88 ec43541_7572_1_102 Bool.false Bool.false (cse_52 cse_15 cse_20 ec43541_7572_1_67 ec43541_7572_1_65 (cse_45 ec43541_7572_1_19 cse_15 cse_39 cse_60) (cse_46 ec43541_7572_1_15 cse_20 cse_24 cse_61) cse_17.2) (cse_50 ec43541_7572_1_94 ec43541_7572_1_89 Bool.false Bool.false (cse_52 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add R cse_8) cse_15 ec43541_7572_1_75 ec43541_7572_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_48 R cse_8 ec43541_7572_1_40 ec43541_7572_1_48 (cse_45 (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64)) cse_65) (cse_45 ec43541_7572_1_2 cse_8 cse_10 cse_64)) (cse_46 ec43541_7572_1_19 cse_15 cse_39 cse_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 R cse_8)) (cse_51 cse_5 U ec43541_7572_1_70 ec43541_7572_1_58 (cse_45 ec43541_7572_1_23 cse_5 cse_41 cse_57) (cse_46 ec43541_7572_1_10 U cse_22 cse_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).2))) (cse_50 ec43541_7572_1_99 ec43541_7572_1_103 Bool.false Bool.true (cse_50 ec43541_7572_1_87 ec43541_7572_1_80 Bool.false Bool.false (cse_51 cse_2 R ec43541_7572_1_73 ec43541_7572_1_37 (cse_45 ec43541_7572_1_26 cse_2 cse_42 cse_49) (cse_46 (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64)) cse_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 R).2) (cse_52 cse_11 cse_8 ec43541_7572_1_61 ec43541_7572_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_48 cse_3 ec43541_7572_1_56 (nat_lit 8) (cse_45 ec43541_7572_1_6 cse_3 cse_16 cse_63)) (cse_46 ec43541_7572_1_2 cse_8 cse_10 cse_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_8 cse_3 Bool.false (nat_lit 8) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec43541_7572_1_30 cse_3 Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 8)))))) (cse_50 ec43541_7572_1_90 ec43541_7572_1_98 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_48 cse_20 cse_13 ec43541_7572_1_62 ec43541_7572_1_69 (cse_45 ec43541_7572_1_15 cse_20 cse_24 cse_61) (cse_46 ec43541_7572_1_21 cse_13 cse_40 cse_59) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false cse_18 cse_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_6 cse_18 h) cse_17.1)) (cse_51 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_5 cse_2) ec43541_7572_1_68 ec43541_7572_1_91 (cse_45 ec43541_7572_1_21 cse_13 cse_40 cse_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_48 cse_5 cse_2 ec43541_7572_1_71 ec43541_7572_1_72 (cse_46 ec43541_7572_1_23 cse_5 cse_41 cse_57) (cse_46 ec43541_7572_1_26 cse_2 cse_42 cse_49)) (cse_12.2.2.2.2.2.2.2.2.2.2.1 (cse_12.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 R).1)))))))))) (cse_31 ec43541_7572_1_43 ec43541_7572_1_52 Bool.true Bool.false (cse_36 ec43541_7572_1_33 Bool.true (nat_lit 206) (cse_33 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7572_1_7 (nat_lit 0) ec43541_7572_1_27 cse_32 (cse_28 (nat_lit 1) ec43541_7572_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4028)) cse_58) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_36 ec43541_7572_1_38 Bool.false (nat_lit 99) (cse_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7572_1_12 (nat_lit 0) ec43541_7572_1_29 cse_32 (cse_28 ec43541_7572_1_1 ec43541_7572_1_12 ec43541_7572_1_17 cse_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))))) (cse_31 ec43541_7572_1_97 ec43541_7572_1_101 Bool.true Bool.false (cse_31 ec43541_7572_1_76 ec43541_7572_1_81 Bool.true Bool.false (cse_36 ec43541_7572_1_74 Bool.true (nat_lit 2) (cse_33 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec43541_7572_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec43541_7572_1_39) ec43541_7572_1_31 ec43541_7572_1_50 (cse_34 ec43541_7572_1_7 ec43541_7572_1_28 (nat_lit 69) (cse_30 (nat_lit 1) ec43541_7572_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4028)) cse_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_27 ec43541_7572_1_39 ec43541_7572_1_42 (nat_lit 100) (cse_28 ec43541_7572_1_5 ec43541_7572_1_39 ec43541_7572_1_51 cse_55)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (cse_36 ec43541_7572_1_79 Bool.false (nat_lit 99) (cse_35 ec43541_7572_1_12 ec43541_7572_1_16 ec43541_7572_1_32 ec43541_7572_1_63 (cse_30 ec43541_7572_1_1 ec43541_7572_1_12 ec43541_7572_1_17 cse_56) (cse_28 ec43541_7572_1_20 ec43541_7572_1_16 cse_23 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.false ec43541_7572_1_13 ec43541_7572_1_7 ec43541_7572_1_53)))) (cse_31 ec43541_7572_1_86 ec43541_7572_1_96 Bool.false Bool.false (cse_36 ec43541_7572_1_84 Bool.false (nat_lit 99) (cse_38 ec43541_7572_1_16 cse_4 ec43541_7572_1_64 ec43541_7572_1_57 (cse_30 ec43541_7572_1_20 ec43541_7572_1_16 cse_23 cse_26) (cse_28 ec43541_7572_1_14 cse_4 cse_14 cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec43541_7572_1_13 (ec43541_7572_1_0 M) cse_1 ec43541_7572_1_85))) (cse_36 ec43541_7572_1_93 Bool.false (nat_lit 99) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_4 cse_0) cse_9 ec43541_7572_1_83 ec43541_7572_1_44 (cse_37 cse_4 cse_0 ec43541_7572_1_55 ec43541_7572_1_59 (cse_30 ec43541_7572_1_14 cse_4 cse_14 cse_53) (cse_30 ec43541_7572_1_18 cse_0 cse_19 cse_43)) (cse_28 ec43541_7572_1_8 cse_9 ec43541_7572_1_82 cse_54) (cse_7.2.2.2.2.2.2.2.2.2.2.1 cse_21)))))) ((by decide +kernel))))), fun α v => ?_⟩
  refine (coeff_bound p α v (fun i => hb i v)).trans ?_
  exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U;
let cse_1 := @MvPolynomial.totalDegree Int ι;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec43541_7669_1_4 M);
let cse_3 := ec43541_7669_1_44 U ec43541_7669_1_28;
let cse_4 := @MvPolynomial ι Int;
let cse_5 := ec43541_7669_1_44 (ec43541_7669_1_4 M);
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp U);
let cse_7 := ec43541_7669_1_53 U OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hU;
let cse_8 := cse_5 U;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 (Real.exp U) ec43541_7669_1_28;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_3;
let cse_11 := ec43541_7669_1_23 (Real.exp U) ec43541_7669_1_90;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp R);
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp U) ec43541_7669_1_28;
let cse_14 := cse_5 ec43541_7669_1_28;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec43541_7669_1_4 M);
let cse_16 := ec43541_7669_1_42 (Real.exp U) ec43541_7669_1_28;
let cse_17 := @OAI.NumberTheory.Transcendence.MvPolynomialNorm.instNormedCommRingMvPolynomial_oAI ι Int Int.instNormedCommRing;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec43541_7669_1_22 M hM;
let cse_19 := ec43541_7669_1_44 (Real.exp U) (Real.exp R);
let cse_20 := @cse_1 ec43541_7669_1_10 p;
let cse_21 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2400) ec43541_7669_1_16 U ec43541_7669_1_212;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_6;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_3 U ec43541_7669_1_89;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec43541_7669_1_4 M) U;
let cse_25 := @cse_1 Int.instCommSemiring p;
let cse_26 := ec43541_7669_1_4 cse_25;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_16;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_8;
let cse_29 := ec43541_7669_1_4 cse_20;
let cse_30 := ec43541_7669_1_44 ec43541_7669_1_145 cse_8;
let cse_31 := cse_5 cse_3;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_8;
let cse_33 := ec43541_7669_1_23 cse_16 ec43541_7669_1_90;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (Real.exp U) (Real.exp R);
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_15 cse_11;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec43541_7669_1_15 cse_11;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_19;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec43541_7669_1_15 cse_11;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec43541_7669_1_15 cse_11;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_27;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_35;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec43541_7669_1_33 cse_6 ec43541_7669_1_243;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_15 cse_0;
let cse_44 := ec43541_7669_1_42 R cse_30;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_29;
let cse_46 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_7669_1_9 cse_16 ec43541_7669_1_87;
let cse_47 := ec43541_7669_1_46 (Real.exp U) cse_33;
let cse_48 := ec43541_7669_1_2 cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 cse_44;
let cse_50 := Real.exp cse_44;
let cse_51 := cse_49.1;
let cse_52 := ec43541_7669_1_63 cse_47;
let cse_53 := ec43541_7669_1_65 cse_47;
let cse_54 := ec43541_7669_1_76 cse_47;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_54 (ec43541_7669_1_4 M) ec43541_7669_1_251 cse_18;
let cse_56 := ec43541_7669_1_61 cse_47;
let cse_57 := ec43541_7669_1_58 cse_47;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_52;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 160) ec43541_7669_1_67 cse_42;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_52;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_50;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 160) ec43541_7669_1_67 cse_42;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec43541_7669_1_67 cse_42;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 160) ec43541_7669_1_67 cse_42;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_52;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_52;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 160) ec43541_7669_1_67 cse_42;
let cse_68 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3476));
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules_s845 Bool.false cse_16 cse_25;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec43541_7669_1_47 cse_47;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_63;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_63;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_63;
let cse_74 := cse_65 ec43541_7669_1_122;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_63;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_63;
let cse_77 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_7669_1_17 (Real.exp U) cse_46;
let cse_78 := ec43541_7669_1_44 cse_26 cse_27;
let cse_79 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2400) ec43541_7669_1_38 cse_27 cse_21;
let cse_80 := ec43541_7669_1_23 cse_15 cse_48;
let cse_81 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_1 ec43541_7669_1_28 cse_68;
let cse_82 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_24 cse_37 cse_23;
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_78;
let cse_84 := ec43541_7669_1_45 U cse_6 hU (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 cse_6 U (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).2);
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec43541_7669_1_43 cse_77;
let cse_86 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec43541_7669_1_43 cse_77;
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec43541_7669_1_43 cse_77;
let cse_88 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec43541_7669_1_43 cse_77;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_7669_1_43 cse_77;
let cse_90 := ec43541_7669_1_46 cse_0 cse_80;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec43541_7669_1_15 cse_11 ec43541_7669_1_0 (Real.exp U) ec43541_7669_1_90 cse_39;
let cse_92 := ec43541_7669_1_61 cse_90;
let cse_93 := ec43541_7669_1_76 cse_90;
let cse_94 := ec43541_7669_1_65 cse_90;
let cse_95 := ec43541_7669_1_58 cse_90;
let cse_96 := ec43541_7669_1_63 cse_90;
let cse_97 := cse_24.1 cse_55 cse_7;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_96;
let cse_99 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_96;
let cse_100 := @Norm.norm (@cse_4 Int.instCommSemiring) (@NormedRing.toNorm (@cse_4 Int.instCommSemiring) (@NormedCommRing.toNormedRing (@cse_4 Int.instCommSemiring) cse_17)) p;
let cse_101 := @Norm.norm (@cse_4 ec43541_7669_1_10) (@NormedRing.toNorm (@cse_4 ec43541_7669_1_10) (@NormedCommRing.toNormedRing (@cse_4 ec43541_7669_1_10) cse_17)) p;
let cse_102 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_96 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero;
let cse_103 := @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) cse_16 cse_25;
let cse_104 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2400) ec43541_7669_1_70 cse_6 cse_79;
let cse_105 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_36 cse_6 cse_82;
let cse_106 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_20 cse_15 cse_81;
let cse_107 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_101;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_103;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 2400) ec43541_7669_1_84 cse_104;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 2400) ec43541_7669_1_84 cse_104;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 2400) ec43541_7669_1_84 cse_104;
let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2400) ec43541_7669_1_84 cse_104;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 2400) ec43541_7669_1_84 cse_104;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_112;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_112;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_112;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_112;
let cse_118 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_112;
let cse_119 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_112;
let cse_120 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_80 cse_15 (ec43541_7669_1_79 ec43541_7669_1_80 ec43541_7669_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_7669_1_80 ec43541_7669_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.false ec43541_7669_1_54 ec43541_7669_1_28 ec43541_7669_1_169))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec43541_7669_1_54 (ec43541_7669_1_4 M) cse_18 ec43541_7669_1_251);
let cse_121 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_40 cse_0 cse_106;
let cse_122 := cse_59 ec43541_7669_1_33 cse_6 ec43541_7669_1_243 cse_62;
let cse_123 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_72 cse_12 cse_105;
let cse_124 := cse_53 ec43541_7669_1_15 (Real.exp U) cse_33 cse_57;
let cse_125 := cse_38 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_91;
let cse_126 := cse_56 ec43541_7669_1_15 (Real.exp U) cse_33 cse_57;
let cse_127 := cse_24.2.2.2.2.2.2.2.2.2.2.1 cse_97;
let cse_128 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_74 ec43541_7669_1_151 cse_121;
let cse_129 := ec43541_7669_1_44 cse_100 cse_103;
let cse_130 := cse_59 ec43541_7669_1_25 ec43541_7669_1_151 ec43541_7669_1_170 cse_122;
let cse_131 := cse_85 ec43541_7669_1_17 (Real.exp U) cse_46 cse_86;
let cse_132 := cse_88 ec43541_7669_1_17 (Real.exp U) cse_46 cse_86;
let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_93 cse_61 cse_123;
let cse_134 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_129;
let cse_135 := cse_54 ec43541_7669_1_0 cse_16 ec43541_7669_1_90 cse_124;
let cse_136 := cse_53 ec43541_7669_1_0 cse_16 ec43541_7669_1_90 cse_124;
let cse_137 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_100 cse_103).2.2.2.2.2.2;
let cse_138 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_97 cse_83 cse_128;
let cse_139 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_110 cse_44 cse_133;
let cse_140 := cse_59 ec43541_7669_1_5 ec43541_7669_1_48 ec43541_7669_1_86 cse_130;
let cse_141 := cse_94 ec43541_7669_1_15 cse_0 cse_80 cse_95;
let cse_142 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_52 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp U) (nat_lit 0) ec43541_7669_1_105 cse_66 cse_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).1;
let cse_143 := cse_56 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_136;
let cse_144 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_116 cse_45 cse_138;
let cse_145 := cse_85 ec43541_7669_1_9 cse_16 ec43541_7669_1_87 cse_131;
let cse_146 := cse_113 ec43541_7669_1_70 cse_6 cse_79 cse_110;
let cse_147 := cse_67 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160)) cse_140;
let cse_148 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3476) ec43541_7669_1_126 cse_40 cse_144;
let cse_149 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 3476) ec43541_7669_1_137 cse_148;
let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3476) ec43541_7669_1_137 cse_148;
let cse_151 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 3476) ec43541_7669_1_137 cse_148;
let cse_152 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 3476) ec43541_7669_1_137 cse_148;
let cse_153 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 3476) ec43541_7669_1_137 cse_148;
let cse_154 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_150;
let cse_155 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_150;
let cse_156 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_150;
let cse_157 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_150;
let cse_158 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_150;
let cse_159 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_150;
let cse_160 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_150;
let cse_161 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_150 ec43541_7669_1_151 ec43541_7669_1_178;
let cse_162 := cse_94 ec43541_7669_1_0 cse_15 cse_48 cse_141;
let cse_163 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_119 cse_134 cse_139;
let cse_164 := cse_113 ec43541_7669_1_38 cse_27 cse_21 cse_146;
let cse_165 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_131 cse_107 cse_163;
let cse_166 := cse_109 ec43541_7669_1_16 U ec43541_7669_1_212 cse_164;
let cse_167 := cse_113 ec43541_7669_1_16 U ec43541_7669_1_212 cse_164;
let cse_168 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_149 cse_108 cse_165;
let cse_169 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_155 R cse_168;
let cse_170 := cse_113 ec43541_7669_1_13 ec43541_7669_1_151 ec43541_7669_1_99 cse_167;
let cse_171 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_161 cse_30 cse_169;
let cse_172 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_52 cse_13 cse_16 ec43541_7669_1_160 ec43541_7669_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_52 (Real.exp U) ec43541_7669_1_28 ec43541_7669_1_111 ec43541_7669_1_66 (cse_54 ec43541_7669_1_15 (Real.exp U) cse_33 cse_57) (cse_54 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_136)) (cse_56 ec43541_7669_1_0 cse_16 ec43541_7669_1_90 cse_124) cse_9;
let cse_173 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_172 cse_78 cse_171;
let cse_174 := cse_109 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2400)) cse_170;
let cse_175 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) ec43541_7669_1_177 cse_8 cse_173;
let cse_176 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec43541_7669_1_183 cse_175;
let cse_177 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 92) ec43541_7669_1_183 cse_175;
let cse_178 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 92) ec43541_7669_1_183 cse_175;
let cse_179 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 92) ec43541_7669_1_183 cse_175;
let cse_180 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 92) ec43541_7669_1_183 cse_175;
let cse_181 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_176;
let cse_182 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_176;
let cse_183 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_176;
let cse_184 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_176;
let cse_185 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_176;
let cse_186 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_176;
let cse_187 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_176;
let cse_188 := cse_149 ec43541_7669_1_126 cse_40 cse_144 cse_153;
let cse_189 := cse_149 ec43541_7669_1_116 cse_45 cse_138 cse_188;
let cse_190 := cse_70 (ec43541_7669_1_127 ec43541_7669_1_232) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_16 (nat_lit 0) ec43541_7669_1_82 cse_58 cse_135 (nat_lit 0) ((by decide +kernel)) (cse_74 ec43541_7669_1_232 Bool.true Bool.false cse_142 (cse_65 ec43541_7669_1_95 ec43541_7669_1_203 Bool.false Bool.false (cse_60 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_59 cse_66 cse_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) cse_172));
let cse_191 := cse_149 ec43541_7669_1_97 cse_83 cse_128 cse_189;
let cse_192 := cse_180 ec43541_7669_1_177 cse_8 cse_173 cse_178;
let cse_193 := cse_177 ec43541_7669_1_177 cse_8 cse_173 cse_178;
let cse_194 := cse_149 ec43541_7669_1_74 ec43541_7669_1_151 cse_121 cse_191;
let cse_195 := cse_151 ec43541_7669_1_74 ec43541_7669_1_151 cse_121 cse_191;
let cse_196 := cse_149 ec43541_7669_1_40 cse_0 cse_106 cse_194;
let cse_197 := cse_149 ec43541_7669_1_20 cse_15 cse_81 cse_196;
let cse_198 := cse_149 ec43541_7669_1_1 ec43541_7669_1_28 cse_68 cse_197;
let cse_199 := cse_180 ec43541_7669_1_172 cse_78 cse_171 cse_192;
let cse_200 := cse_180 ec43541_7669_1_161 cse_30 cse_169 cse_199;
let cse_201 := cse_180 ec43541_7669_1_155 R cse_168 cse_200;
let cse_202 := cse_180 ec43541_7669_1_149 cse_108 cse_165 cse_201;
let cse_203 := cse_180 ec43541_7669_1_131 cse_107 cse_163 cse_202;
let cse_204 := cse_180 ec43541_7669_1_119 cse_134 cse_139 cse_203;
let cse_205 := cse_180 ec43541_7669_1_110 cse_44 cse_133 cse_204;
let cse_206 := cse_180 ec43541_7669_1_93 cse_61 cse_123 cse_205;
let cse_207 := cse_180 ec43541_7669_1_72 cse_12 cse_105 cse_206;
let cse_208 := cse_180 ec43541_7669_1_36 cse_6 cse_82 cse_207;
let cse_209 := cse_180 ec43541_7669_1_24 cse_37 cse_23 cse_208;
let cse_210 := cse_180 ec43541_7669_1_3 U ec43541_7669_1_89 cse_209;
@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_129 cse_50) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_129 cse_50)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_129 cse_50 h;
  let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_50 cse_129 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_50 cse_51) cse_0_1;
  OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard cse_32 cse_78 (fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_32 cse_78) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 3476) ec43541_7669_1_137 cse_148 (Nat.add ec43541_7669_1_293 ec43541_7669_1_299) (cse_156 ec43541_7669_1_293 ec43541_7669_1_299 Bool.true Bool.false (cse_156 ec43541_7669_1_274 ec43541_7669_1_265 Bool.false Bool.true (cse_158 ec43541_7669_1_271 Bool.false (nat_lit 99) (cse_154 cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_0 ec43541_7669_1_165) ec43541_7669_1_199 ec43541_7669_1_248 (cse_152 ec43541_7669_1_126 cse_40 cse_144 cse_153) (cse_155 cse_0 ec43541_7669_1_165 ec43541_7669_1_174 ec43541_7669_1_184 (cse_151 ec43541_7669_1_40 cse_0 cse_106 cse_194) (cse_161 (nat_lit 1) cse_195)) (ec43541_7669_1_31 cse_27 U (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_48 cse_27 ec43541_7669_1_103 (ec43541_7669_1_27 ec43541_7669_1_28 cse_16 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (cse_70 (ec43541_7669_1_127 ec43541_7669_1_203) ec43541_7669_1_28 cse_16 ec43541_7669_1_59 ec43541_7669_1_82 cse_143 cse_135 (nat_lit 0) ((by decide +kernel)) (cse_74 ec43541_7669_1_203 Bool.true Bool.false cse_142 cse_172)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 2400) ec43541_7669_1_84 cse_104 (Nat.add ec43541_7669_1_242 ec43541_7669_1_287) cse_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 2) U) (ec43541_7669_1_101 ec43541_7669_1_38) (Nat.mul (nat_lit 2) ec43541_7669_1_135) (cse_109 ec43541_7669_1_38 cse_27 cse_21 cse_146) (cse_117 U ec43541_7669_1_135 (nat_lit 2) (cse_111 ec43541_7669_1_16 U ec43541_7669_1_212 cse_164)) (nat_lit 99) ((by decide +kernel)) Bool.true (cse_118 ec43541_7669_1_242 ec43541_7669_1_287 Bool.true Bool.false (cse_118 ec43541_7669_1_198 ec43541_7669_1_141 Bool.true Bool.true (cse_114 ec43541_7669_1_157 ec43541_7669_1_52 ec43541_7669_1_134 ec43541_7669_1_123 (cse_117 ec43541_7669_1_151 ec43541_7669_1_120 (nat_lit 100) (cse_111 ec43541_7669_1_13 ec43541_7669_1_151 ec43541_7669_1_99 cse_167)) (cse_116 ec43541_7669_1_28 ec43541_7669_1_107 (nat_lit 70) cse_174) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2) (cse_115 ec43541_7669_1_118 Bool.true (nat_lit 29) (cse_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_112) cse_174 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_118 ec43541_7669_1_202 ec43541_7669_1_281 Bool.false Bool.false (cse_115 ec43541_7669_1_189 Bool.false (nat_lit 99) (cse_119 ec43541_7669_1_28 U ec43541_7669_1_104 ec43541_7669_1_138 (cse_111 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2400)) cse_170) cse_166 hU)) (cse_118 ec43541_7669_1_219 ec43541_7669_1_258 Bool.false Bool.false (cse_115 ec43541_7669_1_213 Bool.false
    (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_112 cse_6 U ec43541_7669_1_154 ec43541_7669_1_138 (cse_111 ec43541_7669_1_70 cse_6 cse_79 cse_110) cse_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).2)) (cse_115 ec43541_7669_1_255 Bool.false (nat_lit 99) (cse_119 cse_27 (cse_22 ec43541_7669_1_165) ec43541_7669_1_150 ec43541_7669_1_216 (cse_111 ec43541_7669_1_38 cse_27 cse_21 cse_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_112 cse_6 ec43541_7669_1_165 ec43541_7669_1_152 ec43541_7669_1_136 (cse_109 ec43541_7669_1_70 cse_6 cse_79 cse_110) (cse_116 ec43541_7669_1_151 ec43541_7669_1_125 (nat_lit 1) (cse_109 ec43541_7669_1_13 ec43541_7669_1_151 ec43541_7669_1_99 cse_167))) (ec43541_7669_1_31 cse_16 (Real.exp U) cse_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 16) ec43541_7669_1_43 cse_77 (Nat.add ec43541_7669_1_207 ec43541_7669_1_159) cse_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Real.exp U)) (ec43541_7669_1_49 ec43541_7669_1_9) (Nat.mul (nat_lit 2) ec43541_7669_1_114) (cse_88 ec43541_7669_1_9 cse_16 ec43541_7669_1_87 cse_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_89 (Real.exp U) ec43541_7669_1_114 (nat_lit 2) (cse_87 ec43541_7669_1_17 (Real.exp U) cse_46 cse_86)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_89 ec43541_7669_1_207 ec43541_7669_1_159 Bool.false Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_89 cse_16 cse_13 ec43541_7669_1_98 ec43541_7669_1_168 (cse_87 ec43541_7669_1_9 cse_16 ec43541_7669_1_87 cse_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_89 (Real.exp U) ec43541_7669_1_28 ec43541_7669_1_109 ec43541_7669_1_75 cse_132 (cse_88 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_145)) cse_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_89 ec43541_7669_1_28 (Real.exp U) ec43541_7669_1_60 ec43541_7669_1_109 (cse_87 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_145) cse_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec43541_7669_1_15 cse_11 (Nat.add ec43541_7669_1_147 ec43541_7669_1_77) ec43541_7669_1_28 (Real.exp U) ec43541_7669_1_35 (ec43541_7669_1_30 ec43541_7669_1_0) cse_125 (cse_36 ec43541_7669_1_0 (Real.exp U) ec43541_7669_1_90 cse_39) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_35 ec43541_7669_1_147 ec43541_7669_1_77 Bool.true Bool.true (cse_41 ec43541_7669_1_56 (Real.exp U) ec43541_7669_1_62 ec43541_7669_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_35 ec43541_7669_1_28 ec43541_7669_1_39 (nat_lit 2) (cse_36 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_91)) (cse_38 ec43541_7669_1_0
    (Real.exp U) ec43541_7669_1_90 cse_39) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 (Real.exp U) ec43541_7669_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp U) ec43541_7669_1_56) cse_6 ec43541_7669_1_194 (ec43541_7669_1_31 (Real.exp U) ec43541_7669_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 160) ec43541_7669_1_67 cse_42 (Nat.add ec43541_7669_1_238 ec43541_7669_1_236) ec43541_7669_1_194 cse_6 (Nat.add ec43541_7669_1_106 ec43541_7669_1_140) (ec43541_7669_1_78 ec43541_7669_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_63 ec43541_7669_1_48 ec43541_7669_1_165 ec43541_7669_1_106 ec43541_7669_1_140 (cse_67 ec43541_7669_1_5 ec43541_7669_1_48 ec43541_7669_1_86 cse_130) (cse_73 ec43541_7669_1_151 ec43541_7669_1_121 (nat_lit 1) (cse_67 ec43541_7669_1_25 ec43541_7669_1_151 ec43541_7669_1_170 cse_122))) (cse_64 ec43541_7669_1_33 cse_6 ec43541_7669_1_243 cse_62) (nat_lit 9) ((by decide +kernel)) (cse_76 ec43541_7669_1_238 ec43541_7669_1_236 Bool.true Bool.true (cse_76 ec43541_7669_1_144 ec43541_7669_1_191 Bool.false Bool.true (cse_75 ec43541_7669_1_124 Bool.false (nat_lit 9) (cse_71 ec43541_7669_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_113 (nat_lit 0) (cse_64 ec43541_7669_1_5 ec43541_7669_1_48 ec43541_7669_1_86 cse_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_63) ec43541_7669_1_100))
    (cse_72 ec43541_7669_1_158 ec43541_7669_1_55 ec43541_7669_1_132 ec43541_7669_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_63 ec43541_7669_1_151 ec43541_7669_1_117 (nat_lit 10) (cse_64 ec43541_7669_1_25 ec43541_7669_1_151 ec43541_7669_1_170 cse_122)) (cse_73 ec43541_7669_1_28 ec43541_7669_1_88 (nat_lit 7) cse_147) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211 (Nat.add ec43541_7669_1_96 ec43541_7669_1_64) ec43541_7669_1_158 ec43541_7669_1_55 (Nat.mul (nat_lit 10) ec43541_7669_1_73) (Nat.mul (nat_lit 7) ec43541_7669_1_34) (ec43541_7669_1_227 ec43541_7669_1_151 ec43541_7669_1_73 (nat_lit 10) (ec43541_7669_1_224 ec43541_7669_1_11 ec43541_7669_1_151 ec43541_7669_1_85 ec43541_7669_1_222)) (ec43541_7669_1_226 ec43541_7669_1_28 ec43541_7669_1_34 (nat_lit 7) (ec43541_7669_1_223 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec43541_7669_1_286)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec43541_7669_1_225 ec43541_7669_1_157 ec43541_7669_1_52 ec43541_7669_1_96 ec43541_7669_1_64 (ec43541_7669_1_226 ec43541_7669_1_151 ec43541_7669_1_69 (nat_lit 100) (ec43541_7669_1_223 ec43541_7669_1_11 ec43541_7669_1_151 ec43541_7669_1_85 ec43541_7669_1_222)) (ec43541_7669_1_227 ec43541_7669_1_28 ec43541_7669_1_41 (nat_lit 70) (ec43541_7669_1_224 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 680)) ec43541_7669_1_286)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2)))) (cse_76 ec43541_7669_1_195 ec43541_7669_1_128 Bool.false Bool.true (cse_75 ec43541_7669_1_179 Bool.false (nat_lit 9) (cse_71 ec43541_7669_1_28 cse_6 ec43541_7669_1_94 ec43541_7669_1_139 (cse_64 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160)) cse_140) (cse_67 ec43541_7669_1_33 cse_6 ec43541_7669_1_243 cse_62) cse_84)) (cse_75 ec43541_7669_1_112 Bool.true (nat_lit 2) (cse_72 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_63) cse_147 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))) (cse_41 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_35) cse_125 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))))))))))) (cse_156 ec43541_7669_1_175 ec43541_7669_1_244 Bool.true Bool.true (cse_158 ec43541_7669_1_162 Bool.true (nat_lit 68) (cse_157 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_150) (cse_151 ec43541_7669_1_1 ec43541_7669_1_28 cse_68 cse_197) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_157 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 69) ec43541_7669_1_28) ec43541_7669_1_157 ec43541_7669_1_167 ec43541_7669_1_180 (cse_160 ec43541_7669_1_28 ec43541_7669_1_153 (nat_lit 69) (cse_152 ec43541_7669_1_1 ec43541_7669_1_28 cse_68 cse_197)) (cse_161 (nat_lit 100) cse_195) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1))) (cse_156 ec43541_7669_1_292 ec43541_7669_1_288 Bool.false Bool.false (cse_156 ec43541_7669_1_262 ec43541_7669_1_278 Bool.false Bool.false (cse_158 ec43541_7669_1_260 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_150 cse_43 cse_28 ec43541_7669_1_237 ec43541_7669_1_148 (cse_159 cse_15 cse_0 ec43541_7669_1_166 ec43541_7669_1_171 (cse_152 ec43541_7669_1_20 cse_15 cse_81 cse_196) (cse_152 ec43541_7669_1_40 cse_0 cse_106 cse_194)) (cse_151 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3476)) cse_198) cse_127)) (cse_158 ec43541_7669_1_276 Bool.false (nat_lit 99) (cse_154 cse_83 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_45 cse_40) ec43541_7669_1_185 ec43541_7669_1_259 (cse_152 ec43541_7669_1_97 cse_83 cse_128 cse_189) (cse_155 cse_45 cse_40 ec43541_7669_1_192 ec43541_7669_1_197 (cse_151 ec43541_7669_1_116 cse_45 cse_138 cse_188) (cse_151 ec43541_7669_1_126 cse_40 cse_144 cse_153)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s845 Bool.false cse_26 cse_27).1 (ec43541_7669_1_45 cse_6 cse_27 cse_84 (ec43541_7669_1_18 (nat_lit 0) (Real.exp U) cse_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).1
    (ec43541_7669_1_68 cse_47 (Nat.add ec43541_7669_1_203 ec43541_7669_1_83) (Real.exp U) cse_16 ec43541_7669_1_105 ec43541_7669_1_82 cse_126 cse_135 (nat_lit 0) ((by decide +kernel)) Bool.false (cse_65 ec43541_7669_1_203 ec43541_7669_1_83 Bool.false Bool.false cse_172 (cse_60 ec43541_7669_1_37 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_59 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_52 ec43541_7669_1_28 ec43541_7669_1_59 cse_143) cse_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 4) ec43541_7669_1_6 ec43541_7669_1_92 (Nat.add (nat_lit 0) ec43541_7669_1_19) ec43541_7669_1_37 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_6 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 4) ec43541_7669_1_6 ec43541_7669_1_92 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec43541_7669_1_129) ec43541_7669_1_133 (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec43541_7669_1_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_19 ec43541_7669_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 4) ec43541_7669_1_6 ec43541_7669_1_92 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec43541_7669_1_129) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))))))
    (cse_156 ec43541_7669_1_254 ec43541_7669_1_266 Bool.false Bool.false (cse_158 ec43541_7669_1_247 Bool.false (nat_lit 99) (cse_154 cse_45 cse_15 ec43541_7669_1_188 ec43541_7669_1_164 (cse_152 ec43541_7669_1_116 cse_45 cse_138 cse_188) (cse_151 ec43541_7669_1_20 cse_15 cse_81 cse_196) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false cse_29 (ec43541_7669_1_4 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 cse_20 M hd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_20).1 cse_120))) (cse_158 ec43541_7669_1_264 Bool.false (nat_lit 99) (cse_154 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_28 ec43541_7669_1_163) cse_83 ec43541_7669_1_234 ec43541_7669_1_181 (cse_159 cse_28 ec43541_7669_1_163 ec43541_7669_1_146 ec43541_7669_1_182 (cse_152 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3476)) cse_198) (cse_160 ec43541_7669_1_151 ec43541_7669_1_176 (nat_lit 2) (cse_152 ec43541_7669_1_74 ec43541_7669_1_151 cse_121 cse_191))) (cse_151 ec43541_7669_1_97 cse_83 cse_128 cse_189) (ec43541_7669_1_14 (nat_lit 2) (nat_lit 0) cse_8 cse_78 cse_97 h)))))) ((by decide +kernel))) fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt cse_78 cse_32) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 92) ec43541_7669_1_183 cse_175 (Nat.add ec43541_7669_1_303 ec43541_7669_1_304) (cse_183 ec43541_7669_1_303 ec43541_7669_1_304 Bool.true Bool.true (cse_183 ec43541_7669_1_296 ec43541_7669_1_301 Bool.true Bool.false
    (cse_183 ec43541_7669_1_272 ec43541_7669_1_285 Bool.false Bool.true (cse_184 U cse_8 ec43541_7669_1_196 ec43541_7669_1_253 (cse_179 ec43541_7669_1_3 U ec43541_7669_1_89 cse_209) cse_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_s845 U ec43541_7669_1_28 (ec43541_7669_1_4 M) U cse_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 cse_3 U cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 U ec43541_7669_1_28 cse_3 ec43541_7669_1_28 cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 U) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec43541_7669_1_28) cse_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 U)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec43541_7669_1_44 U (ec43541_7669_1_4 M)) cse_8 cse_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 U (ec43541_7669_1_4 M) cse_3 cse_14 cse_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 U) cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 (ec43541_7669_1_4 M) cse_3 ec43541_7669_1_28 cse_3 cse_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec43541_7669_1_4 M) U cse_14 cse_3 cse_31 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 U) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 (ec43541_7669_1_4 M) ec43541_7669_1_28 cse_3 cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 cse_3)))) cse_7
    ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 M).2 cse_55))) (cse_183 ec43541_7669_1_208 ec43541_7669_1_268 Bool.true Bool.false (cse_181 ec43541_7669_1_201 Bool.true (nat_lit 2) (cse_182 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_7669_1_28 (nat_lit 0) ec43541_7669_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_176) (cse_177 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92)) cse_210) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_186 cse_44 cse_61 ec43541_7669_1_221 ec43541_7669_1_218 (cse_179 ec43541_7669_1_110 cse_44 cse_133 cse_204) (cse_177 ec43541_7669_1_93 cse_61 cse_123 cse_205) cse_49.2))) (cse_183 ec43541_7669_1_291 ec43541_7669_1_298 Bool.false Bool.false (cse_183 ec43541_7669_1_261 ec43541_7669_1_273 Bool.false Bool.false (cse_187 cse_6 U ec43541_7669_1_209 ec43541_7669_1_200 (cse_179 ec43541_7669_1_36 cse_6 cse_82 cse_207) (cse_177 ec43541_7669_1_3 U ec43541_7669_1_89 cse_209) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).2) (cse_187 cse_12 R ec43541_7669_1_214 ec43541_7669_1_240 (cse_179 ec43541_7669_1_72 cse_12 cse_105 cse_206) (cse_177 ec43541_7669_1_155 R cse_168 cse_200) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 R).2)) (cse_183 ec43541_7669_1_290 ec43541_7669_1_280 Bool.false Bool.false (cse_186 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add R cse_30) cse_44 ec43541_7669_1_279 ec43541_7669_1_220
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_176 R cse_30 ec43541_7669_1_241 ec43541_7669_1_245 (cse_179 ec43541_7669_1_155 R cse_168 cse_200) (cse_179 ec43541_7669_1_161 cse_30 cse_169 cse_199)) (cse_177 ec43541_7669_1_110 cse_44 cse_133 cse_204) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 R cse_30)) (cse_187 cse_108 cse_78 ec43541_7669_1_235 ec43541_7669_1_249 (cse_179 ec43541_7669_1_149 cse_108 cse_165 cse_201) (cse_177 ec43541_7669_1_172 cse_78 cse_171 cse_192) cse_69.2.2.1)))) (cse_183 ec43541_7669_1_300 ec43541_7669_1_302 Bool.true Bool.true (cse_183 ec43541_7669_1_282 ec43541_7669_1_294 Bool.false Bool.true (cse_186 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_8) cse_30 ec43541_7669_1_256 ec43541_7669_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_176 cse_8 ec43541_7669_1_252 (nat_lit 8) (cse_179 ec43541_7669_1_177 cse_8 cse_173 cse_178)) (cse_177 ec43541_7669_1_161 cse_30 cse_169 cse_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_30 cse_8 Bool.false (nat_lit 8) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec43541_7669_1_145 cse_8 Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 8))))) (cse_183 ec43541_7669_1_269 ec43541_7669_1_283 Bool.true Bool.false (cse_182 cse_61 cse_134 ec43541_7669_1_217 ec43541_7669_1_229 (cse_179 ec43541_7669_1_93 cse_61 cse_123 cse_205) (cse_177 ec43541_7669_1_119 cse_134 cse_139 cse_203)
    (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false cse_50 cse_129 cse_0_1 cse_51)) (cse_187 cse_37 (cse_22 cse_12) ec43541_7669_1_206 ec43541_7669_1_263 (cse_179 ec43541_7669_1_24 cse_37 cse_23 cse_208) (cse_185 cse_6 cse_12 ec43541_7669_1_210 ec43541_7669_1_215 (cse_177 ec43541_7669_1_36 cse_6 cse_82 cse_207) (cse_177 ec43541_7669_1_72 cse_12 cse_105 cse_206)) (cse_34.2.2.2.2.2.2.2.2.2.2.1 (cse_34.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 U).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 R).1))))) (cse_183 ec43541_7669_1_297 ec43541_7669_1_295 Bool.false Bool.true (cse_183 ec43541_7669_1_289 ec43541_7669_1_267 Bool.false Bool.false (cse_187 cse_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_107 cse_108) ec43541_7669_1_228 ec43541_7669_1_277 (cse_179 ec43541_7669_1_119 cse_134 cse_139 cse_203) (cse_185 cse_107 cse_108 ec43541_7669_1_230 ec43541_7669_1_233 (cse_177 ec43541_7669_1_131 cse_107 cse_163 cse_202) (cse_177 ec43541_7669_1_149 cse_108 cse_165 cse_201)) (cse_137.2.2.2.2.1 cse_1)) (cse_184 cse_107 cse_37 ec43541_7669_1_231 ec43541_7669_1_204 (cse_179 ec43541_7669_1_131 cse_107 cse_163 cse_202) (cse_177 ec43541_7669_1_24 cse_37 cse_23 cse_208) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false cse_101 cse_19 hn (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_103) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_137.1 (cse_69.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_16 cse_190))) cse_1))))) (cse_183 ec43541_7669_1_275 ec43541_7669_1_284 Bool.false Bool.true (cse_181 ec43541_7669_1_270 Bool.false (nat_lit 2) (cse_184 ec43541_7669_1_28 cse_8 ec43541_7669_1_193 ec43541_7669_1_253 (cse_179 (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92)) cse_210) cse_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_s845 cse_8 ec43541_7669_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt cse_8 ec43541_7669_1_28) cse_28 ec43541_7669_1_48 (ec43541_7669_1_27 cse_8 ec43541_7669_1_28 cse_97) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec43541_7669_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_28 ec43541_7669_1_100 (ec43541_7669_1_68 cse_90 (Nat.add ec43541_7669_1_115 ec43541_7669_1_239) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_28 (nat_lit 0) ec43541_7669_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_96)
    (cse_93 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_162) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_99 ec43541_7669_1_115 ec43541_7669_1_239 Bool.false Bool.false (cse_102 cse_15 (nat_lit 0) ec43541_7669_1_91 cse_98 (cse_92 ec43541_7669_1_0 cse_15 cse_48 cse_141) cse_120) (cse_99 ec43541_7669_1_122 ec43541_7669_1_205 Bool.false Bool.false (cse_102 cse_0 (nat_lit 0) ec43541_7669_1_105 cse_98 (cse_92 ec43541_7669_1_15 cse_0 cse_80 cse_95) (ec43541_7669_1_79 cse_0 ec43541_7669_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec43541_7669_1_28 U hU OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_96 cse_43 cse_28 ec43541_7669_1_173 ec43541_7669_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_96 cse_15 cse_0 ec43541_7669_1_82 ec43541_7669_1_111 (cse_93 ec43541_7669_1_0 cse_15 cse_48 cse_141) (cse_93 ec43541_7669_1_15 cse_0 cse_80 cse_95)) (cse_92 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_162) cse_127))))))))) (cse_182 cse_78 cse_32 ec43541_7669_1_250 ec43541_7669_1_257 (cse_179 ec43541_7669_1_172 cse_78 cse_171 cse_192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_176 cse_8 ec43541_7669_1_253 (nat_lit 4) cse_193) h))))) ((by decide +kernel))))

/-! ## Quotient -/

omit [NumberField L] in
lemma Modest.mul_bound {p : MvPolynomial ι ℤ} (hp : Modest b M R p)
    (y : 𝓞 L) (J : ℝ) (α : Mon ι (s - 1)) (v : InfinitePlace L) (hy : v (y : L) ≤ exp J) :
    v (((y • jetAt s b p) α : 𝓞 L) : L) ≤ exp (J + R) := by
  change v (algebraMap (𝓞 L) L (y * jetAt s b p α)) ≤ _
  rw [map_mul, map_mul, exp_add]
  exact mul_le_mul hy (hp.coeff_le α.val v) (apply_nonneg v _) (exp_pos _).le

variable [Finite ι]

local notation "I" => Mon ι (s - 1)
local notation "j" => Fintype.card I

theorem _root_.ec43541_9219_1_23 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_15) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9219_1_15 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9219_1_15 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9219_1_15 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec43541_9219_1_15

theorem _root_.ec43541_9219_1_27 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_15) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9219_1_15 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9219_1_15 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec43541_9219_1_15 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9219_1_15 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec43541_9219_1_15

theorem _root_.ec43541_9219_1_28 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_15) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9219_1_15 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9219_1_15 s «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec43541_9219_1_15

theorem _root_.ec43541_9219_1_32 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_15) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9219_1_15 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9219_1_15 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9219_1_15 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec43541_9219_1_15

theorem _root_.ec43541_9219_1_33 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_15), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9219_1_15 s ec43541_9219_1_15 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec43541_9219_1_15

theorem _root_.ec43541_9219_1_70 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9219_1_22 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_9219_1_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec43541_9219_1_22 ec43541_9219_1_13 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec43541_9219_1_10))

theorem _root_.ec43541_9919_1_53 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_23) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 s «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 20) ec43541_9919_1_23

theorem _root_.ec43541_9919_1_57 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_33) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec43541_9919_1_33 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_9919_1_33 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_33 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 36) ec43541_9919_1_33

theorem _root_.ec43541_9919_1_60 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_23), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 s ec43541_9919_1_23 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 20) ec43541_9919_1_23

theorem _root_.ec43541_9919_1_61 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_33) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_9919_1_33 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_9919_1_33 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 36) ec43541_9919_1_33 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_9919_1_33 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 36) ec43541_9919_1_33

theorem _root_.ec43541_9919_1_62 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_33), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec43541_9919_1_33 s ec43541_9919_1_33 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 36) ec43541_9919_1_33

theorem _root_.ec43541_9919_1_64 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_23) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_23 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 20) ec43541_9919_1_23

theorem _root_.ec43541_9919_1_66 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_33) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec43541_9919_1_33 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec43541_9919_1_33 s «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 36) ec43541_9919_1_33

theorem _root_.ec43541_9919_1_68 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_33) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec43541_9919_1_33 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_9919_1_33 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_33 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 36) ec43541_9919_1_33

theorem _root_.ec43541_9919_1_72 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_23) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_23 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 20) ec43541_9919_1_23

theorem _root_.ec43541_9919_1_74 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_23) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec43541_9919_1_23 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 20) ec43541_9919_1_23

theorem _root_.ec43541_9919_1_85 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

theorem _root_.ec43541_9919_1_86 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_42 → @LE.le Real Real.instLE ec43541_9919_1_42 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_42

theorem _root_.ec43541_9919_1_90 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_51), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9919_1_51 s ec43541_9919_1_51 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec43541_9919_1_51

theorem _root_.ec43541_9919_1_95 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_51) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9919_1_51 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9919_1_51 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec43541_9919_1_51 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9919_1_51 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec43541_9919_1_51

theorem _root_.ec43541_9919_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_51) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9919_1_51 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9919_1_51 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_51 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec43541_9919_1_51

theorem _root_.ec43541_9919_1_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_51) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9919_1_51 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9919_1_51 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_51 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec43541_9919_1_51

theorem _root_.ec43541_9919_1_107 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_51) («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9919_1_51 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec43541_9919_1_51 s «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec43541_9919_1_51

theorem _root_.ec43541_9919_1_125 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_89 → @LE.le Real Real.instLE ec43541_9919_1_89 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_89

theorem _root_.ec43541_9919_1_152 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_9919_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true)

theorem _root_.ec43541_9919_1_212 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec43541_9919_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec43541_9919_1_42)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_9919_1_80 ec43541_9919_1_42 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec43541_9919_1_36)

theorem _root_.ec43541_9919_1_217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189 ec43541_9919_1_32 ec43541_9919_1_189 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189

theorem _root_.ec43541_9919_1_219 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_32 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189

theorem _root_.ec43541_9919_1_220 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_32 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189

theorem _root_.ec43541_9919_1_229 :
    @LE.le Real Real.instLE ec43541_9919_1_203 ec43541_9919_1_19 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_9919_1_19 ec43541_9919_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true)

theorem _root_.ec43541_9919_1_239 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec43541_9919_1_192) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec43541_9919_1_42)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_9919_1_192 ec43541_9919_1_42 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 4))

theorem _root_.ec43541_9919_1_242 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec43541_9919_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec43541_9919_1_42)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_9919_1_203 ec43541_9919_1_42 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845

theorem _root_.ec43541_9919_1_260 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_70 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234

theorem _root_.ec43541_9919_1_261 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 ec43541_9919_1_70 ec43541_9919_1_234 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234

theorem _root_.ec43541_9919_1_263 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) «d» x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 «d» t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234

theorem _root_.ec43541_9919_1_264 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_70 «d») :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234

theorem _root_.ec43541_9919_1_267 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 ec43541_9919_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 ec43541_9919_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_23 «d») :=
  ec43541_9919_1_64 ec43541_9919_1_253

theorem _root_.ec43541_9919_1_268 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 ec43541_9919_1_253 ec43541_9919_1_23 ec43541_9919_1_253 :=
  ec43541_9919_1_60 ec43541_9919_1_253

theorem _root_.ec43541_9919_1_270 :
    ∀ («d» : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) «d»), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 ec43541_9919_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) «d») (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) «d» x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23 ec43541_9919_1_253) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_23 «d») :=
  ec43541_9919_1_72 ec43541_9919_1_253

theorem _root_.ec43541_9919_1_290 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_80 :=
  ec43541_9919_1_86 ec43541_9919_1_80 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_9919_1_80 ec43541_9919_1_42 ec43541_9919_1_212)

theorem _root_.ec43541_9919_1_291 :
    @LE.le Real Real.instLE ec43541_9919_1_42 ec43541_9919_1_203 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_9919_1_203 ec43541_9919_1_42 ec43541_9919_1_242

theorem _root_.ec43541_9919_1_295 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189 ec43541_9919_1_16 ec43541_9919_1_115 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189 ec43541_9919_1_16 ec43541_9919_1_19 ec43541_9919_1_115 ec43541_9919_1_217

theorem _root_.ec43541_9919_1_310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 ec43541_9919_1_30 ec43541_9919_1_200 :=
  ec43541_9919_1_263 ec43541_9919_1_30 ec43541_9919_1_19 ec43541_9919_1_200 ec43541_9919_1_261

theorem _root_.ec43541_9919_1_311 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec43541_9919_1_23 ec43541_9919_1_253 ec43541_9919_1_11 ec43541_9919_1_133 :=
  ec43541_9919_1_53 ec43541_9919_1_253 ec43541_9919_1_11 ec43541_9919_1_192 ec43541_9919_1_133 ec43541_9919_1_268

theorem _root_.ec43541_9919_1_317 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 ec43541_9919_1_18 ec43541_9919_1_119 :=
  ec43541_9919_1_263 ec43541_9919_1_18 ec43541_9919_1_42 ec43541_9919_1_119 ec43541_9919_1_310

theorem _root_.ec43541_10035_1_21 :
    @Eq Real ec43541_10035_1_12 ec43541_10035_1_12 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec43541_10035_1_12

set_option maxRecDepth 4000000 in
/-- Small numerator and denominator by pigeonhole. For input of log-house `J`,
we only pay for this `J` in the numerator, with coefficient 1. -/
lemma quotient_s845_oai (hs : 0 < s)
    {idx : Fin d → Mon ι m} {σ : Fin d → (𝓞 L →+* ℂ)}
    (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : (d : ℝ) * j ≤ exp U)
    (hdeg : s * (s * m) + s ≤ M) (hR : (64 : ℝ) * j * (M * U) ≤ R)
    (y : 𝓞 L) {J : ℝ} (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    ∃ P Q : MvPolynomial ι ℤ,
      Modest b M (2 * R) P ∧ Modest b M (J + 2 * R) Q ∧
      constantCoeff (expandAt b P) ≠ 0 ∧ jetAt s b Q = y • jetAt s b P := by
  classical
  obtain ⟨idx', hi⟩ := injective_jet_sparse hz hs
  let p (a : Box (Fin d) R) := sparse idx (boxVal a)
  let q (c : Box (Fin d × I) (J + R)) := sparse idx' (boxVal c)
  have hm : m ≤ M := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec43541_9219_1_3 s);
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec43541_9219_1_10 s hs;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec43541_9219_1_3 s);
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec43541_9219_1_3 s);
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec43541_9219_1_3 M);
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec43541_9219_1_3 m);
let cse_6 := ec43541_9219_1_18 (ec43541_9219_1_3 s) ec43541_9219_1_58;
let cse_7 := ec43541_9219_1_33 cse_6;
let cse_8 := ec43541_9219_1_32 cse_6;
let cse_9 := ec43541_9219_1_4 (ec43541_9219_1_3 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_2;
let cse_11 := ec43541_9219_1_23 cse_6;
let cse_12 := ec43541_9219_1_28 cse_6;
let cse_13 := ec43541_9219_1_26 cse_6;
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec43541_9219_1_0 (ec43541_9219_1_3 s) ec43541_9219_1_40;
let cse_15 := cse_3 (ec43541_9219_1_3 m);
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_13;
let cse_17 := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) s;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 8) ec43541_9219_1_7 cse_14;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 8) ec43541_9219_1_7 cse_14;
let cse_20 := cse_17 m;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 8) ec43541_9219_1_7 cse_14;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec43541_9219_1_7 cse_14;
let cse_23 := @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec43541_9219_1_3 s);
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_22;
let cse_25 := ec43541_9219_1_3 cse_20;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9219_1_22 (ec43541_9219_1_3 s) ec43541_9219_1_70 cse_1.1;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 s cse_20;
let cse_28 := cse_23 (ec43541_9219_1_3 m);
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_28;
let cse_30 := cse_12 ec43541_9219_1_9 (ec43541_9219_1_3 s) ec43541_9219_1_58 cse_7;
let cse_31 := cse_3 cse_28;
let cse_32 := cse_17 cse_20;
let cse_33 := ec43541_9219_1_3 cse_32;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) cse_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44));
let cse_35 := cse_23 cse_25;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_33;
let cse_37 := cse_23 cse_28;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_35;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 8) ec43541_9219_1_7 cse_14 ec43541_9219_1_0 (ec43541_9219_1_3 s) ec43541_9219_1_40 cse_19;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_37;
let cse_41 := cse_12 ec43541_9219_1_1 ec43541_9219_1_22 ec43541_9219_1_34 cse_30;
let cse_42 := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) cse_32 s;
let cse_43 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_5 cse_5 cse_34;
let cse_44 := ec43541_9219_1_3 cse_42;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 cse_42 M hdeg;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_44;
let cse_47 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_8 ec43541_9219_1_20 cse_43;
let cse_48 := ec43541_9219_1_6 cse_44 cse_9;
let cse_49 := ec43541_9219_1_18 cse_33 cse_48;
let cse_50 := ec43541_9219_1_33 cse_49;
let cse_51 := ec43541_9219_1_23 cse_49;
let cse_52 := ec43541_9219_1_32 cse_49;
let cse_53 := ec43541_9219_1_28 cse_49;
let cse_54 := ec43541_9219_1_26 cse_49;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_54;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_54;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_54;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_54;
let cse_59 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_17 cse_40 cse_47;
let cse_60 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_30 cse_46 cse_59;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_37 cse_4 cse_60;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 (ec43541_9219_1_3 s) cse_25 cse_28 cse_35 cse_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 s m);
let cse_63 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_43 cse_36 cse_61;
let cse_64 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_45 cse_38 cse_63;
let cse_65 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec43541_9219_1_48 cse_2 cse_64;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec43541_9219_1_49 cse_65;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 44) ec43541_9219_1_49 cse_65;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 44) ec43541_9219_1_49 cse_65;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 44) ec43541_9219_1_49 cse_65;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 44) ec43541_9219_1_49 cse_65;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_66;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_66;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_66;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_66;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_66 cse_2;
let cse_76 := cse_51 ec43541_9219_1_9 cse_33 cse_48 cse_50;
let cse_77 := cse_53 ec43541_9219_1_9 cse_33 cse_48 cse_50;
let cse_78 := cse_53 ec43541_9219_1_1 cse_44 cse_9 cse_77;
let cse_79 := cse_52 ec43541_9219_1_1 cse_44 cse_9 cse_77;
let cse_80 := cse_51 (nat_lit 1) (ec43541_9219_1_3 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_78;
let cse_81 := cse_69 ec43541_9219_1_48 cse_2 cse_64 cse_68;
let cse_82 := cse_70 ec43541_9219_1_48 cse_2 cse_64 cse_68;
let cse_83 := cse_69 ec43541_9219_1_45 cse_38 cse_63 cse_81;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_33 (ec43541_9219_1_3 s)) cse_44 ec43541_9219_1_57 ec43541_9219_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_54 cse_33 (ec43541_9219_1_3 s) ec43541_9219_1_41 ec43541_9219_1_24 (cse_52 ec43541_9219_1_9 cse_33 cse_48 cse_50) (cse_52 (nat_lit 1) (ec43541_9219_1_3 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_78)) (cse_51 ec43541_9219_1_1 cse_44 cse_9 cse_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add_s845 cse_32 s);
let cse_85 := cse_69 ec43541_9219_1_43 cse_36 cse_61 cse_83;
let cse_86 := cse_69 ec43541_9219_1_37 cse_4 cse_60 cse_85;
let cse_87 := cse_69 ec43541_9219_1_30 cse_46 cse_59 cse_86;
let cse_88 := cse_69 ec43541_9219_1_17 cse_40 cse_47 cse_87;
let cse_89 := cse_69 ec43541_9219_1_8 ec43541_9219_1_20 cse_43 cse_88;
let cse_90 := cse_69 ec43541_9219_1_5 cse_5 cse_34 cse_89;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec43541_9219_1_15 cse_49 (Nat.add ec43541_9219_1_46 ec43541_9219_1_79) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_44 (nat_lit 0) ec43541_9219_1_35 cse_55 cse_79 (nat_lit 0) ((by decide +kernel)) (cse_58 ec43541_9219_1_46 ec43541_9219_1_79 Bool.false Bool.true (cse_56 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_33 (nat_lit 0) ec43541_9219_1_42 cse_57 cse_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_32).1) (cse_58 ec43541_9219_1_36 ec43541_9219_1_73 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec43541_9219_1_3 s) (nat_lit 0) ec43541_9219_1_25 cse_57 cse_80 cse_26) cse_84));
@Classical.byContradiction (@LE.le Nat instLENat m M) fun (h : Not (@LE.le Nat instLENat m M)) ↦
  let cse_0_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_s845 m M h).1;
  let cse_1_1 := cse_15.1 cse_26 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec43541_9219_1_3 M) (ec43541_9219_1_3 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 M).1 cse_0_1);
  let cse_2_1 := cse_31.1 cse_26 cse_1_1;
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 44) ec43541_9219_1_49 cse_65 (Nat.add ec43541_9219_1_95 ec43541_9219_1_97) (cse_72 ec43541_9219_1_95 ec43541_9219_1_97 Bool.false Bool.true (cse_72 ec43541_9219_1_91 ec43541_9219_1_93 Bool.false Bool.false (cse_72 ec43541_9219_1_85 ec43541_9219_1_66 Bool.false Bool.false (cse_73 cse_36 cse_46 ec43541_9219_1_69 ec43541_9219_1_64 (cse_70 ec43541_9219_1_43 cse_36 cse_61 cse_83) (cse_67 ec43541_9219_1_30 cse_46 cse_59 cse_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) cse_33 cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_35 cse_33 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_37 cse_35 cse_2_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 cse_35 cse_37 cse_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 cse_33 cse_35 cse_27)) (ec43541_9219_1_27 cse_49 (Nat.add ec43541_9219_1_73 ec43541_9219_1_39) cse_33 cse_44 ec43541_9219_1_42 ec43541_9219_1_35 cse_76 cse_79 (nat_lit 0) ((by decide +kernel)) Bool.false (cse_58 ec43541_9219_1_73 ec43541_9219_1_39 Bool.false Bool.false cse_84 (cse_56 cse_0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9219_1_25 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_54 (ec43541_9219_1_3 s) ec43541_9219_1_25 cse_80) cse_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 8) ec43541_9219_1_7 cse_14 (Nat.add ec43541_9219_1_47 ec43541_9219_1_31) cse_0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec43541_9219_1_11 ec43541_9219_1_0) (nat_lit 0) (cse_21 ec43541_9219_1_0 (ec43541_9219_1_3 s) ec43541_9219_1_40 cse_19) cse_24 (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_22 ec43541_9219_1_47 ec43541_9219_1_31 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_22 ec43541_9219_1_13 (ec43541_9219_1_3 s) ec43541_9219_1_16 ec43541_9219_1_29 (cse_21 (nat_lit 1) ec43541_9219_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) cse_39) (cse_18 ec43541_9219_1_0 (ec43541_9219_1_3 s) ec43541_9219_1_40 cse_19) (ec43541_9219_1_27 cse_6 (Nat.add ec43541_9219_1_44 ec43541_9219_1_72) ec43541_9219_1_13 (ec43541_9219_1_3 s) ec43541_9219_1_25 ec43541_9219_1_41 (cse_11 (nat_lit 1) ec43541_9219_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_41) (cse_8 ec43541_9219_1_9 (ec43541_9219_1_3 s) ec43541_9219_1_58 cse_7) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_13 ec43541_9219_1_44 ec43541_9219_1_72 Bool.false Bool.false (cse_16 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9219_1_22 (nat_lit 0) ec43541_9219_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_13) (cse_11 ec43541_9219_1_1 ec43541_9219_1_22 ec43541_9219_1_34 cse_30) ec43541_9219_1_70) (cse_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec43541_9219_1_22 ec43541_9219_1_13) (ec43541_9219_1_3 s) ec43541_9219_1_54 ec43541_9219_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_13 ec43541_9219_1_22 ec43541_9219_1_13 ec43541_9219_1_35 ec43541_9219_1_24 (cse_8 ec43541_9219_1_1 ec43541_9219_1_22 ec43541_9219_1_34 cse_30) (cse_8 (nat_lit 1) ec43541_9219_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_41)) (cse_11 ec43541_9219_1_9 (ec43541_9219_1_3 s) ec43541_9219_1_58 cse_7) cse_1.2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9219_1_13 (nat_lit 0) ec43541_9219_1_14 cse_24 (cse_18 (nat_lit 1) ec43541_9219_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) cse_39) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))) (cse_74 ec43541_9219_1_63 Bool.false (nat_lit 1) (cse_71 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9219_1_20 (nat_lit 0) ec43541_9219_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_66) (cse_67 ec43541_9219_1_8 ec43541_9219_1_20 cse_43 cse_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true)))) (cse_72 ec43541_9219_1_88 ec43541_9219_1_86 Bool.false Bool.false (cse_71 cse_38 cse_36 ec43541_9219_1_75 ec43541_9219_1_71 (cse_70 ec43541_9219_1_45 cse_38 cse_63 cse_81) (cse_67 ec43541_9219_1_43 cse_36 cse_61 cse_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true cse_33 cse_35 cse_27)) (cse_71 cse_40 cse_38 ec43541_9219_1_62 ec43541_9219_1_74 (cse_70 ec43541_9219_1_17 cse_40 cse_47 cse_87) (cse_67 ec43541_9219_1_45 cse_38 cse_63 cse_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true cse_35 cse_37 cse_62)))) (cse_72 ec43541_9219_1_92 ec43541_9219_1_96 Bool.true Bool.false (cse_72 ec43541_9219_1_82 ec43541_9219_1_80 Bool.false Bool.true (cse_73 cse_46 cse_4 ec43541_9219_1_65 ec43541_9219_1_67 (cse_70 ec43541_9219_1_30 cse_46 cse_59 cse_86) (cse_67 ec43541_9219_1_37 cse_4 cse_60 cse_85) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true cse_44 (ec43541_9219_1_3 M) cse_45 cse_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_66 cse_4 cse_5 ec43541_9219_1_68 ec43541_9219_1_56 (cse_70 ec43541_9219_1_37 cse_4 cse_60 cse_85) (cse_67 ec43541_9219_1_5 cse_5 cse_34 cse_89) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.true (ec43541_9219_1_3 M) (ec43541_9219_1_3 m) cse_0_1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_44 (ec43541_9219_1_3 M) cse_91 cse_45)))) (cse_72 ec43541_9219_1_89 ec43541_9219_1_94 Bool.false Bool.false (cse_71 (cse_10 cse_5) cse_29 ec43541_9219_1_83 ec43541_9219_1_52 (cse_75 cse_5 ec43541_9219_1_76 ec43541_9219_1_55 cse_82 (cse_70 ec43541_9219_1_5 cse_5 cse_34 cse_89)) (cse_67 (nat_lit 1) cse_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_90) (cse_15.2.2.2.2.2.2.2.2.2.2.1 cse_1_1)) (cse_72 ec43541_9219_1_90 ec43541_9219_1_87 Bool.false Bool.false (cse_71 (cse_10 cse_29) cse_40 ec43541_9219_1_81 ec43541_9219_1_61 (cse_75 cse_29 ec43541_9219_1_76 ec43541_9219_1_53 cse_82 (cse_70 (nat_lit 1) cse_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_90)) (cse_67 ec43541_9219_1_17 cse_40 cse_47 cse_87) (cse_31.2.2.2.2.2.2.2.2.2.2.1 cse_2_1)) (cse_74 ec43541_9219_1_84 Bool.false (nat_lit 1) (cse_73 ec43541_9219_1_20 cse_2 ec43541_9219_1_60 ec43541_9219_1_77 (cse_70 ec43541_9219_1_8 ec43541_9219_1_20 cse_43 cse_88) (cse_67 ec43541_9219_1_48 cse_2 cse_64 cse_68) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec43541_9219_1_13 (ec43541_9219_1_3 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 s).2 cse_26) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))))))) ((by decide +kernel))))
  have hM : 1 ≤ M := by omega
  have hj : 1 ≤ (j : ℝ) := by exact_mod_cast Fintype.card_pos
  let E := 8 * (M * U)
  have hp a : Modest b M (R + E) (p a) :=
    modest_box idx hm hM hU hb (by
      rw [Fintype.card_fin]
      exact (le_mul_of_one_le_right (by positivity) hj).trans hc) a
  have hq c : Modest b M (J + R + E) (q c) :=
    modest_box idx' hdeg hM hU hb (by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hc) c

  have hpb a (α : I) (v : InfinitePlace L) :
      v (((y • jetAt s b (p a)) α : 𝓞 L) : L) ≤ exp (J + R + E) := by
    rw [add_assoc]
    exact (hp a).mul_bound y J α v (hy v)
  have hE : j * (E + 4) < R := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R;
let cse_1 := ec43541_9919_1_59 (ec43541_9919_1_10 M);
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true U;
let cse_3 := cse_1 U;
let cse_4 := ec43541_9919_1_86 U OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hU;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec43541_9919_1_10 M);
let cse_6 := cse_1 ec43541_9919_1_42;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec43541_9919_1_36 M hM;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec43541_9919_1_10 M) U;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_3;
let cse_10 := ec43541_9919_1_59 U cse_6;
let cse_11 := ec43541_9919_1_59 ec43541_9919_1_193 cse_3;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_3;
let cse_13 := ec43541_9919_1_0 cse_5 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_27 cse_0 ec43541_9919_1_202;
let cse_15 := cse_8.2.2.2.2;
let cse_16 := ec43541_9919_1_48 cse_9;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_9 ec43541_9919_1_21;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_11 ec43541_9919_1_192;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 cse_11 ec43541_9919_1_192;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_11;
let cse_21 := @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) s ec43541_9919_1_36;
let cse_22 := ec43541_9919_1_4 cse_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36));
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec43541_9919_1_13 cse_11 ec43541_9919_1_148;
let cse_24 := ec43541_9919_1_35 cse_20 ec43541_9919_1_101;
let cse_25 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_50 ec43541_9919_1_203 cse_14;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec43541_9919_1_193 cse_3 Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 8));
let cse_27 := ec43541_9919_1_35 cse_2 cse_13;
let cse_28 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec43541_9919_1_55 cse_20 ec43541_9919_1_285;
let cse_29 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec43541_9919_1_25 cse_20 ec43541_9919_1_201;
let cse_30 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec43541_9919_1_29 ec43541_9919_1_192 cse_23;
let cse_31 := ec43541_9919_1_34 cse_3 cse_22;
let cse_32 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) cse_11 ec43541_9919_1_192;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 32) ec43541_9919_1_111 cse_28;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 32) ec43541_9919_1_111 cse_28;
let cse_35 := ec43541_9919_1_57 cse_31;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 32) ec43541_9919_1_111 cse_28;
let cse_37 := ec43541_9919_1_62 cse_31;
let cse_38 := ec43541_9919_1_68 cse_31;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec43541_9919_1_111 cse_28;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 32) ec43541_9919_1_111 cse_28;
let cse_41 := ec43541_9919_1_71 cse_31;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_39;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_39;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_32;
let cse_45 := cse_15.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 M).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero U cse_4);
let cse_46 := cse_16 cse_24;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 40) ec43541_9919_1_54 cse_30;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 40) ec43541_9919_1_54 cse_30;
let cse_49 := ec43541_9919_1_0 cse_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 40) ec43541_9919_1_54 cse_30;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec43541_9919_1_54 cse_30;
let cse_52 := ec43541_9919_1_5 cse_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16));
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 40) ec43541_9919_1_54 cse_30;
let cse_54 := cse_16 cse_27;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_51;
let cse_56 := ec43541_9919_1_98 cse_46;
let cse_57 := ec43541_9919_1_107 cse_46;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_51;
let cse_59 := ec43541_9919_1_91 cse_46;
let cse_60 := ec43541_9919_1_90 cse_46;
let cse_61 := ec43541_9919_1_96 cse_46;
let cse_62 := ec43541_9919_1_96 cse_54;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_59;
let cse_64 := ec43541_9919_1_107 cse_54;
let cse_65 := ec43541_9919_1_90 cse_54;
let cse_66 := ec43541_9919_1_91 cse_54;
let cse_67 := ec43541_9919_1_98 cse_54;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_59;
let cse_69 := cse_8.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_80 (ec43541_9919_1_10 M) ec43541_9919_1_290 cse_7) cse_4;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_66;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_66;
let cse_72 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec43541_9919_1_58 cse_9 cse_29;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero;
let cse_74 := ec43541_9919_1_24 cse_11 cse_52;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 24) ec43541_9919_1_114 cse_72;
let cse_76 := @Fintype.card (OAI.NumberTheory.Transcendence.PolyAction.Mon ι cse_21) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite ι cse_21 ec_h2);
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 24) ec43541_9919_1_114 cse_72;
let cse_78 := ec43541_9919_1_35 cse_11 cse_49;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 24) ec43541_9919_1_114 cse_72;
let cse_80 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec43541_9919_1_114 cse_72;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 24) ec43541_9919_1_114 cse_72;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_80;
let cse_83 := ec43541_9919_1_10 cse_76;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_80;
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_11 cse_3 Bool.false (nat_lit 8) (nat_lit 0) cse_26;
let cse_86 := ec43541_9919_1_48 ec43541_9919_1_192 cse_78;
let cse_87 := ec43541_9919_1_59 cse_83;
let cse_88 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 cse_83;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 cse_83;
let cse_90 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 cse_83;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 cse_83;
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_83;
let cse_93 := ec43541_9919_1_91 cse_86;
let cse_94 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_83;
let cse_95 := ec43541_9919_1_59 ec43541_9919_1_199 cse_83;
let cse_96 := ec43541_9919_1_98 cse_86;
let cse_97 := ec43541_9919_1_96 cse_86;
let cse_98 := ec43541_9919_1_107 cse_86;
let cse_99 := ec43541_9919_1_90 cse_86;
let cse_100 := cse_87 ec43541_9919_1_42;
let cse_101 := cse_87 ec43541_9919_1_192;
let cse_102 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_93;
let cse_103 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_192 cse_74;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_93;
let cse_105 := ec43541_9919_1_9 cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20));
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_92;
let cse_107 := ec43541_9919_1_86 cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hj;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_101;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_95;
let cse_110 := ec43541_9919_1_59 cse_3 cse_83;
let cse_111 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260));
let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec43541_9919_1_67 cse_103;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_9919_1_67 cse_103;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec43541_9919_1_67 cse_103;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec43541_9919_1_67 cse_103;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec43541_9919_1_67 cse_103;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_110;
let cse_118 := cse_87 cse_10;
let cse_119 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec43541_9919_1_199 cse_83 Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 64));
let cse_120 := cse_87 cse_11;
let cse_121 := ec43541_9919_1_59 cse_95 cse_3;
let cse_122 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_95 cse_3;
let cse_123 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_120;
let cse_124 := ec43541_9919_1_4 cse_110 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36));
let cse_125 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_121;
let cse_126 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec43541_9919_1_10 M) U cse_6 (ec43541_9919_1_59 U ec43541_9919_1_42) cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec43541_9919_1_10 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 U) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 U cse_6 ec43541_9919_1_42 cse_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_6));
let cse_127 := cse_87 cse_32;
let cse_128 := cse_36 ec43541_9919_1_55 cse_20 ec43541_9919_1_285 cse_33;
let cse_129 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_127;
let cse_130 := ec43541_9919_1_0 cse_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_131 := ec43541_9919_1_66 cse_31 ec43541_9919_1_17 cse_3 cse_22 cse_37;
let cse_132 := cse_50 ec43541_9919_1_29 ec43541_9919_1_192 cse_23 cse_53;
let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_97 cse_125 cse_25;
let cse_134 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true cse_11 cse_3 Bool.false (nat_lit 8) (nat_lit 1) cse_26 ((by decide +kernel))).1 cse_69;
let cse_135 := cse_57 ec43541_9919_1_26 cse_9 cse_24 cse_60;
let cse_136 := ec43541_9919_1_22 cse_101 cse_105;
let cse_137 := cse_64 ec43541_9919_1_26 cse_9 cse_27 cse_65;
let cse_138 := ec43541_9919_1_47 cse_136;
let cse_139 := ec43541_9919_1_64 cse_136;
let cse_140 := ec43541_9919_1_60 cse_136;
let cse_141 := ec43541_9919_1_72 cse_136;
let cse_142 := cse_36 ec43541_9919_1_31 ec43541_9919_1_203 ec43541_9919_1_211 cse_128;
let cse_143 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_120 cse_101;
let cse_144 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec43541_9919_1_1 cse_95 cse_111;
let cse_145 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 260) ec43541_9919_1_28 cse_144;
let cse_146 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 260) ec43541_9919_1_28 cse_144;
let cse_147 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 260) ec43541_9919_1_28 cse_144;
let cse_148 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec43541_9919_1_28 cse_144;
let cse_149 := ec43541_9919_1_34 cse_120 cse_124;
let cse_150 := cse_75 ec43541_9919_1_58 cse_9 cse_29 cse_79;
let cse_151 := ec43541_9919_1_68 cse_149;
let cse_152 := ec43541_9919_1_57 cse_149;
let cse_153 := ec43541_9919_1_71 cse_149;
let cse_154 := ec43541_9919_1_62 cse_149;
let cse_155 := cse_50 ec43541_9919_1_13 cse_11 ec43541_9919_1_148 cse_132;
let cse_156 := cse_36 ec43541_9919_1_2 ec43541_9919_1_89 ec43541_9919_1_130 cse_142;
let cse_157 := ec43541_9919_1_35 cse_120 cse_130;
let cse_158 := cse_98 ec43541_9919_1_26 ec43541_9919_1_192 cse_78 cse_99;
let cse_159 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_147 cse_109 cse_133;
let cse_160 := cse_57 ec43541_9919_1_15 cse_20 ec43541_9919_1_101 cse_135;
let cse_161 := cse_64 ec43541_9919_1_15 cse_2 cse_13 cse_137;
let cse_162 := cse_114 ec43541_9919_1_32 ec43541_9919_1_192 cse_74 cse_112;
let cse_163 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_168 cse_9 cse_159;
let cse_164 := cse_48 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) cse_155;
let cse_165 := cse_75 ec43541_9919_1_25 cse_20 ec43541_9919_1_201 cse_150;
let cse_166 := ec43541_9919_1_48 cse_101 cse_157;
let cse_167 := ec43541_9919_1_107 cse_166;
let cse_168 := ec43541_9919_1_91 cse_166;
let cse_169 := ec43541_9919_1_96 cse_166;
let cse_170 := ec43541_9919_1_90 cse_166;
let cse_171 := ec43541_9919_1_98 cse_166;
let cse_172 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_168;
let cse_173 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_168;
let cse_174 := cse_75 ec43541_9919_1_3 ec43541_9919_1_21 ec43541_9919_1_150 cse_165;
let cse_175 := cse_98 ec43541_9919_1_15 cse_11 cse_49 cse_158;
let cse_176 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_177 cse_129 cse_163;
let cse_177 := cse_114 ec43541_9919_1_16 cse_11 cse_52 cse_162;
let cse_178 := cse_116 ec43541_9919_1_16 cse_11 cse_52 cse_162;
let cse_179 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_188 cse_92 cse_176;
let cse_180 := ec43541_9919_1_53 cse_136 ec43541_9919_1_11 cse_101 cse_105 cse_140;
let cse_181 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_190 cse_44 cse_179;
let cse_182 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 260) ec43541_9919_1_28 cse_144 ec43541_9919_1_1 cse_95 cse_111 cse_146;
let cse_183 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_205 ec43541_9919_1_20 cse_181;
let cse_184 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_210 ec43541_9919_1_19 cse_183;
let cse_185 := ec43541_9919_1_66 cse_149 ec43541_9919_1_17 cse_120 cse_124 cse_154;
let cse_186 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_215 cse_20 cse_184;
let cse_187 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 84) ec43541_9919_1_226 cse_186;
let cse_188 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 84) ec43541_9919_1_226 cse_186;
let cse_189 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec43541_9919_1_226 cse_186;
let cse_190 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 84) ec43541_9919_1_226 cse_186;
let cse_191 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 84) ec43541_9919_1_226 cse_186;
let cse_192 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_189;
let cse_193 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_189;
let cse_194 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_189;
let cse_195 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_189;
let cse_196 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_189;
let cse_197 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_189;
let cse_198 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_189;
let cse_199 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_189;
let cse_200 := cse_167 ec43541_9919_1_26 cse_101 cse_157 cse_170;
let cse_201 := cse_167 ec43541_9919_1_15 cse_120 cse_130 cse_200;
let cse_202 := cse_188 ec43541_9919_1_215 cse_20 cse_184 cse_190;
let cse_203 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec43541_9919_1_51 cse_54 (ec43541_9919_1_153 ec43541_9919_1_279) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_9 (nat_lit 0) ec43541_9919_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_66) (cse_62 ec43541_9919_1_26 cse_9 cse_27 cse_65) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_71 ec43541_9919_1_129 ec43541_9919_1_279 Bool.false Bool.false (cse_73 cse_5 (nat_lit 0) ec43541_9919_1_116 cse_70 (cse_67 (nat_lit 1) cse_5 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_161) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_123 cse_5 (ec43541_9919_1_125 ec43541_9919_1_123 ec43541_9919_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec43541_9919_1_123 ec43541_9919_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true ec43541_9919_1_80 ec43541_9919_1_42 ec43541_9919_1_212))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec43541_9919_1_80 (ec43541_9919_1_10 M) cse_7 ec43541_9919_1_290))) (cse_71 ec43541_9919_1_167 ec43541_9919_1_252 Bool.false Bool.false (cse_73 cse_2 (nat_lit 0) ec43541_9919_1_137 cse_70 (cse_67 ec43541_9919_1_15 cse_2 cse_13 cse_137) (ec43541_9919_1_125 cse_2 ec43541_9919_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec43541_9919_1_42 U hU OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_5 cse_2) cse_9 ec43541_9919_1_204 ec43541_9919_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_66 cse_5 cse_2 ec43541_9919_1_110 ec43541_9919_1_143 (cse_62 (nat_lit 1) cse_5 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_161) (cse_62 ec43541_9919_1_15 cse_2 cse_13 cse_137)) (cse_67 ec43541_9919_1_26 cse_9 cse_27 cse_65) (cse_15.2.2.2.2.2.2.1 cse_69))));
let cse_204 := cse_188 ec43541_9919_1_210 ec43541_9919_1_19 cse_183 cse_202;
let cse_205 := cse_191 ec43541_9919_1_210 ec43541_9919_1_19 cse_183 cse_202;
let cse_206 := cse_188 ec43541_9919_1_205 ec43541_9919_1_20 cse_181 cse_204;
let cse_207 := cse_122.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 260) ec43541_9919_1_28 cse_144 (Nat.add ec43541_9919_1_155 ec43541_9919_1_195) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_95 (nat_lit 0) (ec43541_9919_1_46 ec43541_9919_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_148) (cse_145 ec43541_9919_1_1 cse_95 cse_111 cse_146) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_148 ec43541_9919_1_155 ec43541_9919_1_195 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_148 ec43541_9919_1_99 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_148 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_83 (nat_lit 0) ec43541_9919_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_148) (cse_147 (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) cse_182) cse_107)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_83) cse_95 ec43541_9919_1_105 ec43541_9919_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_148 cse_83 ec43541_9919_1_49 (nat_lit 64) (cse_145 (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) cse_182)) (cse_147 ec43541_9919_1_1 cse_95 cse_111 cse_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_95 cse_83 Bool.false (nat_lit 64) (nat_lit 0) cse_119)))) cse_69;
let cse_208 := cse_188 ec43541_9919_1_190 cse_44 cse_179 cse_206;
let cse_209 := cse_188 ec43541_9919_1_188 cse_92 cse_176 cse_208;
let cse_210 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_11 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_11 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_20 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_11 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq cse_20 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.true cse_11).1 (ec43541_9919_1_61 cse_31 (Nat.add ec43541_9919_1_174 ec43541_9919_1_191) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_11 (nat_lit 0) ec43541_9919_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_41) (cse_35 (nat_lit 1) cse_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) cse_131) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_41 ec43541_9919_1_174 ec43541_9919_1_191 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_41 ec43541_9919_1_136 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_41 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_3 (nat_lit 0) ec43541_9919_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_41) (cse_38 ec43541_9919_1_17 cse_3 cse_22 cse_37) cse_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_41 cse_12 cse_11 ec43541_9919_1_127 ec43541_9919_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_41 cse_3 ec43541_9919_1_100 (nat_lit 8) (cse_35 ec43541_9919_1_17 cse_3 cse_22 cse_37)) (cse_38 (nat_lit 1) cse_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) cse_131) cse_85)))) (ec43541_9919_1_95 cse_46 (ec43541_9919_1_183 ec43541_9919_1_277) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_20 (nat_lit 0) ec43541_9919_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_59) (cse_61 ec43541_9919_1_15 cse_20 ec43541_9919_1_101 cse_135) (nat_lit 0) ((by decide +kernel)) (cse_68 ec43541_9919_1_176 ec43541_9919_1_277 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_59 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_9 (nat_lit 0) ec43541_9919_1_157 cse_63 (cse_56 ec43541_9919_1_26 cse_9 cse_24 cse_60) cse_203) (cse_68 ec43541_9919_1_129 ec43541_9919_1_249 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_59 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_21 (nat_lit 0) ec43541_9919_1_116 cse_63 (cse_56 (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189 (Nat.add ec43541_9919_1_172 ec43541_9919_1_198) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_21 (nat_lit 0) (ec43541_9919_1_39 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec43541_9919_1_221) (ec43541_9919_1_219 (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec43541_9919_1_295) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec43541_9919_1_221 ec43541_9919_1_172 ec43541_9919_1_198 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec43541_9919_1_221 ec43541_9919_1_132 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec43541_9919_1_221 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_19 (nat_lit 0) ec43541_9919_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec43541_9919_1_221) (ec43541_9919_1_220 ec43541_9919_1_16 ec43541_9919_1_19 ec43541_9919_1_115 ec43541_9919_1_217) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_203 ec43541_9919_1_19 (ec43541_9919_1_86 ec43541_9919_1_203 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 ec43541_9919_1_291) ec43541_9919_1_229))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec43541_9919_1_221 ec43541_9919_1_44 ec43541_9919_1_21 ec43541_9919_1_142 ec43541_9919_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec43541_9919_1_221 ec43541_9919_1_19 ec43541_9919_1_108 (nat_lit 3) (ec43541_9919_1_219 ec43541_9919_1_16 ec43541_9919_1_19 ec43541_9919_1_115 ec43541_9919_1_217)) (ec43541_9919_1_220 (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec43541_9919_1_295) ec43541_9919_1_85)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_59 cse_17 cse_20 ec43541_9919_1_206 ec43541_9919_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_59 cse_9 ec43541_9919_1_21 ec43541_9919_1_164 ec43541_9919_1_110 (cse_61 ec43541_9919_1_26 cse_9 cse_24 cse_60) (cse_61 (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_160)) (cse_56 ec43541_9919_1_15 cse_20 ec43541_9919_1_101 cse_135) cse_134)))));
let cse_211 := cse_188 ec43541_9919_1_177 cse_129 cse_163 cse_209;
let cse_212 := cse_188 ec43541_9919_1_168 cse_9 cse_159 cse_211;
let cse_213 := cse_188 ec43541_9919_1_147 cse_109 cse_133 cse_212;
let cse_214 := cse_188 ec43541_9919_1_97 cse_125 cse_25 cse_213;
let cse_215 := cse_188 ec43541_9919_1_50 ec43541_9919_1_203 cse_14 cse_214;
let cse_216 := cse_191 ec43541_9919_1_50 ec43541_9919_1_203 cse_14 cse_214;
let cse_217 := cse_188 ec43541_9919_1_27 cse_0 ec43541_9919_1_202 cse_215;
let cse_218 := cse_188 ec43541_9919_1_14 ec43541_9919_1_21 ec43541_9919_1_144 cse_217;
@Classical.byContradiction (@LT.lt Real Real.instLT cse_127 R) fun (h : Not (@LT.lt Real Real.instLT cse_127 R)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 84) ec43541_9919_1_226 cse_186 (Nat.add ec43541_9919_1_325 ec43541_9919_1_326) (cse_194 ec43541_9919_1_325 ec43541_9919_1_326 Bool.true Bool.false (cse_194 ec43541_9919_1_320 ec43541_9919_1_322 Bool.true Bool.false (cse_194 ec43541_9919_1_316 ec43541_9919_1_309 Bool.false Bool.true (cse_195 cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_20 ec43541_9919_1_208) ec43541_9919_1_278 ec43541_9919_1_305 (cse_187 ec43541_9919_1_190 cse_44 cse_179 cse_206) (cse_193 cse_20 ec43541_9919_1_208 ec43541_9919_1_287 ec43541_9919_1_255 (cse_191 ec43541_9919_1_215 cse_20 cse_184 cse_190) (cse_192 ec43541_9919_1_203 ec43541_9919_1_247 (nat_lit 1) cse_216)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) cse_32 cse_11 (ec43541_9919_1_95 cse_86 ec43541_9919_1_294 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_32 (nat_lit 0) ec43541_9919_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_93) (cse_97 (nat_lit 1) cse_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_175) (nat_lit 0) ((by decide +kernel)) (cse_104 ec43541_9919_1_167 ec43541_9919_1_282 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_93 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_11
    (nat_lit 0) ec43541_9919_1_137 cse_102 (cse_96 ec43541_9919_1_15 cse_11 cse_49 cse_158) cse_210) (cse_104 ec43541_9919_1_176 ec43541_9919_1_250 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_93 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_192 (nat_lit 0) ec43541_9919_1_157 cse_102 (cse_96 ec43541_9919_1_26 ec43541_9919_1_192 cse_78 cse_99) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_192 (ec43541_9919_1_74 ec43541_9919_1_253 ec43541_9919_1_243 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_192 (nat_lit 0) ec43541_9919_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec43541_9919_1_269) (ec43541_9919_1_267 ec43541_9919_1_11 ec43541_9919_1_192 ec43541_9919_1_133 ec43541_9919_1_268) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec43541_9919_1_269 ec43541_9919_1_156 ec43541_9919_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec43541_9919_1_269 ec43541_9919_1_93 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec43541_9919_1_269 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_42 (nat_lit 0) ec43541_9919_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec43541_9919_1_269) (ec43541_9919_1_270 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 20)) ec43541_9919_1_311) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec43541_9919_1_269 ec43541_9919_1_79 ec43541_9919_1_192 ec43541_9919_1_118 ec43541_9919_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec43541_9919_1_269 ec43541_9919_1_42 ec43541_9919_1_63 (nat_lit 4) (ec43541_9919_1_267 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec43541_9919_1_311)) (ec43541_9919_1_270 ec43541_9919_1_11 ec43541_9919_1_192 ec43541_9919_1_133 ec43541_9919_1_268) ec43541_9919_1_239))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_93 cse_18 cse_32 ec43541_9919_1_218 ec43541_9919_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_93 cse_11 ec43541_9919_1_192 ec43541_9919_1_143 ec43541_9919_1_164 (cse_97 ec43541_9919_1_15 cse_11 cse_49 cse_158) (cse_97 ec43541_9919_1_26 ec43541_9919_1_192 cse_78 cse_99)) (cse_96 (nat_lit 1) cse_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_175) cse_19)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 16) ec43541_9919_1_67 cse_103 (Nat.add ec43541_9919_1_251 ec43541_9919_1_213) cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_11) (ec43541_9919_1_75 (nat_lit 1)) (Nat.mul (nat_lit 2) ec43541_9919_1_138) (cse_116 (nat_lit 1) cse_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 16)) cse_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_113 cse_11 ec43541_9919_1_138 (nat_lit 2) (cse_115 ec43541_9919_1_16 cse_11 cse_52 cse_162)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_113 ec43541_9919_1_251 ec43541_9919_1_213 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_113 cse_32 cse_18 ec43541_9919_1_104 ec43541_9919_1_216 (cse_115 (nat_lit 1) cse_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_113 cse_11 ec43541_9919_1_192 ec43541_9919_1_140 ec43541_9919_1_158 cse_178 (cse_116 ec43541_9919_1_32 ec43541_9919_1_192 cse_74 cse_112)) cse_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_113 ec43541_9919_1_192 cse_11 ec43541_9919_1_170 ec43541_9919_1_140 (cse_115 ec43541_9919_1_32 ec43541_9919_1_192 cse_74 cse_112) cse_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 40) ec43541_9919_1_54 cse_30 (Nat.add ec43541_9919_1_223 ec43541_9919_1_257) ec43541_9919_1_192 cse_11 (ec43541_9919_1_82 ec43541_9919_1_29) (ec43541_9919_1_83 ec43541_9919_1_13) (cse_48 ec43541_9919_1_29 ec43541_9919_1_192 cse_23 cse_53) (cse_47 ec43541_9919_1_13 cse_11 ec43541_9919_1_148 cse_132) (nat_lit 0) ((by decide +kernel)) Bool.true (cse_55 ec43541_9919_1_223 ec43541_9919_1_257 Bool.false Bool.true (cse_58 ec43541_9919_1_192 ec43541_9919_1_79 ec43541_9919_1_163 ec43541_9919_1_149
    (cse_47 ec43541_9919_1_29 ec43541_9919_1_192 cse_23 cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_51 ec43541_9919_1_42 ec43541_9919_1_113 (nat_lit 4) cse_164) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec43541_9919_1_192 ec43541_9919_1_79 ec43541_9919_1_239)) (cse_55 ec43541_9919_1_207 ec43541_9919_1_175 Bool.false Bool.true (cse_58 ec43541_9919_1_81 cse_11 ec43541_9919_1_146 ec43541_9919_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_51 ec43541_9919_1_42 ec43541_9919_1_109 (nat_lit 8) (cse_47 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) cse_155)) (cse_48 ec43541_9919_1_13 cse_11 ec43541_9919_1_148 cse_132) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_s845 cse_11 ec43541_9919_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt cse_11 ec43541_9919_1_81) cse_20 ec43541_9919_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 3) cse_11 ec43541_9919_1_42 cse_210) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 32) ec43541_9919_1_111 cse_28 (Nat.add ec43541_9919_1_178 ec43541_9919_1_292) ec43541_9919_1_241 cse_20 (Nat.add ec43541_9919_1_159 ec43541_9919_1_187) (ec43541_9919_1_121 ec43541_9919_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_39 ec43541_9919_1_89 ec43541_9919_1_209 ec43541_9919_1_159 ec43541_9919_1_187
    (cse_40 ec43541_9919_1_2 ec43541_9919_1_89 ec43541_9919_1_130 cse_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_39 ec43541_9919_1_203 ec43541_9919_1_182 (nat_lit 3) (cse_40 ec43541_9919_1_31 ec43541_9919_1_203 ec43541_9919_1_211 cse_128))) (cse_34 ec43541_9919_1_55 cse_20 ec43541_9919_1_285 cse_33) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_43 ec43541_9919_1_178 ec43541_9919_1_292 Bool.false Bool.false (cse_42 ec43541_9919_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_166 (nat_lit 0) (cse_34 ec43541_9919_1_2 ec43541_9919_1_89 ec43541_9919_1_130 cse_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_39) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec43541_9919_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true))) (cse_43 ec43541_9919_1_233 ec43541_9919_1_240 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_39 ec43541_9919_1_225 Bool.false (nat_lit 2) (cse_42 ec43541_9919_1_203 ec43541_9919_1_42 ec43541_9919_1_179 ec43541_9919_1_128 (cse_34 ec43541_9919_1_31 ec43541_9919_1_203 ec43541_9919_1_211 cse_128) (cse_40 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) cse_156) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec43541_9919_1_203 ec43541_9919_1_42 ec43541_9919_1_242))) (cse_42 ec43541_9919_1_87 cse_20 ec43541_9919_1_165 ec43541_9919_1_186
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_39 ec43541_9919_1_42 ec43541_9919_1_141 (nat_lit 3) (cse_34 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) cse_156)) (cse_40 ec43541_9919_1_55 cse_20 ec43541_9919_1_285 cse_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 24) ec43541_9919_1_114 cse_72 (Nat.add ec43541_9919_1_197 ec43541_9919_1_299) ec43541_9919_1_87 cse_20 (Nat.mul (nat_lit 3) ec43541_9919_1_131) (ec43541_9919_1_124 ec43541_9919_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_80 ec43541_9919_1_42 ec43541_9919_1_131 (nat_lit 3) (cse_81 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) cse_174)) (cse_77 ec43541_9919_1_25 cse_20 ec43541_9919_1_201 cse_150) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_84 ec43541_9919_1_197 ec43541_9919_1_299 Bool.false Bool.false (cse_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_9 (nat_lit 0) ec43541_9919_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_80) (cse_81 ec43541_9919_1_58 cse_9 cse_29 cse_79) cse_203) (cse_84 ec43541_9919_1_224 ec43541_9919_1_275 Bool.false Bool.false (cse_82 ec43541_9919_1_87 ec43541_9919_1_21 ec43541_9919_1_169 ec43541_9919_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_80 ec43541_9919_1_42 ec43541_9919_1_135 (nat_lit 3) (cse_77 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 24)) cse_174)) (cse_81 ec43541_9919_1_3 ec43541_9919_1_21 ec43541_9919_1_150 cse_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234 (Nat.add ec43541_9919_1_227 ec43541_9919_1_222) ec43541_9919_1_87 ec43541_9919_1_21 (Nat.mul (nat_lit 3) ec43541_9919_1_139) (ec43541_9919_1_88 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec43541_9919_1_262 ec43541_9919_1_42 ec43541_9919_1_139 (nat_lit 3) (ec43541_9919_1_260 ec43541_9919_1_18 ec43541_9919_1_42 ec43541_9919_1_119 ec43541_9919_1_310)) (ec43541_9919_1_264 (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec43541_9919_1_317) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec43541_9919_1_262 ec43541_9919_1_227 ec43541_9919_1_222 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec43541_9919_1_262 ec43541_9919_1_214 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec43541_9919_1_262 ec43541_9919_1_42 ec43541_9919_1_19 ec43541_9919_1_151 ec43541_9919_1_171 (ec43541_9919_1_264 ec43541_9919_1_18 ec43541_9919_1_42 ec43541_9919_1_119 ec43541_9919_1_310) (ec43541_9919_1_260 ec43541_9919_1_30 ec43541_9919_1_19 ec43541_9919_1_200 ec43541_9919_1_261) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec43541_9919_1_42 ec43541_9919_1_203 ec43541_9919_1_19 ec43541_9919_1_291 ec43541_9919_1_229)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec43541_9919_1_262 ec43541_9919_1_44 ec43541_9919_1_21 ec43541_9919_1_180 ec43541_9919_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec43541_9919_1_262 ec43541_9919_1_19 ec43541_9919_1_162 (nat_lit 3) (ec43541_9919_1_264 ec43541_9919_1_30 ec43541_9919_1_19 ec43541_9919_1_200 ec43541_9919_1_261)) (ec43541_9919_1_260 (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec43541_9919_1_317) ec43541_9919_1_85)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_80 cse_17 cse_20 ec43541_9919_1_236 ec43541_9919_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_80 cse_9 ec43541_9919_1_21 ec43541_9919_1_185 ec43541_9919_1_161 (cse_77 ec43541_9919_1_58 cse_9 cse_29 cse_79) (cse_77 ec43541_9919_1_3 ec43541_9919_1_21 ec43541_9919_1_150 cse_165)) (cse_81 ec43541_9919_1_25 cse_20 ec43541_9919_1_201 cse_150) cse_134))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_51 ec43541_9919_1_145 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_51 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_42 (nat_lit 0) ec43541_9919_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_51) cse_164 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))))) (cse_194 ec43541_9919_1_246 ec43541_9919_1_296 Bool.true Bool.false (cse_198 ec43541_9919_1_238 Bool.true
    (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_189 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_9919_1_42 (nat_lit 0) ec43541_9919_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_189) (cse_191 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) cse_218) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_198 ec43541_9919_1_293 Bool.false (nat_lit 1) (cse_197 ec43541_9919_1_42 ec43541_9919_1_203 ec43541_9919_1_232 ec43541_9919_1_247 (cse_187 (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) cse_218) cse_216 ec43541_9919_1_242)))) (cse_194 ec43541_9919_1_308 ec43541_9919_1_318 Bool.false Bool.false (cse_197 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec43541_9919_1_19) ec43541_9919_1_20 ec43541_9919_1_288 ec43541_9919_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_189 ec43541_9919_1_19 ec43541_9919_1_283 (nat_lit 6) (cse_187 ec43541_9919_1_210 ec43541_9919_1_19 cse_183 cse_202)) (cse_191 ec43541_9919_1_205 ec43541_9919_1_20 cse_181 cse_204) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel)))) (cse_194 ec43541_9919_1_304 ec43541_9919_1_302 Bool.false Bool.false (cse_198 ec43541_9919_1_303 Bool.false (nat_lit 2) (cse_197 ec43541_9919_1_203 ec43541_9919_1_19 ec43541_9919_1_248 ec43541_9919_1_284
    (cse_187 ec43541_9919_1_50 ec43541_9919_1_203 cse_14 cse_214) cse_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true))) (cse_199 ec43541_9919_1_21 ec43541_9919_1_44 ec43541_9919_1_237 ec43541_9919_1_286 (cse_187 ec43541_9919_1_14 ec43541_9919_1_21 ec43541_9919_1_144 cse_217) (cse_192 ec43541_9919_1_19 ec43541_9919_1_284 (nat_lit 3) cse_205) ec43541_9919_1_85)))) (cse_194 ec43541_9919_1_324 ec43541_9919_1_323 Bool.false Bool.false (cse_194 ec43541_9919_1_314 ec43541_9919_1_321 Bool.false Bool.false (cse_197 (cse_106 ec43541_9919_1_20) cse_109 ec43541_9919_1_307 ec43541_9919_1_259 (cse_196 cse_92 ec43541_9919_1_20 ec43541_9919_1_273 ec43541_9919_1_280 (cse_187 ec43541_9919_1_188 cse_92 cse_176 cse_208) (cse_187 ec43541_9919_1_205 ec43541_9919_1_20 cse_181 cse_204)) (cse_191 ec43541_9919_1_147 cse_109 cse_133 cse_212) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true cse_95 cse_83 Bool.false (nat_lit 64) (nat_lit 1) cse_119 ((by decide +kernel))).1 cse_107)) (cse_194 ec43541_9919_1_313 ec43541_9919_1_312 Bool.false Bool.false (cse_199 cse_20 cse_17 ec43541_9919_1_289 ec43541_9919_1_298 (cse_187 ec43541_9919_1_215 cse_20 cse_184 cse_190) (cse_193 cse_9 ec43541_9919_1_21 ec43541_9919_1_266 ec43541_9919_1_235 (cse_191 ec43541_9919_1_168 cse_9 cse_159 cse_211) (cse_191 ec43541_9919_1_14 ec43541_9919_1_21 ec43541_9919_1_144 cse_217)) cse_134) (cse_197 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_109 cse_9) cse_125 ec43541_9919_1_301 ec43541_9919_1_256
    (cse_196 cse_109 cse_9 ec43541_9919_1_258 ec43541_9919_1_265 (cse_187 ec43541_9919_1_147 cse_109 cse_133 cse_212) (cse_187 ec43541_9919_1_168 cse_9 cse_159 cse_211)) (cse_191 ec43541_9919_1_97 cse_125 cse_25 cse_213) (cse_122.2.2.2.2.2.2.2.2.2.2.1 cse_207)))) (cse_194 ec43541_9919_1_297 ec43541_9919_1_319 Bool.false Bool.false (cse_195 cse_125 cse_0 ec43541_9919_1_254 ec43541_9919_1_244 (cse_187 ec43541_9919_1_97 cse_125 cse_25 cse_213) (cse_191 ec43541_9919_1_27 cse_0 ec43541_9919_1_202 cse_215) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true cse_121 R hR cse_207)) (cse_194 ec43541_9919_1_315 ec43541_9919_1_300 Bool.false Bool.false (cse_199 cse_129 (cse_106 cse_44) ec43541_9919_1_271 ec43541_9919_1_306 (cse_187 ec43541_9919_1_177 cse_129 cse_163 cse_209) (cse_193 cse_92 cse_44 ec43541_9919_1_274 ec43541_9919_1_276 (cse_191 ec43541_9919_1_188 cse_92 cse_176 cse_208) (cse_191 ec43541_9919_1_190 cse_44 cse_179 cse_206)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_83 cse_32).2.2.2.2.2.2.2.2.2.2.1 (ec43541_9919_1_95 cse_166 ec43541_9919_1_294 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_127 (nat_lit 0) ec43541_9919_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_168) (cse_169 (nat_lit 1) cse_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_201) (nat_lit 0) ((by decide +kernel)) (cse_173 ec43541_9919_1_167 ec43541_9919_1_282 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_168 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_120
    (nat_lit 0) ec43541_9919_1_137 cse_172 (cse_171 ec43541_9919_1_15 cse_120 cse_130 cse_200) (ec43541_9919_1_61 cse_149 (Nat.add ec43541_9919_1_154 ec43541_9919_1_196) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_120 (nat_lit 0) ec43541_9919_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_153) (cse_152 ec43541_9919_1_17 cse_120 cse_124 cse_154) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_153 ec43541_9919_1_154 ec43541_9919_1_196 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_153 ec43541_9919_1_92 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_153 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_110 (nat_lit 0) ec43541_9919_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_153) (cse_151 (nat_lit 1) cse_110 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) cse_185) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_3 cse_83).2.2.2.2.1 cse_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_76).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_153 cse_117 cse_120 ec43541_9919_1_112 ec43541_9919_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_153 cse_110 ec43541_9919_1_69 (nat_lit 8) (cse_152 (nat_lit 1) cse_110 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) cse_185))
    (cse_151 ec43541_9919_1_17 cse_120 cse_124 cse_154) (cse_88 cse_11 cse_12 cse_120 cse_117 cse_123 (cse_89 (nat_lit 8) cse_3 cse_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (cse_87 cse_3) cse_110 cse_118 (cse_91 cse_3 cse_100 cse_10 cse_118 cse_90 cse_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 cse_83 ec43541_9919_1_42 cse_10 cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 cse_10))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 cse_3 cse_83 cse_10 cse_100 cse_118 cse_126 cse_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 cse_83 cse_10 ec43541_9919_1_42 cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_10))))) cse_85))))) (cse_173 ec43541_9919_1_176 ec43541_9919_1_250 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_168 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_101 (nat_lit 0) ec43541_9919_1_157 cse_172 (cse_171 ec43541_9919_1_26 cse_101 cse_157 cse_170) (ec43541_9919_1_74 cse_136 ec43541_9919_1_243 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_101 (nat_lit 0) ec43541_9919_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_138) (cse_139 ec43541_9919_1_11 cse_101 cse_105 cse_140) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_138 ec43541_9919_1_156 ec43541_9919_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_138 ec43541_9919_1_93 Bool.true
    (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_83 (nat_lit 0) ec43541_9919_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_138) (cse_141 (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_180) cse_107)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_138 cse_94 cse_101 ec43541_9919_1_118 ec43541_9919_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_138 cse_83 ec43541_9919_1_63 (nat_lit 4) (cse_139 (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_180)) (cse_141 ec43541_9919_1_11 cse_101 cse_105 cse_140) (cse_88 ec43541_9919_1_192 ec43541_9919_1_79 cse_101 cse_94 cse_108 (cse_89 (nat_lit 4) ec43541_9919_1_42 cse_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 cse_100 cse_83 cse_100 (cse_91 ec43541_9919_1_42 cse_100 ec43541_9919_1_42 cse_100 cse_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec43541_9919_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_100)) cse_90)) ec43541_9919_1_239))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_168 cse_143 cse_127 ec43541_9919_1_218 ec43541_9919_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_168 cse_120 cse_101 ec43541_9919_1_143 ec43541_9919_1_164 (cse_169 ec43541_9919_1_15 cse_120 cse_130 cse_200) (cse_169 ec43541_9919_1_26 cse_101 cse_157 cse_170))
    (cse_171 (nat_lit 1) cse_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_201) (cse_88 cse_32 cse_18 cse_127 cse_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_s845 cse_83 cse_11 ec43541_9919_1_192 cse_120 cse_101 cse_123 cse_108) cse_19))))))) (cse_195 cse_0 cse_129 ec43541_9919_1_245 ec43541_9919_1_272 (cse_187 ec43541_9919_1_27 cse_0 ec43541_9919_1_202 cse_215) (cse_191 ec43541_9919_1_177 cse_129 cse_163 cse_209) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true R cse_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt cse_127 R h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_121 R cse_207 hR))))))) ((by decide +kernel))))
  have hE0 : 0 ≤ E := by unfold E; positivity
  have hR' : E + 1 ≤ R := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 E ec43541_10035_1_12;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add E ec43541_10035_1_12;
let cse_2 := ec43541_10035_1_18 E ec43541_10035_1_12;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_2;
let cse_4 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_10035_1_2 E ec43541_10035_1_43;
let cse_5 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec43541_10035_1_3 E ec43541_10035_1_47;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec43541_10035_1_11 cse_4;
let cse_7 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) E;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec43541_10035_1_11 cse_4;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_10035_1_11 cse_4;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec43541_10035_1_11 cse_4;
let cse_11 := cse_7 ec43541_10035_1_12;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_9;
let cse_13 := cse_7 ec43541_10035_1_71;
let cse_14 := @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)));
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec43541_10035_1_10 cse_11 cse_5;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec43541_10035_1_11 cse_4 ec43541_10035_1_2 E ec43541_10035_1_43 cse_10;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 24) ec43541_10035_1_19 cse_15;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec43541_10035_1_19 cse_15;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 24) ec43541_10035_1_19 cse_15;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 24) ec43541_10035_1_19 cse_15;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 24) ec43541_10035_1_19 cse_15;
let cse_22 := @Fintype.card (OAI.NumberTheory.Transcendence.PolyAction.Mon ι cse_14) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite ι cse_14 ec_h2);
let cse_23 := @Nat.cast Real Real.instNatCast cse_22;
let cse_24 := ec43541_10035_1_18 cse_23;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 cse_23;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 cse_23;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 cse_23;
let cse_28 := cse_24 ec43541_10035_1_12;
let cse_29 := cse_24 E;
let cse_30 := cse_24 ec43541_10035_1_71;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_23;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_30;
let cse_33 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec43541_10035_1_4 cse_23 ec43541_10035_1_41;
let cse_34 := cse_24 cse_2;
let cse_35 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_0 cse_23 ec43541_10035_1_42;
let cse_36 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_7 E cse_35;
let cse_37 := cse_24 cse_13;
let cse_38 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_10035_1_6 cse_37 ec43541_10035_1_51;
let cse_39 := cse_17 ec43541_10035_1_10 cse_11 cse_5 cse_21;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_29 cse_30;
let cse_41 := cse_17 ec43541_10035_1_3 E ec43541_10035_1_47 cse_39;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec43541_10035_1_9 cse_30 cse_33;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 36) ec43541_10035_1_22 cse_42;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_10035_1_22 cse_42;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 36) ec43541_10035_1_22 cse_42;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 36) ec43541_10035_1_22 cse_42;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 36) ec43541_10035_1_22 cse_42;
let cse_48 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_10035_1_8 cse_29 cse_38;
let cse_49 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_16 cse_37 cse_36;
let cse_50 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_29 R cse_49;
let cse_51 := cse_20 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) cse_41;
let cse_52 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_44 cse_11 cse_50;
let cse_53 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_10035_1_20 cse_30 cse_48;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 28) ec43541_10035_1_33 cse_53;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 28) ec43541_10035_1_33 cse_53;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 28) ec43541_10035_1_33 cse_53;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec43541_10035_1_33 cse_53;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 28) ec43541_10035_1_33 cse_53;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_57;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_57;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_54 cse_29 cse_52;
let cse_62 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec43541_10035_1_62 cse_30 cse_61;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 56) ec43541_10035_1_65 cse_62;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 56) ec43541_10035_1_65 cse_62;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 56) ec43541_10035_1_65 cse_62;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec43541_10035_1_65 cse_62;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 56) ec43541_10035_1_65 cse_62;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_66;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_66;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_66;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_66;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_66;
let cse_73 := cse_45 ec43541_10035_1_9 cse_30 cse_33 cse_46;
let cse_74 := cse_45 ec43541_10035_1_4 cse_23 ec43541_10035_1_41 cse_73;
let cse_75 := cse_55 ec43541_10035_1_20 cse_30 cse_48 cse_58;
let cse_76 := cse_26 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add E ec43541_10035_1_71) cse_37 cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_s845 cse_23 E ec43541_10035_1_71 cse_29 cse_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_29) cse_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 E ec43541_10035_1_71);
let cse_77 := cse_26 ec43541_10035_1_71 ec43541_10035_1_24 cse_30 cse_31 cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 cse_23 (nat_lit 4) ec43541_10035_1_12 cse_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 cse_28 cse_23 cse_28 (cse_27 ec43541_10035_1_12 cse_28 ec43541_10035_1_12 cse_28 cse_25 ec43541_10035_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_28)) cse_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec43541_10035_1_71 ec43541_10035_1_12 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 4)));
let cse_78 := cse_67 ec43541_10035_1_62 cse_30 cse_61 cse_65;
let cse_79 := cse_55 ec43541_10035_1_8 cse_29 cse_38 cse_75;
let cse_80 := cse_55 ec43541_10035_1_6 cse_37 ec43541_10035_1_51 cse_79;
let cse_81 := cse_67 ec43541_10035_1_54 cse_29 cse_52 cse_78;
let cse_82 := cse_67 ec43541_10035_1_44 cse_11 cse_50 cse_81;
let cse_83 := cse_67 ec43541_10035_1_29 R cse_49 cse_82;
let cse_84 := cse_67 ec43541_10035_1_16 cse_37 cse_36 cse_83;
let cse_85 := cse_67 ec43541_10035_1_7 E cse_35 cse_84;
let cse_86 := cse_67 ec43541_10035_1_0 cse_23 ec43541_10035_1_42 cse_85;
let cse_87 := cse_63 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) cse_86;
@Classical.byContradiction (@LE.le Real Real.instLE cse_11 R) fun (h : Not (@LE.le Real Real.instLE cse_11 R)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_11 R h;
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 56) ec43541_10035_1_65 cse_62 (Nat.add ec43541_10035_1_114 ec43541_10035_1_115) (cse_69 ec43541_10035_1_114 ec43541_10035_1_115 Bool.true Bool.false (cse_69 ec43541_10035_1_107 ec43541_10035_1_111 Bool.true Bool.true (cse_69 ec43541_10035_1_100 ec43541_10035_1_82 Bool.false Bool.true (cse_70 ec43541_10035_1_98 Bool.false (nat_lit 3) (cse_71 ec43541_10035_1_12 cse_23 ec43541_10035_1_70 ec43541_10035_1_75 (cse_64 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) cse_86) (cse_63 ec43541_10035_1_0 cse_23 ec43541_10035_1_42 cse_85) hj)) (cse_70 ec43541_10035_1_73 Bool.true (nat_lit 2) (cse_72 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_10035_1_12 (nat_lit 0) ec43541_10035_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_66) cse_87 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_69 ec43541_10035_1_102 ec43541_10035_1_105 Bool.true Bool.true (cse_72 cse_37 R ec43541_10035_1_83 ec43541_10035_1_87 (cse_64 ec43541_10035_1_16 cse_37 cse_36 cse_83) (cse_63 ec43541_10035_1_29 R cse_49 cse_82) hE) (cse_72 R cse_11 ec43541_10035_1_86 ec43541_10035_1_89 (cse_64 ec43541_10035_1_29 R cse_49 cse_82) (cse_63 ec43541_10035_1_44 cse_11 cse_50 cse_81) cse_0_1))) (cse_69 ec43541_10035_1_113 ec43541_10035_1_112 Bool.false Bool.false (cse_69 ec43541_10035_1_108 ec43541_10035_1_110 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_66 cse_11 cse_1 ec43541_10035_1_90 ec43541_10035_1_99 (cse_64 ec43541_10035_1_44 cse_11 cse_50 cse_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_66 E ec43541_10035_1_12 ec43541_10035_1_78 ec43541_10035_1_72 (cse_63 ec43541_10035_1_7 E cse_35 cse_84) cse_87) cse_0) (cse_68 cse_40 cse_37 ec43541_10035_1_106 ec43541_10035_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_66 cse_29 cse_30 ec43541_10035_1_93 ec43541_10035_1_95 (cse_64 ec43541_10035_1_54 cse_29 cse_52 cse_78) (cse_64 ec43541_10035_1_62 cse_30 cse_61 cse_65)) (cse_63 ec43541_10035_1_16 cse_37 cse_36 cse_83) cse_76)) (cse_69 ec43541_10035_1_104 ec43541_10035_1_103 Bool.false Bool.false (cse_68 cse_31 cse_30 ec43541_10035_1_80 ec43541_10035_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_66 cse_23 ec43541_10035_1_77 (nat_lit 4) (cse_64 ec43541_10035_1_0 cse_23 ec43541_10035_1_42 cse_85)) (cse_63 ec43541_10035_1_62 cse_30 cse_61 cse_65) cse_77) (cse_71 E cse_29 ec43541_10035_1_79 ec43541_10035_1_92 (cse_64 ec43541_10035_1_7 E cse_35 cse_84) (cse_63 ec43541_10035_1_54 cse_29 cse_52 cse_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_s845 E ec43541_10035_1_12 cse_23 E cse_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 cse_2 E cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 E ec43541_10035_1_12 cse_2 ec43541_10035_1_12 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 E) ec43541_10035_1_21 cse_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 E)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec43541_10035_1_18 E cse_23) cse_29 cse_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 E cse_23 cse_2 cse_28 cse_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 E) cse_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 cse_23 cse_2 ec43541_10035_1_12 cse_2 cse_3)) (cse_27 E cse_28 cse_2 cse_34 cse_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 E) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 cse_23 ec43541_10035_1_12 cse_2 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 cse_2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 16) ec43541_10035_1_11 cse_4 (Nat.add ec43541_10035_1_69 ec43541_10035_1_52) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero E (nat_lit 0) (ec43541_10035_1_13 ec43541_10035_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_9) (cse_8 ec43541_10035_1_2 E ec43541_10035_1_43 cse_10) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_9 ec43541_10035_1_69 ec43541_10035_1_52 Bool.true Bool.true (cse_12 ec43541_10035_1_26 E ec43541_10035_1_34 ec43541_10035_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_9 ec43541_10035_1_12 ec43541_10035_1_15 (nat_lit 3) (cse_8 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_16)) (cse_6 ec43541_10035_1_2 E ec43541_10035_1_43 cse_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 24) ec43541_10035_1_19 cse_15 (Nat.add ec43541_10035_1_85 ec43541_10035_1_97) ec43541_10035_1_26 E (Nat.mul (nat_lit 3) ec43541_10035_1_35) (ec43541_10035_1_27 ec43541_10035_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_18 ec43541_10035_1_12 ec43541_10035_1_35 (nat_lit 3) cse_51) (cse_19 ec43541_10035_1_3 E ec43541_10035_1_47 cse_39) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_18 ec43541_10035_1_85 ec43541_10035_1_97 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_18 ec43541_10035_1_24 cse_11 ec43541_10035_1_40 ec43541_10035_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_18 ec43541_10035_1_12 ec43541_10035_1_31 (nat_lit 4) (cse_19 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) cse_41)) (cse_20 ec43541_10035_1_10 cse_11 cse_5 cse_21) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 ec43541_10035_1_24 R cse_11 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 ec43541_10035_1_24 cse_37 R (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 28) ec43541_10035_1_33 cse_53 (Nat.add ec43541_10035_1_64 ec43541_10035_1_109) ec43541_10035_1_24 cse_37 (Nat.mul (nat_lit 4) ec43541_10035_1_46) (ec43541_10035_1_39 ec43541_10035_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_57 ec43541_10035_1_12 ec43541_10035_1_46 (nat_lit 4) (cse_54 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) cse_80)) (cse_56 ec43541_10035_1_6 cse_37 ec43541_10035_1_51 cse_79) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_59 ec43541_10035_1_64 ec43541_10035_1_109 Bool.false Bool.false (cse_60 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_29 (nat_lit 0) ec43541_10035_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_57) (cse_54 ec43541_10035_1_8 cse_29 cse_38 cse_75) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_23 E).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_22).1 hE0)) (cse_59 ec43541_10035_1_91 ec43541_10035_1_101 Bool.false Bool.false (cse_60 ec43541_10035_1_24 cse_30 ec43541_10035_1_57 ec43541_10035_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_57 ec43541_10035_1_12 ec43541_10035_1_49 (nat_lit 4) (cse_56 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) cse_80)) (cse_54 ec43541_10035_1_20 cse_30 cse_48 cse_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 36) ec43541_10035_1_22 cse_42 (Nat.add ec43541_10035_1_81 ec43541_10035_1_88) ec43541_10035_1_24 cse_30 (Nat.mul (nat_lit 4) ec43541_10035_1_37) (ec43541_10035_1_28 ec43541_10035_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_44 ec43541_10035_1_12 ec43541_10035_1_37 (nat_lit 4) (cse_43 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) cse_74)) (cse_47 ec43541_10035_1_9 cse_30 cse_33 cse_46) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_44 ec43541_10035_1_81 ec43541_10035_1_88 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_44 ec43541_10035_1_74 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_44 ec43541_10035_1_12 cse_23 ec43541_10035_1_32 ec43541_10035_1_45 (cse_47 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) cse_74) (cse_43 ec43541_10035_1_4 cse_23 ec43541_10035_1_41 cse_73) hj)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_44 cse_31 cse_30 ec43541_10035_1_55 ec43541_10035_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_44 cse_23 ec43541_10035_1_50 (nat_lit 4) (cse_47 ec43541_10035_1_4 cse_23 ec43541_10035_1_41 cse_73)) (cse_43 ec43541_10035_1_9 cse_30 cse_33 cse_46) cse_77)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_57 cse_40 cse_37 ec43541_10035_1_94 ec43541_10035_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_57 cse_29 cse_30 ec43541_10035_1_61 ec43541_10035_1_63 (cse_56 ec43541_10035_1_8 cse_29 cse_38 cse_75) (cse_56 ec43541_10035_1_20 cse_30 cse_48 cse_58)) (cse_54 ec43541_10035_1_6 cse_37 ec43541_10035_1_51 cse_79) cse_76)))) hE) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken R cse_11 cse_0_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_18 cse_11 cse_1 ec43541_10035_1_53 ec43541_10035_1_76 (cse_19 ec43541_10035_1_10 cse_11 cse_5 cse_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_18 E ec43541_10035_1_12 ec43541_10035_1_48 ec43541_10035_1_35 (cse_20 ec43541_10035_1_3 E ec43541_10035_1_47 cse_39) cse_51) cse_0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_9 ec43541_10035_1_36 Bool.true (nat_lit 2) (cse_12 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec43541_10035_1_12 (nat_lit 0) ec43541_10035_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_9) (cse_6 (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_16) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))) hj))))) ((by decide +kernel))))
  have hR0 : 0 ≤ R := by linarith only [hE0, hR']
  obtain ⟨a, a', c, c', hne, he⟩ :=
    collision (fun a => y • jetAt s b (p a)) (fun c => jetAt s b (q c))
      (by simpa only [Fintype.card_fin] using box_card (Fin d) R)
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using box_card (Fin d × I) (J + R))
      hpb (fun c α v => (hq c).coeff_le α.val v) (hi.comp boxVal_inj) (by positivity) hE

  refine ⟨p a - p a', q c - q c', (hp a).sub_s845 (hp a') (by linarith only [hR']),
    (hq c).sub_s845 (hq c') (by linarith only [hR']), ?_, ?_⟩
  · rw [map_sub, map_sub]
    exact sub_ne_zero.mpr ((injective_value_sparse hz).ne (boxVal_inj.ne hne))
  · rw [map_sub, map_sub, smul_sub]
    exact he

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution.{u_1, u_2} : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.quotient_s845_oai.{u_1, u_2} := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.quotient_s845_oai.{u_1, u_2}
