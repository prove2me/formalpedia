-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:54.131198+00:00
-- url     : https://prove2.me/submissions/c19a3f55-7d75-42ba-9029-614570bc17a5

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_04.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLt
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_1f.hex_e4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_42.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_4a.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_succ
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_e8.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_sub_rule
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_89.hex_07.Thm_OAI_NumberTheory_Transcendence_Compiler_Samples_covered_of_hyperplanes
import Theorems.hex_d8.hex_d9.Thm_OAI_NumberTheory_Transcendence_Compiler_Strategy_terminal_of_expands
import Theorems.hex_5e.hex_8c.Thm_OAI_NumberTheory_Transcendence_MatrixApprox_Near_mono
import Theorems.hex_aa.hex_61.Thm_OAI_NumberTheory_Transcendence_MatrixApprox_Near_refl
import Theorems.hex_fc.hex_3d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Down_trail_after
import Theorems.hex_ac.hex_de.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Down_unwear
import Theorems.hex_0d.hex_91.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_approx
import Theorems.hex_52.hex_08.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Net_flat_expands
import Theorems.hex_11.hex_5b.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_wear
import Theorems.hex_f0.hex_2a.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_alphabet_cost
import Theorems.hex_21.hex_4f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_arch_step
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_78.hex_49.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bits_le_quota
import Theorems.hex_16.hex_d5.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_cap_pos
import Theorems.hex_4e.hex_ad.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_dye_le
import Theorems.hex_ac.hex_5b.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10578_1_757
import Theorems.hex_bc.hex_12.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_edge_le_deg
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_aa.hex_f3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ell_le_cap
import Theorems.hex_4c.hex_99.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_expands_rectified
import Theorems.hex_3d.hex_6f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_format_Y
import Theorems.hex_fe.hex_60.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_format_sector
import Theorems.hex_b7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_kScale
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large
import Theorems.hex_fd.hex_0a.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_paid
import Theorems.hex_6e.hex_58.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_prec_nonneg
import Theorems.hex_ac.hex_65.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_precision_room
import Theorems.hex_a9.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos
import Theorems.hex_5c.hex_d6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_recipe_length
import Theorems.hex_66.hex_2d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_s_le_ell
import Theorems.hex_63.hex_d5.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_shift_le
import Theorems.hex_27.hex_50.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_toll_to_quota
import Theorems.hex_1a.hex_bd.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_via_local

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


open scoped Often

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩

end Often

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩

end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Control.push_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.twist_id _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.worn_id _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

variable {e}

/-! ### Some basic API -/

lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl

@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]

end

end Machine

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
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

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by evaluations

Qualitative interpolation: monomial evaluation vectors span their ambient coordinate
space when the field has enough points. More generally the inputs to evaluation
can vary over large subsets and a principal open can be imposed, with a direct bound
on field size (useful over finite fields).

Also, for any nonempty set of points, vanishing there in degree `≤ d` can be tested
on `#(Mon σ d)` points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {K : Type*} [Field K]

/-- Vanishing on point set proves coefficient vanishing up to degree `d` if and only if
evaluations there span; here is one implication. -/
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])

variable {σ : Type*} [Finite σ] {d : ℕ}

/-- General version of evaluation spanning for grids with an open condition. -/
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp

/-- Evaluation vectors on the complement of `p = 0` span, provided the field has more
than `p.totalDegree + d` elements. -/
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)

/-- Most common evaluation spanning case. -/
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

section Blocks
variable {I J L S U V W : Type}

section
variable [Semiring R]

lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl

lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]

variable [DecidableEq S]

lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable [Fintype S] [Fintype V]

lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]

end
end Blocks

variable {e : Layout} [CommRing R]

lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x

lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _

lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]

lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]

lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]

lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring

lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]

/-! ## Change of rings -/

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl

lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]

lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg_apply, registerMat]

namespace Gauge

variable (g h : e.Gauge R)

lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl

end Gauge

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]

variable {g h A} {B : e.FullMat R} {t : e.Sector}

lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← _root_.map_mul]
  simp

lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s

lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]

end Twist

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]

lemma moveGauge_mul (D E : GL e.B R) :
    moveGauge (D * E) = moveGauge D * moveGauge E := by
  simp [moveGauge_def, routed_mul_routed]

@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]

omit [CommRing R] in
lemma reindexed_round (p : Bool → Equiv.Perm e.J) (v) (A : e.MoveMat R) :
    reindexed p v (reindexed p⁻¹ v A) = A := by
  ext; simp [reindexed]

lemma pushMove_comm (p D v) (A : e.MoveMat R) :
    moveGauge (D (!v)) * A = reindexed p v (pushMove p D v A) * moveGauge (D v) := by
  rw [pushMove, reindexed_round, mul_assoc, ← moveGauge_mul]
  simp

namespace Alignment

variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)

section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a

lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl

lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']

lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp

end

lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]

end Alignment

/-- Exact gauge change to cross worlds. -/
lemma cross_op [Field K] [Infinite K] {w w' : e.WorldData} {p g}
    (hm : HandleMatch w w' g p) {D : Bool → GL e.B K}
    (ho : ∀ x, ((D true).val *ᵥ x) w'.r = x w.r)
    (z : e.SampleData) (σ u v ctl) :
    let m := load w z σ u v ctl
    ∃ G : e.Dress K, (∀ b s, (G b).aff s = AGL.linear (D b)) ∧
      worn G m.op = (m.cross w' p D g).op := by
  obtain ⟨g', h, hb, hp, hr⟩ := hm
  exact ⟨Alignment.dress p D g h, fun _ _ => rfl,
    Alignment.exact_op (g' := g') ⟨hb, hp, hr, ho, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => pushMove_comm ..⟩⟩

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace VecSmall

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

end VecSmall

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

end

end GLBound

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

variable {w : e.WorldData} {R : ℝ}

namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}

lemma of_linear (D : e.Sector → GL e.B K) (hb : ∀ s, GLBound r (D s))
    (ha : ∀ s, g.aff s = AGL.linear (D s)) : g.Tame r where
  linear s := by rw [ha]; exact hb s
  offset s := by rw [ha]; exact VecSmall.zero
  offsetInv s := by rw [ha, ← _root_.map_inv]; exact VecSmall.zero

end Gauge.Tame

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]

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

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n

lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m

lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

variable [DecidableEq S]

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

end Blocks

/-! ## Size -/

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero

lemma small_moveGauge (ha : 0 ≤ a) {D : GL e.B K} (h : GLBound a D) :
    MatSmall (e.toll a 1) (moveGauge D) := by
  rw [moveGauge, kron_as_routed]
  exact small_routed _ (fun _ => small_register ha h.mat)

/-! ## Perturbations -/

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

/-- Move perturbation for a bridge, after crossing. -/
lemma near_pushMove
    {p : Bool → Equiv.Perm e.J} {D : Bool → GL e.B K} {v : Bool}
    {A B : e.MoveMat K}
    (h : MatSmall (-b) (moveGauge (D (!v)) * A - reindexed p v B * moveGauge (D v)))
    (hD : GLBound a (D v)) (ha : 0 ≤ a)
    (hc : c + e.toll a 1 + log (Fintype.card (e.J × e.MonIdx)) ≤ b) :
    Near (e.moveRank e.B e.J) (-c) (pushMove p D v A) B := by
  have hs : MatSmall (-c) (reindexed p v (pushMove p D v A) - reindexed p v B) := by
    rw [pushMove_comm p D] at h
    have := (h.mul (small_moveGauge ha hD.inv)).mono
      (show _ ≤ -c by linarith)
    rw [← Matrix.sub_mul, Matrix.mul_assoc, ← moveGauge_mul, mul_inv_cancel,
      moveGauge_one, Matrix.mul_one] at this
    exact this
  refine (MatSmall.near ?_).mono (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := (p (!v)).surjective i
  obtain ⟨j,rfl⟩ := (p v).surjective j
  exact hs (i,k) (j,l)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

variable [CharZero K]

namespace Trail

lemma mono (h : Trail G t R r p m) (hr : r ≤ r') (hp : p' ≤ p) :
    Trail G t R r' p' m :=
  let ⟨ops, hn, hd⟩ := h
  ⟨ops, fun i => (hn i).mono hr (neg_le_neg hp), hd⟩

lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp

end Trail

/-! ## Whole gate operations -/

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

namespace Tray

variable (v : e.Tray)

lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2545_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2545_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_8 e ec_h0).2

private theorem ec99905_2545_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_10 e ec_h0).2.2

private theorem ec99905_2545_1_101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2545_1_38 (ec99905_2545_1_46 e)) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2545_1_38 (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_19)

private theorem ec99905_2545_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_46 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_42 (ec99905_2545_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2545_1_42 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2545_1_42 ec99905_2545_1_26 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2545_1_20 (ec99905_2545_1_17 e) (ec99905_2545_1_15 e ec_h0).1).1

private theorem ec99905_2545_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_124 (ec99905_2545_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_118 (ec99905_2545_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e) (ec99905_2545_1_281 e)

private theorem ec99905_2545_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_115 (ec99905_2545_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e) (ec99905_2545_1_298 e)

private theorem ec99905_2545_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_110 (ec99905_2545_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e) (ec99905_2545_1_299 e)

private theorem ec99905_2545_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_106 (ec99905_2545_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e) (ec99905_2545_1_300 e)

private theorem ec99905_2545_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_104 (ec99905_2545_1_266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e) (ec99905_2545_1_302 e)

private theorem ec99905_2545_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_99 (ec99905_2545_1_264 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e) (ec99905_2545_1_303 e)

private theorem ec99905_2545_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_95 (ec99905_2545_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e) (ec99905_2545_1_304 e)

private theorem ec99905_2545_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_89 (ec99905_2545_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e) (ec99905_2545_1_305 e)

private theorem ec99905_2545_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_78 (ec99905_2545_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e) (ec99905_2545_1_310 e)

private theorem ec99905_2545_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_75 (ec99905_2545_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e) (ec99905_2545_1_312 e)

private theorem ec99905_2545_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_72 (ec99905_2545_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) (Nat.mul (nat_lit 2) ec99905_2545_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_13 ec99905_2545_1_163 (nat_lit 2) (ec99905_2545_1_320 e)

private theorem ec99905_2545_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_70 (ec99905_2545_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_168 → @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_160 ec99905_2545_1_168 (ec99905_2545_1_331 e)

private theorem ec99905_2545_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_59 (ec99905_2545_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_2545_1_12) (Nat.mul (nat_lit 3) ec99905_2545_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_12 ec99905_2545_1_159 (nat_lit 3) (ec99905_2545_1_335 e)

private theorem ec99905_2545_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_50 (ec99905_2545_1_191 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_11 ec99905_2545_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e ec99905_2545_1_27 ec99905_2545_1_11 ec99905_2545_1_162 ec99905_2545_1_161 (ec99905_2545_1_339 e)

private theorem ec99905_2545_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_37 (ec99905_2545_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e) (ec99905_2545_1_340 e)

private theorem ec99905_2545_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_200 → @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_149 ec99905_2545_1_200 (ec99905_2545_1_342 e)

private theorem ec99905_2545_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_55 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_18 (ec99905_2545_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_7 (ec99905_2545_1_108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e) (ec99905_2545_1_356 e)

private theorem ec99905_2545_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_14 ec99905_2545_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e (ec99905_2545_1_55 e) ec99905_2545_1_14 ec99905_2545_1_139 ec99905_2545_1_151 (ec99905_2545_1_355 e)

private theorem ec99905_2545_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_100 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800)) (ec99905_2545_1_362 e)

private theorem ec99905_2545_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_193 → @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_130 ec99905_2545_1_193 (ec99905_2545_1_369 e)

private theorem ec99905_2545_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_334 e (ec99905_2545_1_327 e)

private theorem ec99905_2545_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_391 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec99905_2545_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_348 e (ec99905_2545_1_330 e)

private theorem ec99905_2545_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_365 e (ec99905_2545_1_341 e)

private theorem ec99905_2545_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_352 e (ec99905_2545_1_399 e)

private theorem ec99905_2545_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_421 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_2545_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_375 e (ec99905_2545_1_409 e)

private theorem ec99905_2545_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_426 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2545_1_93 e) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_2545_1_101 e) ((by decide +kernel))).1 (ec99905_2545_1_183 e ec_h0))

private theorem ec99905_2639_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_279 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_279 (ec99905_2639_1_565 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) ec99905_2639_1_252 ec99905_2639_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_252) (Nat.mul n ec99905_2639_1_317) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_577 e m ec99905_2639_1_252 ec99905_2639_1_317

private theorem ec99905_2639_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_270 (ec99905_2639_1_564 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m) (ec99905_2639_1_571 e m)

private theorem ec99905_2639_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_248 (ec99905_2639_1_548 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m) (ec99905_2639_1_601 e m)

private theorem ec99905_2639_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_236 (ec99905_2639_1_544 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m) (ec99905_2639_1_604 e m)

private theorem ec99905_2639_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_228 (ec99905_2639_1_539 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m) (ec99905_2639_1_607 e m)

private theorem ec99905_2639_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_217 (ec99905_2639_1_531 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m) (ec99905_2639_1_609 e m)

private theorem ec99905_2639_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_196 (ec99905_2639_1_477 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m) (ec99905_2639_1_610 e m)

private theorem ec99905_2639_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_153 (ec99905_2639_1_449 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m) (ec99905_2639_1_611 e m)

private theorem ec99905_2639_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_131 (ec99905_2639_1_424 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e) (ec99905_2639_1_612 e m)

private theorem ec99905_2639_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_70 ec99905_2639_1_379 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379 (ec99905_2639_1_613 e m)

private theorem ec99905_2639_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) ec99905_2639_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 ec99905_2639_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_572 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_45 ec99905_2639_1_245 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_576 e m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) ec99905_2639_1_315 ec99905_2639_1_325 (ec99905_2639_1_573 e m ec99905_2639_1_25 ec99905_2639_1_301 (nat_lit 256) (ec99905_2639_1_570 e m ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170 (ec99905_2639_1_617 e m))) (ec99905_2639_1_587 e m (nat_lit 406) (ec99905_2639_1_616 e m))

private theorem ec99905_2639_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_634 e m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit [Big e] in
lemma slot_pos : 0 < Fintype.card e.Slot := by
  rw [Fintype.card_congr e.slotEquiv]
  exact Fintype.card_pos

omit [Big e] in
lemma move_bits : log (Fintype.card (e.J × e.MonIdx)) ≤ e.bits := by
  apply Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [volume, Nat.cast_le, Fintype.card_prod e.Sector, Fintype.card_prod e.Slot,
    Fintype.card_prod, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ e.slot_pos

/-! ## Rank losses -/

private theorem ec99905_8209_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_840 (ec99905_8209_1_1557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_819 (ec99905_8209_1_1552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e) (ec99905_8209_1_1565 e)

private theorem ec99905_8209_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_809 (ec99905_8209_1_1551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e) (ec99905_8209_1_1603 e)

private theorem ec99905_8209_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_789 (ec99905_8209_1_1530 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_772 (ec99905_8209_1_1528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_772) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_50) (Nat.mul (nat_lit 1) ec99905_8209_1_1098) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1574 e ec99905_8209_1_50 ec99905_8209_1_1098 (nat_lit 1) (ec99905_8209_1_1674 e)

private theorem ec99905_8209_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_739 (ec99905_8209_1_1525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e) (ec99905_8209_1_1673 e)

private theorem ec99905_8209_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_46 ec99905_8209_1_917 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) (Nat.add ec99905_8209_1_1105 ec99905_8209_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e ec99905_8209_1_88 ec99905_8209_1_46 ec99905_8209_1_1105 ec99905_8209_1_917 (ec99905_8209_1_1682 e)

private theorem ec99905_8209_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_733 (ec99905_8209_1_1524 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e) (ec99905_8209_1_1696 e)

private theorem ec99905_8209_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_713 (ec99905_8209_1_1519 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e) (ec99905_8209_1_1713 e)

private theorem ec99905_8209_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_700 (ec99905_8209_1_1514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e) (ec99905_8209_1_1729 e)

private theorem ec99905_8209_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_680 (ec99905_8209_1_1508 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_667 (ec99905_8209_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e) (ec99905_8209_1_1758 e)

private theorem ec99905_8209_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_652 (ec99905_8209_1_1500 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e) (ec99905_8209_1_1777 e)

private theorem ec99905_8209_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_647 (ec99905_8209_1_1497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e) (ec99905_8209_1_1786 e)

private theorem ec99905_8209_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_631 (ec99905_8209_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e) (ec99905_8209_1_1806 e)

private theorem ec99905_8209_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_602 (ec99905_8209_1_1482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e) (ec99905_8209_1_1819 e)

private theorem ec99905_8209_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_582 (ec99905_8209_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e) (ec99905_8209_1_1829 e)

private theorem ec99905_8209_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_551 (ec99905_8209_1_1477 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e) (ec99905_8209_1_1851 e)

private theorem ec99905_8209_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_499 (ec99905_8209_1_1473 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_499 (ec99905_8209_1_683 e) (ec99905_8209_1_1473 e) (ec99905_8209_1_1865 e)

private theorem ec99905_8209_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_449 (ec99905_8209_1_1467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_449 (ec99905_8209_1_803 e) (ec99905_8209_1_1467 e) (ec99905_8209_1_1878 e)

private theorem ec99905_8209_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_420 (ec99905_8209_1_1443 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_420 (ec99905_8209_1_1229 e) (ec99905_8209_1_1443 e) (ec99905_8209_1_1891 e)

private theorem ec99905_8209_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_384 (ec99905_8209_1_1349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_384 (ec99905_8209_1_1333 e) (ec99905_8209_1_1349 e) (ec99905_8209_1_1898 e)

private theorem ec99905_8209_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_358 (ec99905_8209_1_1250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_358 (ec99905_8209_1_716 e) (ec99905_8209_1_1250 e) (ec99905_8209_1_1903 e)

private theorem ec99905_8209_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_320 (ec99905_8209_1_1133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_320 (ec99905_8209_1_737 e) (ec99905_8209_1_1133 e) (ec99905_8209_1_1910 e)

private theorem ec99905_8209_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_257 (ec99905_8209_1_1081 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_220 ec99905_8209_1_48 (ec99905_8209_1_1005 e) (ec99905_8209_1_1928 e)

private theorem ec99905_8209_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) ec99905_8209_1_1247 → @Eq Real ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) ec99905_8209_1_902 ec99905_8209_1_1247 (ec99905_8209_1_1937 e)

private theorem ec99905_8209_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) (Nat.add ec99905_8209_1_1105 ec99905_8209_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1702 e (ec99905_8209_1_1927 e)

private theorem ec99905_8209_1_2090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1946 e (ec99905_8209_1_2005 e)

private theorem ec99905_8209_1_2091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2090 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10578_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10578_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10578_1_3 e ec_h0).1

private theorem ec99905_10578_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10578_1_3 e ec_h0).2

private theorem ec99905_10578_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10578_1_18 e ec_h0).2.2

private theorem ec99905_10578_1_29 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_10578_1_55 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_45 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10578_1_45 e)

private theorem ec99905_10578_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_59), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 s ec99905_10578_1_59 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_10578_1_59

private theorem ec99905_10578_1_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_10578_1_59

private theorem ec99905_10578_1_99 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_10578_1_93 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_10578_1_93 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_10578_1_93

private theorem ec99905_10578_1_110 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_10578_1_59

private theorem ec99905_10578_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10578_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_10578_1_59

private theorem ec99905_10578_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_10578_1_36 (ec99905_10578_1_31 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_10578_1_36) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_31 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_10578_1_36 (ec99905_10578_1_31 e)

private theorem ec99905_10578_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10578_1_34) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_31 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10578_1_34) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_31 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10578_1_34 (ec99905_10578_1_31 e) (ec99905_10578_1_25 e ec_h0).1

private theorem ec99905_10578_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_51 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_51 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10578_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_51 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_51 e) → @LE.le Real Real.instLE (ec99905_10578_1_51 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_10578_1_51 e) ec99905_10578_1_33 ((by decide +kernel))

private theorem ec99905_10578_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_51 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10578_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_51 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_51 e) → @LE.le Real Real.instLE (ec99905_10578_1_51 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10578_1_183 e).2

private theorem ec99905_10578_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10578_1_51 e) ec99905_10578_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10578_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_51 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10578_1_186 e).2.1

private theorem ec99905_10578_1_204 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10578_1_196)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10578_1_196)) ec99905_10578_1_196) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_10578_1_196

private theorem ec99905_10578_1_205 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10578_1_196) :=
  ec99905_10578_1_204.1

private theorem ec99905_10578_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_201 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_201 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10578_1_201 e)

private theorem ec99905_10578_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_10578_1_187 e) ec99905_10578_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_10578_1_187 e)) (@Nat.cast Real Real.instNatCast ec99905_10578_1_42)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_10578_1_187 e) ec99905_10578_1_42

private theorem ec99905_10578_1_228 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10578_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec99905_10578_1_50)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_10578_1_92 ec99905_10578_1_50 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10578_1_42)

private theorem ec99905_10578_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_10578_1_224 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10578_1_224 e))) (ec99905_10578_1_224 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_10578_1_224 e)

private theorem ec99905_10578_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_10578_1_224 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10578_1_234 e).1

private theorem ec99905_10578_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_10578_1_84 (ec99905_10578_1_70 e)) (ec99905_10578_1_70 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10578_1_84 (ec99905_10578_1_70 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10578_1_41)

private theorem ec99905_10578_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_10578_1_89 (ec99905_10578_1_70 e)) (ec99905_10578_1_70 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10578_1_89 (ec99905_10578_1_70 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10578_1_36)

private theorem ec99905_10578_1_259 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231

private theorem ec99905_10578_1_260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231 ec99905_10578_1_28 ec99905_10578_1_231 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231

private theorem ec99905_10578_1_261 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231

private theorem ec99905_10578_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_217 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LT.lt Real Real.instLT (ec99905_10578_1_217 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_217 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10578_1_217 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_217 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (ec99905_10578_1_217 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_217 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10578_1_217 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_217 e) → @LE.le Real Real.instLE (ec99905_10578_1_217 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_217 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_45 e) (ec99905_10578_1_217 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_217 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10578_1_45 e) (ec99905_10578_1_217 e)

private theorem ec99905_10578_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LT.lt Real Real.instLT (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LE.le Real Real.instLE (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_230 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_230 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)

private theorem ec99905_10578_1_269 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10578_1_71 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10578_1_71 ec99905_10578_1_50 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10578_1_34))

private theorem ec99905_10578_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_230 e) → @LE.le Real Real.instLE (ec99905_10578_1_230 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10578_1_45 e) → @LE.le Real Real.instLE (ec99905_10578_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_230 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_230 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10578_1_45 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10578_1_267 e).2.2.2.2

private theorem ec99905_10578_1_295 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284

private theorem ec99905_10578_1_296 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284 ec99905_10578_1_39 ec99905_10578_1_284 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284

private theorem ec99905_10578_1_297 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284

private theorem ec99905_10578_1_300 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10578_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10578_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_10578_1_299

private theorem ec99905_10578_1_301 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10578_1_299 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10578_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_10578_1_299

private theorem ec99905_10578_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_110 (ec99905_10578_1_289 e)

private theorem ec99905_10578_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e)

private theorem ec99905_10578_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_98 (ec99905_10578_1_289 e)

private theorem ec99905_10578_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e) ec99905_10578_1_35 (ec99905_10578_1_292 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e)

private theorem ec99905_10578_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) ec99905_10578_1_59 (ec99905_10578_1_289 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_96 (ec99905_10578_1_289 e)

private theorem ec99905_10578_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_113 (ec99905_10578_1_289 e)

private theorem ec99905_10578_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e)

private theorem ec99905_10578_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_309 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_309 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_309 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_309 e)

private theorem ec99905_10578_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec99905_10578_1_255 e) (ec99905_10578_1_248 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_255 e)) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_248 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_10578_1_255 e) (ec99905_10578_1_248 e)

private theorem ec99905_10578_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)

private theorem ec99905_10578_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_62 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)

private theorem ec99905_10578_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_62 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)

private theorem ec99905_10578_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) ec99905_10578_1_62 (ec99905_10578_1_322 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)

private theorem ec99905_10578_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_45 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec99905_10578_1_214 e)) (ec99905_10578_1_45 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_10578_1_214 e)).1 (ec99905_10578_1_18 e ec_h0).1

private theorem ec99905_10578_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_351 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_351 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_351 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_351 e)

private theorem ec99905_10578_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_351 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_351 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_351 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_351 e)

private theorem ec99905_10578_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_63 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)

private theorem ec99905_10578_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) ec99905_10578_1_63 (ec99905_10578_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)

private theorem ec99905_10578_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)

private theorem ec99905_10578_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_63 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e)

private theorem ec99905_10578_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)

private theorem ec99905_10578_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_58 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)

private theorem ec99905_10578_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_58 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)

private theorem ec99905_10578_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) ec99905_10578_1_58 (ec99905_10578_1_341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e)

private theorem ec99905_10578_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_370 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_370 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_370 e)

private theorem ec99905_10578_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_70 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_71 (ec99905_10578_1_70 e) ec99905_10578_1_269 (ec99905_10578_1_182 e ec_h0).1

private theorem ec99905_10578_1_405 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231 ec99905_10578_1_6 ec99905_10578_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231 ec99905_10578_1_6 ec99905_10578_1_50 ec99905_10578_1_154 ec99905_10578_1_260

private theorem ec99905_10578_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_110 (ec99905_10578_1_392 e)

private theorem ec99905_10578_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_98 (ec99905_10578_1_392 e)

private theorem ec99905_10578_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) ec99905_10578_1_59 (ec99905_10578_1_392 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_96 (ec99905_10578_1_392 e)

private theorem ec99905_10578_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)

private theorem ec99905_10578_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) ec99905_10578_1_68 (ec99905_10578_1_391 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)

private theorem ec99905_10578_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_113 (ec99905_10578_1_392 e)

private theorem ec99905_10578_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)

private theorem ec99905_10578_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)

private theorem ec99905_10578_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_413 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10578_1_413 e)

private theorem ec99905_10578_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_413 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_413 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_413 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_413 e)

private theorem ec99905_10578_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)

private theorem ec99905_10578_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_112 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)

private theorem ec99905_10578_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) ec99905_10578_1_112 (ec99905_10578_1_416 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)

private theorem ec99905_10578_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_112 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)

private theorem ec99905_10578_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_434 e)

private theorem ec99905_10578_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_434 e)

private theorem ec99905_10578_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10578_1_434 e)

private theorem ec99905_10578_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10578_1_434 e)

private theorem ec99905_10578_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_434 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_434 e)

private theorem ec99905_10578_1_445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_434 e)

private theorem ec99905_10578_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10578_1_230 e) (ec99905_10578_1_45 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10578_1_267 e).1 (ec99905_10578_1_236 e) (ec99905_10578_1_352 e ec_h0)

private theorem ec99905_10578_1_454 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284 ec99905_10578_1_16 ec99905_10578_1_144 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284 ec99905_10578_1_16 ec99905_10578_1_207 ec99905_10578_1_144 ec99905_10578_1_296

private theorem ec99905_10578_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) ec99905_10578_1_40 ec99905_10578_1_235 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_306 e ec99905_10578_1_40 (ec99905_10578_1_70 e) ec99905_10578_1_235 (ec99905_10578_1_311 e)

private theorem ec99905_10578_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e) ec99905_10578_1_2 (ec99905_10578_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e) ec99905_10578_1_2 (ec99905_10578_1_70 e) (ec99905_10578_1_252 e) (ec99905_10578_1_310 e)

private theorem ec99905_10578_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) ec99905_10578_1_26 ec99905_10578_1_233 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_347 e ec99905_10578_1_26 (ec99905_10578_1_202 e) ec99905_10578_1_233 (ec99905_10578_1_350 e)

private theorem ec99905_10578_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) ec99905_10578_1_38 (ec99905_10578_1_288 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_362 e ec99905_10578_1_38 (ec99905_10578_1_70 e) (ec99905_10578_1_288 e) (ec99905_10578_1_360 e)

private theorem ec99905_10578_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) ec99905_10578_1_37 (ec99905_10578_1_229 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_365 e ec99905_10578_1_37 (ec99905_10578_1_237 e) (ec99905_10578_1_229 e) (ec99905_10578_1_368 e)

private theorem ec99905_10578_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) ec99905_10578_1_13 ec99905_10578_1_142 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_306 e ec99905_10578_1_13 ec99905_10578_1_71 ec99905_10578_1_142 (ec99905_10578_1_458 e)

private theorem ec99905_10578_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) ec99905_10578_1_40 (ec99905_10578_1_318 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_409 e ec99905_10578_1_40 (ec99905_10578_1_202 e) (ec99905_10578_1_318 e) (ec99905_10578_1_411 e)

private theorem ec99905_10578_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) ec99905_10578_1_30 (ec99905_10578_1_320 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_417 e ec99905_10578_1_30 (ec99905_10578_1_202 e) (ec99905_10578_1_320 e) (ec99905_10578_1_414 e)

private theorem ec99905_10578_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e)) (ec99905_10578_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_68 ec99905_10578_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_418 e ec99905_10578_1_30 (ec99905_10578_1_202 e) (ec99905_10578_1_320 e) (ec99905_10578_1_414 e)

private theorem ec99905_10578_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) ec99905_10578_1_1 ec99905_10578_1_169 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_347 e ec99905_10578_1_1 ec99905_10578_1_50 ec99905_10578_1_169 (ec99905_10578_1_483 e)

private theorem ec99905_10578_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e)) ec99905_10578_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_62 ec99905_10578_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_349 e ec99905_10578_1_1 ec99905_10578_1_50 ec99905_10578_1_169 (ec99905_10578_1_483 e)

private theorem ec99905_10578_1_519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) ec99905_10578_1_10 ec99905_10578_1_128 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_365 e ec99905_10578_1_10 (ec99905_10578_1_90 e) ec99905_10578_1_128 (ec99905_10578_1_490 e)

private theorem ec99905_10578_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) ec99905_10578_1_14 ec99905_10578_1_137 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_362 e ec99905_10578_1_14 (ec99905_10578_1_212 e) ec99905_10578_1_137 (ec99905_10578_1_487 e)

private theorem ec99905_10578_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) ec99905_10578_1_61 ec99905_10578_1_325 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_432 e ec99905_10578_1_61 (ec99905_10578_1_237 e) ec99905_10578_1_325 (ec99905_10578_1_435 e)

private theorem ec99905_10578_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) ec99905_10578_1_5 ec99905_10578_1_157 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_417 e ec99905_10578_1_5 (ec99905_10578_1_268 e) ec99905_10578_1_157 (ec99905_10578_1_512 e)

private theorem ec99905_10578_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) ec99905_10578_1_13 ec99905_10578_1_166 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_409 e ec99905_10578_1_13 (ec99905_10578_1_268 e) ec99905_10578_1_166 (ec99905_10578_1_511 e)

private theorem ec99905_10578_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) ec99905_10578_1_32 ec99905_10578_1_232 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_432 e ec99905_10578_1_32 ec99905_10578_1_207 ec99905_10578_1_232 (ec99905_10578_1_521 e)

private theorem ec99905_10578_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) ec99905_10578_1_11 ec99905_10578_1_124 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_432 e ec99905_10578_1_11 ec99905_10578_1_82 ec99905_10578_1_124 (ec99905_10578_1_537 e)

private theorem ec99905_10578_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e)) ec99905_10578_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_112 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_436 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_10578_1_545 e)

private theorem ec99905_10578_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_316 (ec99905_10578_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_123 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e (ec99905_10578_1_123 e)

private theorem ec99905_10578_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_50 ec99905_10578_1_323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10578_1_50) (Nat.mul n ec99905_10578_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_573 e ec99905_10578_1_50 ec99905_10578_1_323

private theorem ec99905_10578_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_207 ec99905_10578_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10578_1_207) (Nat.mul n ec99905_10578_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_573 e ec99905_10578_1_207 ec99905_10578_1_327

private theorem ec99905_10578_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_19 ec99905_10578_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10578_1_19) (Nat.mul n ec99905_10578_1_387) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_573 e ec99905_10578_1_19 ec99905_10578_1_387

private theorem ec99905_10578_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_305 (ec99905_10578_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_305 (ec99905_10578_1_239 e) (ec99905_10578_1_559 e) (ec99905_10578_1_564 e)

private theorem ec99905_10578_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_302 (ec99905_10578_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_302 (ec99905_10578_1_237 e) (ec99905_10578_1_557 e) (ec99905_10578_1_582 e)

private theorem ec99905_10578_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_294 (ec99905_10578_1_555 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_294 (ec99905_10578_1_210 e) (ec99905_10578_1_555 e) (ec99905_10578_1_583 e)

private theorem ec99905_10578_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_266 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_293) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_293 (ec99905_10578_1_266 e) (ec99905_10578_1_553 e) (ec99905_10578_1_584 e)

private theorem ec99905_10578_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_293 (ec99905_10578_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_293 (ec99905_10578_1_266 e) (ec99905_10578_1_553 e) (ec99905_10578_1_584 e)

private theorem ec99905_10578_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_266 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_293) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_293 (ec99905_10578_1_266 e) (ec99905_10578_1_553 e) (ec99905_10578_1_584 e)

private theorem ec99905_10578_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_10578_1_268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10578_1_202 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_10578_1_68 (ec99905_10578_1_391 e) (Nat.add ec99905_10578_1_281 ec99905_10578_1_215) (ec99905_10578_1_268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10578_1_202 e)) (ec99905_10578_1_77 ec99905_10578_1_5) (Nat.mul (nat_lit 2) ec99905_10578_1_159) (ec99905_10578_1_418 e ec99905_10578_1_5 (ec99905_10578_1_268 e) ec99905_10578_1_157 (ec99905_10578_1_512 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_408 e) (ec99905_10578_1_202 e) ec99905_10578_1_159 (nat_lit 2) (ec99905_10578_1_412 e ec99905_10578_1_30 (ec99905_10578_1_202 e) (ec99905_10578_1_320 e) (ec99905_10578_1_414 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_408 e) ec99905_10578_1_281 ec99905_10578_1_215 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10578_1_408 e) (ec99905_10578_1_268 e) (ec99905_10578_1_254 e) ec99905_10578_1_138 ec99905_10578_1_225 (ec99905_10578_1_412 e ec99905_10578_1_5 (ec99905_10578_1_268 e) ec99905_10578_1_157 (ec99905_10578_1_512 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10578_1_408 e) (ec99905_10578_1_202 e) ec99905_10578_1_92 ec99905_10578_1_164 ec99905_10578_1_117 (ec99905_10578_1_513 e) (ec99905_10578_1_418 e (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_10578_1_529 e))) (ec99905_10578_1_218 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_408 e) ec99905_10578_1_92 (ec99905_10578_1_202 e) ec99905_10578_1_100 ec99905_10578_1_164 (ec99905_10578_1_412 e (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_10578_1_529 e)) (ec99905_10578_1_513 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec99905_10578_1_62 (ec99905_10578_1_322 e) (Nat.add ec99905_10578_1_220 ec99905_10578_1_298) ec99905_10578_1_92 (ec99905_10578_1_202 e) (ec99905_10578_1_83 (nat_lit 1)) (ec99905_10578_1_87 ec99905_10578_1_26) (ec99905_10578_1_349 e (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10578_1_514 e)) (ec99905_10578_1_348 e ec99905_10578_1_26 (ec99905_10578_1_202 e) ec99905_10578_1_233 (ec99905_10578_1_350 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_10578_1_357 e ec99905_10578_1_220 ec99905_10578_1_298 Bool.false Bool.true (ec99905_10578_1_353 e ec99905_10578_1_92 ec99905_10578_1_79 ec99905_10578_1_118 ec99905_10578_1_158 (ec99905_10578_1_348 e (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10578_1_514 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10578_1_351 e) ec99905_10578_1_50 ec99905_10578_1_141 (nat_lit 4) (ec99905_10578_1_515 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_10578_1_92 ec99905_10578_1_79 ec99905_10578_1_228)) (ec99905_10578_1_357 e ec99905_10578_1_247 ec99905_10578_1_184 Bool.false Bool.true (ec99905_10578_1_353 e ec99905_10578_1_85 (ec99905_10578_1_202 e) ec99905_10578_1_163 ec99905_10578_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_351 e) ec99905_10578_1_50 ec99905_10578_1_126 (nat_lit 6) (ec99905_10578_1_348 e ec99905_10578_1_1 ec99905_10578_1_50 ec99905_10578_1_169 (ec99905_10578_1_483 e))) (ec99905_10578_1_349 e ec99905_10578_1_26 (ec99905_10578_1_202 e) ec99905_10578_1_233 (ec99905_10578_1_350 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_10578_1_85 (ec99905_10578_1_212 e) (ec99905_10578_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 52) ec99905_10578_1_63 (ec99905_10578_1_333 e) (Nat.add ec99905_10578_1_243 ec99905_10578_1_250) ec99905_10578_1_85 (ec99905_10578_1_212 e) (Nat.mul (nat_lit 6) ec99905_10578_1_111) (ec99905_10578_1_78 ec99905_10578_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10578_1_361 e) ec99905_10578_1_50 ec99905_10578_1_111 (nat_lit 6) (ec99905_10578_1_359 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_10578_1_520 e))) (ec99905_10578_1_363 e ec99905_10578_1_14 (ec99905_10578_1_212 e) ec99905_10578_1_137 (ec99905_10578_1_487 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_361 e) ec99905_10578_1_243 ec99905_10578_1_250 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_361 e) ec99905_10578_1_219 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_361 e) ec99905_10578_1_50 (ec99905_10578_1_70 e) ec99905_10578_1_104 ec99905_10578_1_152 (ec99905_10578_1_363 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_10578_1_520 e)) (ec99905_10578_1_359 e ec99905_10578_1_38 (ec99905_10578_1_70 e) (ec99905_10578_1_288 e) (ec99905_10578_1_360 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_289 e) (Nat.add ec99905_10578_1_173 ec99905_10578_1_279) ec99905_10578_1_50 (ec99905_10578_1_70 e) ec99905_10578_1_105 ec99905_10578_1_161 (ec99905_10578_1_308 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10578_1_498 e)) (ec99905_10578_1_312 e ec99905_10578_1_40 (ec99905_10578_1_70 e) ec99905_10578_1_235 (ec99905_10578_1_311 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_309 e) ec99905_10578_1_173 ec99905_10578_1_279 Bool.false Bool.false (ec99905_10578_1_315 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_71 (nat_lit 0) ec99905_10578_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10578_1_309 e)) (ec99905_10578_1_308 e ec99905_10578_1_13 ec99905_10578_1_71 ec99905_10578_1_142 (ec99905_10578_1_458 e)) ec99905_10578_1_269) (ec99905_10578_1_315 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_71 ec99905_10578_1_50) (ec99905_10578_1_70 e) ec99905_10578_1_209 ec99905_10578_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10578_1_309 e) ec99905_10578_1_71 ec99905_10578_1_50 ec99905_10578_1_130 ec99905_10578_1_116 (ec99905_10578_1_312 e ec99905_10578_1_13 ec99905_10578_1_71 ec99905_10578_1_142 (ec99905_10578_1_458 e)) (ec99905_10578_1_312 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10578_1_498 e))) (ec99905_10578_1_308 e ec99905_10578_1_40 (ec99905_10578_1_70 e) ec99905_10578_1_235 (ec99905_10578_1_311 e)) (ec99905_10578_1_182 e ec_h0).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10578_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec99905_10578_1_70 e)) (ec99905_10578_1_212 e) ec99905_10578_1_180 ec99905_10578_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_361 e) (ec99905_10578_1_70 e) ec99905_10578_1_151 (nat_lit 6) (ec99905_10578_1_363 e ec99905_10578_1_38 (ec99905_10578_1_70 e) (ec99905_10578_1_288 e) (ec99905_10578_1_360 e))) (ec99905_10578_1_359 e ec99905_10578_1_14 (ec99905_10578_1_212 e) ec99905_10578_1_137 (ec99905_10578_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_10578_1_212 e) (ec99905_10578_1_70 e) Bool.false (nat_lit 6) (nat_lit 0) (ec99905_10578_1_244 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_10578_1_202 e) (ec99905_10578_1_212 e) (ec99905_10578_1_125 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_351 e) ec99905_10578_1_150 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10578_1_351 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_50 (nat_lit 0) ec99905_10578_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10578_1_351 e)) (ec99905_10578_1_515 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec99905_10578_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_10578_1_265 (ec99905_10578_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14640) ec99905_10578_1_112 (ec99905_10578_1_416 e) (Nat.add ec99905_10578_1_326 ec99905_10578_1_324) ec99905_10578_1_265 (ec99905_10578_1_237 e) (Nat.add ec99905_10578_1_170 ec99905_10578_1_188) (ec99905_10578_1_121 ec99905_10578_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10578_1_434 e) ec99905_10578_1_82 ec99905_10578_1_216 ec99905_10578_1_170 ec99905_10578_1_188 (ec99905_10578_1_436 e ec99905_10578_1_11 ec99905_10578_1_82 ec99905_10578_1_124 (ec99905_10578_1_537 e)) (ec99905_10578_1_442 e ec99905_10578_1_207 ec99905_10578_1_177 (nat_lit 64) (ec99905_10578_1_436 e ec99905_10578_1_32 ec99905_10578_1_207 ec99905_10578_1_232 (ec99905_10578_1_521 e)))) (ec99905_10578_1_433 e ec99905_10578_1_61 (ec99905_10578_1_237 e) ec99905_10578_1_325 (ec99905_10578_1_435 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_10578_1_441 e ec99905_10578_1_326 ec99905_10578_1_324 Bool.true Bool.true (ec99905_10578_1_441 e ec99905_10578_1_195 ec99905_10578_1_275 Bool.false Bool.true (ec99905_10578_1_444 e ec99905_10578_1_181 Bool.false (nat_lit 9) (ec99905_10578_1_440 e ec99905_10578_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_153 (nat_lit 0) (ec99905_10578_1_433 e ec99905_10578_1_11 ec99905_10578_1_82 ec99905_10578_1_124 (ec99905_10578_1_537 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10578_1_434 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_10578_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_10578_1_444 e ec99905_10578_1_257 Bool.true (nat_lit 63) (ec99905_10578_1_443 e ec99905_10578_1_221 ec99905_10578_1_95 ec99905_10578_1_189 ec99905_10578_1_168 (ec99905_10578_1_445 e ec99905_10578_1_207 ec99905_10578_1_178 (nat_lit 10) (ec99905_10578_1_433 e ec99905_10578_1_32 ec99905_10578_1_207 ec99905_10578_1_232 (ec99905_10578_1_521 e))) (ec99905_10578_1_442 e ec99905_10578_1_50 ec99905_10578_1_133 (nat_lit 7) (ec99905_10578_1_549 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_10578_1_39 ec99905_10578_1_284 (Nat.add ec99905_10578_1_145 ec99905_10578_1_114) ec99905_10578_1_221 ec99905_10578_1_95 (Nat.mul (nat_lit 10) ec99905_10578_1_119) (Nat.mul (nat_lit 7) ec99905_10578_1_60) (ec99905_10578_1_301 ec99905_10578_1_207 ec99905_10578_1_119 (nat_lit 10) (ec99905_10578_1_295 ec99905_10578_1_16 ec99905_10578_1_207 ec99905_10578_1_144 ec99905_10578_1_296)) (ec99905_10578_1_300 ec99905_10578_1_50 ec99905_10578_1_60 (nat_lit 7) (ec99905_10578_1_297 (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_10578_1_454)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_10578_1_299 ec99905_10578_1_222 ec99905_10578_1_76 ec99905_10578_1_145 ec99905_10578_1_114 (ec99905_10578_1_300 ec99905_10578_1_207 ec99905_10578_1_109 (nat_lit 100) (ec99905_10578_1_297 ec99905_10578_1_16 ec99905_10578_1_207 ec99905_10578_1_144 ec99905_10578_1_296)) (ec99905_10578_1_301 ec99905_10578_1_50 ec99905_10578_1_64 (nat_lit 70) (ec99905_10578_1_295 (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_10578_1_454)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_10578_1_441 e ec99905_10578_1_273 ec99905_10578_1_185 Bool.false Bool.true (ec99905_10578_1_444 e ec99905_10578_1_258 Bool.false (nat_lit 9) (ec99905_10578_1_440 e ec99905_10578_1_86 (ec99905_10578_1_237 e) ec99905_10578_1_155 ec99905_10578_1_191 (ec99905_10578_1_445 e ec99905_10578_1_50 ec99905_10578_1_146 (nat_lit 300) (ec99905_10578_1_433 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_10578_1_545 e))) (ec99905_10578_1_436 e ec99905_10578_1_61 (ec99905_10578_1_237 e) ec99905_10578_1_325 (ec99905_10578_1_435 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1216) ec99905_10578_1_58 (ec99905_10578_1_341 e) (Nat.add ec99905_10578_1_245 ec99905_10578_1_249) ec99905_10578_1_86 (ec99905_10578_1_237 e) (Nat.mul (nat_lit 300) ec99905_10578_1_106) (ec99905_10578_1_80 ec99905_10578_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10578_1_370 e) ec99905_10578_1_50 ec99905_10578_1_106 (nat_lit 300) (ec99905_10578_1_367 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_10578_1_519 e))) (ec99905_10578_1_366 e ec99905_10578_1_37 (ec99905_10578_1_237 e) (ec99905_10578_1_229 e) (ec99905_10578_1_368 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_370 e) ec99905_10578_1_245 ec99905_10578_1_249 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_370 e) ec99905_10578_1_226 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_370 e) ec99905_10578_1_93 (ec99905_10578_1_90 e) ec99905_10578_1_129 ec99905_10578_1_127 (ec99905_10578_1_372 e ec99905_10578_1_50 ec99905_10578_1_107 (nat_lit 100) (ec99905_10578_1_366 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_10578_1_519 e))) (ec99905_10578_1_367 e ec99905_10578_1_10 (ec99905_10578_1_90 e) ec99905_10578_1_128 (ec99905_10578_1_490 e)) (ec99905_10578_1_99 ec99905_10578_1_211 (ec99905_10578_1_90 e) (ec99905_10578_1_99 ec99905_10578_1_196 ec99905_10578_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10578_1_196 ec99905_10578_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_10578_1_196 ec99905_10578_1_50 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10578_1_211 ec99905_10578_1_196 ec99905_10578_1_204.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_10578_1_203 (ec99905_10578_1_51 e) (ec99905_10578_1_17 e ec_h0) ec99905_10578_1_205)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10578_1_370 e) (ec99905_10578_1_120 e) (ec99905_10578_1_237 e) ec99905_10578_1_167 ec99905_10578_1_165 (ec99905_10578_1_372 e (ec99905_10578_1_90 e) ec99905_10578_1_134 (nat_lit 3) (ec99905_10578_1_366 e ec99905_10578_1_10 (ec99905_10578_1_90 e) ec99905_10578_1_128 (ec99905_10578_1_490 e))) (ec99905_10578_1_367 e ec99905_10578_1_37 (ec99905_10578_1_237 e) (ec99905_10578_1_229 e) (ec99905_10578_1_368 e)) (ec99905_10578_1_193 e)))))) (ec99905_10578_1_444 e ec99905_10578_1_172 Bool.true (nat_lit 2551) (ec99905_10578_1_443 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_50 (nat_lit 0) ec99905_10578_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10578_1_434 e)) (ec99905_10578_1_549 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_10578_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10578_1_224 e) ec99905_10578_1_72 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10578_1_224 e) ec99905_10578_1_72) (ec99905_10578_1_237 e) ec99905_10578_1_265 (ec99905_10578_1_29 (nat_lit 64) (ec99905_10578_1_224 e) ec99905_10578_1_50 ((ec99905_10578_1_186 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_203 (ec99905_10578_1_51 e) ec99905_10578_1_205 (ec99905_10578_1_17 e ec_h0)))) (ec99905_10578_1_589 e ec_h0)

private theorem ec99905_10578_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_10578_1_72 (ec99905_10578_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_10578_1_224 e) ec99905_10578_1_72 (ec99905_10578_1_590 e ec_h0)

private theorem ec99905_10578_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_277 e) ec99905_10578_1_339 → @Eq Real (ec99905_10578_1_266 e) (ec99905_10578_1_277 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_425 ec99905_10578_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_266 e) (ec99905_10578_1_277 e) ec99905_10578_1_425 ec99905_10578_1_339 (ec99905_10578_1_587 e)

private theorem ec99905_10578_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_291) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_291 (ec99905_10578_1_274 e) (ec99905_10578_1_552 e) (ec99905_10578_1_586 e)

private theorem ec99905_10578_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_291 (ec99905_10578_1_552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_291 (ec99905_10578_1_274 e) (ec99905_10578_1_552 e) (ec99905_10578_1_586 e)

private theorem ec99905_10578_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_274 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_291) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_291 (ec99905_10578_1_274 e) (ec99905_10578_1_552 e) (ec99905_10578_1_586 e)

private theorem ec99905_10578_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_210 e) (ec99905_10578_1_239 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_429 ec99905_10578_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_210 e) (ec99905_10578_1_239 e) ec99905_10578_1_429 ec99905_10578_1_437 (ec99905_10578_1_565 e ec99905_10578_1_294 (ec99905_10578_1_210 e) (ec99905_10578_1_555 e) (ec99905_10578_1_583 e)) (ec99905_10578_1_562 e ec99905_10578_1_305 (ec99905_10578_1_239 e) (ec99905_10578_1_559 e) (ec99905_10578_1_564 e))

private theorem ec99905_10578_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_429 ec99905_10578_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_596 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10578_1_202 e) (ec99905_10578_1_212 e) (ec99905_10578_1_125 e))

private theorem ec99905_10578_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_266 e) ec99905_10578_1_426 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_274 e) (ec99905_10578_1_266 e)) (Nat.add ec99905_10578_1_423 ec99905_10578_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e (ec99905_10578_1_274 e) (ec99905_10578_1_266 e) ec99905_10578_1_423 ec99905_10578_1_426 (ec99905_10578_1_593 e)

private theorem ec99905_10578_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_210 e) ec99905_10578_1_223) ec99905_10578_1_471 → @LE.le Real Real.instLE (ec99905_10578_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_210 e) ec99905_10578_1_223) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_424 ec99905_10578_1_471) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_571 e (ec99905_10578_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_210 e) ec99905_10578_1_223) ec99905_10578_1_424 ec99905_10578_1_471 (ec99905_10578_1_595 e)

private theorem ec99905_10578_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_377 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_285 (ec99905_10578_1_377 e) (ec99905_10578_1_551 e) (ec99905_10578_1_594 e)

private theorem ec99905_10578_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_377 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_285 (ec99905_10578_1_377 e) (ec99905_10578_1_551 e) (ec99905_10578_1_594 e)

private theorem ec99905_10578_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_285 (ec99905_10578_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_285 (ec99905_10578_1_377 e) (ec99905_10578_1_551 e) (ec99905_10578_1_594 e)

private theorem ec99905_10578_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_491) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_491 Bool.false (nat_lit 2457599) (ec99905_10578_1_597 e)

private theorem ec99905_10578_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10578_1_268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_10578_1_202 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_29 (nat_lit 1) (ec99905_10578_1_268 e) (ec99905_10578_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_10578_1_59 (ec99905_10578_1_392 e) (Nat.add ec99905_10578_1_176 ec99905_10578_1_304) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_268 e) (nat_lit 0) ec99905_10578_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10578_1_413 e)) (ec99905_10578_1_415 e ec99905_10578_1_13 (ec99905_10578_1_268 e) ec99905_10578_1_166 (ec99905_10578_1_511 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10578_1_422 e ec99905_10578_1_176 ec99905_10578_1_304 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10578_1_413 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_202 e) (nat_lit 0) ec99905_10578_1_160 (ec99905_10578_1_421 e) (ec99905_10578_1_410 e ec99905_10578_1_40 (ec99905_10578_1_202 e) (ec99905_10578_1_318 e) (ec99905_10578_1_411 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10578_1_187 e)).1) (ec99905_10578_1_422 e ec99905_10578_1_131 ec99905_10578_1_280 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10578_1_413 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_92 (nat_lit 0) ec99905_10578_1_105 (ec99905_10578_1_421 e) (ec99905_10578_1_410 e (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10578_1_530 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec99905_10578_1_28 ec99905_10578_1_231 (Nat.add ec99905_10578_1_175 ec99905_10578_1_197) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_92 (nat_lit 0) (ec99905_10578_1_44 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_10578_1_263) (ec99905_10578_1_259 (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10578_1_405) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_10578_1_263 ec99905_10578_1_175 ec99905_10578_1_197 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_10578_1_263 ec99905_10578_1_148 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_10578_1_263 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_50 (nat_lit 0) ec99905_10578_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_10578_1_263) (ec99905_10578_1_261 ec99905_10578_1_6 ec99905_10578_1_50 ec99905_10578_1_154 ec99905_10578_1_260) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_10578_1_263 ec99905_10578_1_79 ec99905_10578_1_92 ec99905_10578_1_132 ec99905_10578_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_10578_1_263 ec99905_10578_1_50 ec99905_10578_1_97 (nat_lit 4) (ec99905_10578_1_259 ec99905_10578_1_6 ec99905_10578_1_50 ec99905_10578_1_154 ec99905_10578_1_260)) (ec99905_10578_1_261 (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10578_1_405) ec99905_10578_1_228)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10578_1_413 e) (ec99905_10578_1_254 e) (ec99905_10578_1_268 e) ec99905_10578_1_227 ec99905_10578_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10578_1_413 e) (ec99905_10578_1_202 e) ec99905_10578_1_92 ec99905_10578_1_161 ec99905_10578_1_116 (ec99905_10578_1_415 e ec99905_10578_1_40 (ec99905_10578_1_202 e) (ec99905_10578_1_318 e) (ec99905_10578_1_411 e)) (ec99905_10578_1_415 e (nat_lit 1) ec99905_10578_1_92 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10578_1_530 e))) (ec99905_10578_1_410 e ec99905_10578_1_13 (ec99905_10578_1_268 e) ec99905_10578_1_166 (ec99905_10578_1_511 e)) (ec99905_10578_1_218 e))))) (ec99905_10578_1_588 e ec_h0)

private theorem ec99905_10578_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_384 e) ec99905_10578_1_407 → @Eq Real (ec99905_10578_1_377 e) (ec99905_10578_1_384 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_420 ec99905_10578_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_377 e) (ec99905_10578_1_384 e) ec99905_10578_1_420 ec99905_10578_1_407 (ec99905_10578_1_601 e)

private theorem ec99905_10578_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_492 ec99905_10578_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_492 ec99905_10578_1_452 Bool.false Bool.false (ec99905_10578_1_603 e)

private theorem ec99905_10578_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_384 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_278 (ec99905_10578_1_384 e) (ec99905_10578_1_547 e) (ec99905_10578_1_602 e)

private theorem ec99905_10578_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_278 (ec99905_10578_1_547 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_278 (ec99905_10578_1_384 e) (ec99905_10578_1_547 e) (ec99905_10578_1_602 e)

private theorem ec99905_10578_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_278 (ec99905_10578_1_384 e) (ec99905_10578_1_547 e) (ec99905_10578_1_602 e)

private theorem ec99905_10578_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_274 e) (ec99905_10578_1_266 e)) ec99905_10578_1_489 → @Eq Real (ec99905_10578_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_274 e) (ec99905_10578_1_266 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_406 ec99905_10578_1_489) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_274 e) (ec99905_10578_1_266 e)) ec99905_10578_1_406 ec99905_10578_1_489 (ec99905_10578_1_607 e)

private theorem ec99905_10578_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_271 (ec99905_10578_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_271 (ec99905_10578_1_224 e) (ec99905_10578_1_544 e) (ec99905_10578_1_608 e)

private theorem ec99905_10578_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_224 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_271 (ec99905_10578_1_224 e) (ec99905_10578_1_544 e) (ec99905_10578_1_608 e)

private theorem ec99905_10578_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_271 (ec99905_10578_1_224 e) (ec99905_10578_1_544 e) (ec99905_10578_1_608 e)

private theorem ec99905_10578_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_88 ec99905_10578_1_328 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_224 e) ec99905_10578_1_88) (Nat.add ec99905_10578_1_404 ec99905_10578_1_328) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e (ec99905_10578_1_224 e) ec99905_10578_1_88 ec99905_10578_1_404 ec99905_10578_1_328 (ec99905_10578_1_613 e)

private theorem ec99905_10578_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_241 e) ec99905_10578_1_379 → @Eq Real (ec99905_10578_1_241 e) (ec99905_10578_1_224 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_402 ec99905_10578_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_566 e (ec99905_10578_1_224 e) (ec99905_10578_1_241 e) ec99905_10578_1_402 ec99905_10578_1_379 (ec99905_10578_1_612 e)

private theorem ec99905_10578_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_262 (ec99905_10578_1_541 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_262 ec99905_10578_1_23 (ec99905_10578_1_541 e) (ec99905_10578_1_611 e)

private theorem ec99905_10578_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_262 ec99905_10578_1_23 (ec99905_10578_1_541 e) (ec99905_10578_1_611 e)

private theorem ec99905_10578_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_262 ec99905_10578_1_23 (ec99905_10578_1_541 e) (ec99905_10578_1_611 e)

private theorem ec99905_10578_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_10578_1_23) (Nat.mul (nat_lit 2) ec99905_10578_1_398) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_573 e ec99905_10578_1_23 ec99905_10578_1_398 (nat_lit 2) (ec99905_10578_1_617 e)

private theorem ec99905_10578_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_23)) (Nat.mul (nat_lit 256) ec99905_10578_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_570 e ec99905_10578_1_23 ec99905_10578_1_399 (nat_lit 256) (ec99905_10578_1_618 e)

private theorem ec99905_10578_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_90 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_253 (ec99905_10578_1_90 e) (ec99905_10578_1_538 e) (ec99905_10578_1_616 e)

private theorem ec99905_10578_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_253 (ec99905_10578_1_538 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_253 (ec99905_10578_1_90 e) (ec99905_10578_1_538 e) (ec99905_10578_1_616 e)

private theorem ec99905_10578_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_90 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_253 (ec99905_10578_1_90 e) (ec99905_10578_1_538 e) (ec99905_10578_1_616 e)

private theorem ec99905_10578_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_10578_1_207) ec99905_10578_1_337 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_10578_1_207) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_401 ec99905_10578_1_337) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_571 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_10578_1_207) ec99905_10578_1_401 ec99905_10578_1_337 (ec99905_10578_1_620 e)

private theorem ec99905_10578_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_10578_1_90 e))) (Nat.mul (nat_lit 3) ec99905_10578_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_570 e (ec99905_10578_1_90 e) ec99905_10578_1_395 (nat_lit 3) (ec99905_10578_1_621 e)

private theorem ec99905_10578_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_251) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_251 ec99905_10578_1_21 (ec99905_10578_1_536 e) (ec99905_10578_1_622 e)

private theorem ec99905_10578_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_251) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_251 ec99905_10578_1_21 (ec99905_10578_1_536 e) (ec99905_10578_1_622 e)

private theorem ec99905_10578_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_251 (ec99905_10578_1_536 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_251 ec99905_10578_1_21 (ec99905_10578_1_536 e) (ec99905_10578_1_622 e)

private theorem ec99905_10578_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_274 e) (ec99905_10578_1_266 e)) (Nat.add ec99905_10578_1_423 ec99905_10578_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_598 e (ec99905_10578_1_585 e)

private theorem ec99905_10578_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_237 e) ec99905_10578_1_431 → @Eq Real (ec99905_10578_1_237 e) (ec99905_10578_1_120 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_400 ec99905_10578_1_431) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_566 e (ec99905_10578_1_120 e) (ec99905_10578_1_237 e) ec99905_10578_1_400 ec99905_10578_1_431 (ec99905_10578_1_625 e)

private theorem ec99905_10578_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_10578_1_23) ec99905_10578_1_403 → @Eq Real ec99905_10578_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_10578_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_394 ec99905_10578_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e ec99905_10578_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_10578_1_23) ec99905_10578_1_394 ec99905_10578_1_403 (ec99905_10578_1_626 e)

private theorem ec99905_10578_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_240 (ec99905_10578_1_533 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_240 ec99905_10578_1_19 (ec99905_10578_1_533 e) (ec99905_10578_1_628 e)

private theorem ec99905_10578_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_240 ec99905_10578_1_19 (ec99905_10578_1_533 e) (ec99905_10578_1_628 e)

private theorem ec99905_10578_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_240 ec99905_10578_1_19 (ec99905_10578_1_533 e) (ec99905_10578_1_628 e)

private theorem ec99905_10578_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10578_1_19) (Nat.mul (nat_lit 1) ec99905_10578_1_387) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_579 e (nat_lit 1) (ec99905_10578_1_634 e)

private theorem ec99905_10578_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_10578_1_19) (Nat.mul (nat_lit 3) ec99905_10578_1_387) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_579 e (nat_lit 3) (ec99905_10578_1_634 e)

private theorem ec99905_10578_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_207 ec99905_10578_1_327 → @Eq Real ec99905_10578_1_19 ec99905_10578_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_388 ec99905_10578_1_327) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e ec99905_10578_1_19 ec99905_10578_1_207 ec99905_10578_1_388 ec99905_10578_1_327 (ec99905_10578_1_633 e)

private theorem ec99905_10578_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_213) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_213 ec99905_10578_1_20 (ec99905_10578_1_528 e) (ec99905_10578_1_632 e)

private theorem ec99905_10578_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_213 (ec99905_10578_1_528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_213 ec99905_10578_1_20 (ec99905_10578_1_528 e) (ec99905_10578_1_632 e)

private theorem ec99905_10578_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_213) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_213 ec99905_10578_1_20 (ec99905_10578_1_528 e) (ec99905_10578_1_632 e)

private theorem ec99905_10578_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_24 ec99905_10578_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_52 ec99905_10578_1_24) (Nat.add ec99905_10578_1_393 ec99905_10578_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e ec99905_10578_1_52 ec99905_10578_1_24 ec99905_10578_1_393 ec99905_10578_1_345 (ec99905_10578_1_635 e)

private theorem ec99905_10578_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_21 ec99905_10578_1_389 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_46 ec99905_10578_1_21) (Nat.add ec99905_10578_1_390 ec99905_10578_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e ec99905_10578_1_46 ec99905_10578_1_21 ec99905_10578_1_390 ec99905_10578_1_389 (ec99905_10578_1_636 e)

private theorem ec99905_10578_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_46 ec99905_10578_1_21) ec99905_10578_1_476 → @Eq Real ec99905_10578_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_46 ec99905_10578_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_386 ec99905_10578_1_476) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e ec99905_10578_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_46 ec99905_10578_1_21) ec99905_10578_1_386 ec99905_10578_1_476 (ec99905_10578_1_640 e)

private theorem ec99905_10578_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_75 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_208 (ec99905_10578_1_75 e) (ec99905_10578_1_526 e) (ec99905_10578_1_639 e)

private theorem ec99905_10578_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_75 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_208 (ec99905_10578_1_75 e) (ec99905_10578_1_526 e) (ec99905_10578_1_639 e)

private theorem ec99905_10578_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_208 (ec99905_10578_1_526 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_208 (ec99905_10578_1_75 e) (ec99905_10578_1_526 e) (ec99905_10578_1_639 e)

private theorem ec99905_10578_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_238 e) ec99905_10578_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_75 e) (ec99905_10578_1_238 e)) (Nat.add ec99905_10578_1_383 ec99905_10578_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e (ec99905_10578_1_75 e) (ec99905_10578_1_238 e) ec99905_10578_1_383 ec99905_10578_1_358 (ec99905_10578_1_644 e)

private theorem ec99905_10578_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_200) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_200 (ec99905_10578_1_241 e) (ec99905_10578_1_522 e) (ec99905_10578_1_646 e)

private theorem ec99905_10578_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_241 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_200) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_200 (ec99905_10578_1_241 e) (ec99905_10578_1_522 e) (ec99905_10578_1_646 e)

private theorem ec99905_10578_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_200 (ec99905_10578_1_522 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_200 (ec99905_10578_1_241 e) (ec99905_10578_1_522 e) (ec99905_10578_1_646 e)

private theorem ec99905_10578_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_237 e) (ec99905_10578_1_120 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_400 ec99905_10578_1_431) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_630 e (ec99905_10578_1_562 e ec99905_10578_1_302 (ec99905_10578_1_237 e) (ec99905_10578_1_557 e) (ec99905_10578_1_582 e))

private theorem ec99905_10578_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_400 ec99905_10578_1_431) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_651 e (ec99905_10578_1_193 e)

private theorem ec99905_10578_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_75 e)) ec99905_10578_1_382 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_241 e) (ec99905_10578_1_75 e))) (Nat.add ec99905_10578_1_380 ec99905_10578_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10578_1_561 e) (ec99905_10578_1_241 e) (ec99905_10578_1_75 e) ec99905_10578_1_380 ec99905_10578_1_382 (ec99905_10578_1_649 e)

private theorem ec99905_10578_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_192 (ec99905_10578_1_123 e) (ec99905_10578_1_516 e) (ec99905_10578_1_650 e)

private theorem ec99905_10578_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_192 (ec99905_10578_1_516 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_192 (ec99905_10578_1_123 e) (ec99905_10578_1_516 e) (ec99905_10578_1_650 e)

private theorem ec99905_10578_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_123 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_192 (ec99905_10578_1_123 e) (ec99905_10578_1_516 e) (ec99905_10578_1_650 e)

private theorem ec99905_10578_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec99905_10578_1_486) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_486 Bool.false (nat_lit 1638399) (ec99905_10578_1_652 e)

private theorem ec99905_10578_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_377 e) (ec99905_10578_1_384 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_420 ec99905_10578_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_605 e (ec99905_10578_1_609 e)

private theorem ec99905_10578_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_420 ec99905_10578_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_658 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10578_1_373 e) (ec99905_10578_1_381 e) (ec99905_10578_1_342 e))

private theorem ec99905_10578_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_20 ec99905_10578_1_385 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e) ec99905_10578_1_20) (Nat.add ec99905_10578_1_375 ec99905_10578_1_385) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_575 e ec99905_10578_1_20 ec99905_10578_1_375 ec99905_10578_1_385 (ec99905_10578_1_654 e)

private theorem ec99905_10578_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_90 e) ec99905_10578_1_396 → @LE.le Real Real.instLE (ec99905_10578_1_123 e) (ec99905_10578_1_90 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_374 ec99905_10578_1_396) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_571 e (ec99905_10578_1_123 e) (ec99905_10578_1_90 e) ec99905_10578_1_374 ec99905_10578_1_396 (ec99905_10578_1_656 e)

private theorem ec99905_10578_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_179 (ec99905_10578_1_290 e) (ec99905_10578_1_496 e) (ec99905_10578_1_655 e)

private theorem ec99905_10578_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_179 (ec99905_10578_1_496 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_179 (ec99905_10578_1_290 e) (ec99905_10578_1_496 e) (ec99905_10578_1_655 e)

private theorem ec99905_10578_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_179 (ec99905_10578_1_290 e) (ec99905_10578_1_496 e) (ec99905_10578_1_655 e)

private theorem ec99905_10578_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_484) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_484 Bool.false (nat_lit 2457599) (ec99905_10578_1_660 e)

private theorem ec99905_10578_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_162 (ec99905_10578_1_238 e) (ec99905_10578_1_479 e) (ec99905_10578_1_664 e)

private theorem ec99905_10578_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_162 (ec99905_10578_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_162 (ec99905_10578_1_238 e) (ec99905_10578_1_479 e) (ec99905_10578_1_664 e)

private theorem ec99905_10578_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_162 (ec99905_10578_1_238 e) (ec99905_10578_1_479 e) (ec99905_10578_1_664 e)

private theorem ec99905_10578_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_377 e) ec99905_10578_1_419 → @LT.lt Real Real.instLT (ec99905_10578_1_290 e) (ec99905_10578_1_377 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_371 ec99905_10578_1_419) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_567 e (ec99905_10578_1_290 e) (ec99905_10578_1_377 e) ec99905_10578_1_371 ec99905_10578_1_419 (ec99905_10578_1_665 e)

private theorem ec99905_10578_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_135 (ec99905_10578_1_446 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_135 (ec99905_10578_1_287 e) (ec99905_10578_1_446 e) (ec99905_10578_1_668 e)

private theorem ec99905_10578_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_287 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_135 (ec99905_10578_1_287 e) (ec99905_10578_1_446 e) (ec99905_10578_1_668 e)

private theorem ec99905_10578_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_135 (ec99905_10578_1_287 e) (ec99905_10578_1_446 e) (ec99905_10578_1_668 e)

private theorem ec99905_10578_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_149 e ec99905_10578_1_20) ec99905_10578_1_467 → @Eq Real (ec99905_10578_1_238 e) (ec99905_10578_1_149 e ec99905_10578_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_364 ec99905_10578_1_467) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_238 e) (ec99905_10578_1_149 e ec99905_10578_1_20) ec99905_10578_1_364 ec99905_10578_1_467 (ec99905_10578_1_667 e)

private theorem ec99905_10578_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_527 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_485 ec99905_10578_1_527) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_485 ec99905_10578_1_527 Bool.false Bool.false (ec99905_10578_1_666 e)

private theorem ec99905_10578_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_101 (ec99905_10578_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_101 ec99905_10578_1_24 (ec99905_10578_1_427 e) (ec99905_10578_1_671 e)

private theorem ec99905_10578_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_101 ec99905_10578_1_24 (ec99905_10578_1_427 e) (ec99905_10578_1_671 e)

private theorem ec99905_10578_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_101 ec99905_10578_1_24 (ec99905_10578_1_427 e) (ec99905_10578_1_671 e)

private theorem ec99905_10578_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_75 e) (ec99905_10578_1_238 e)) ec99905_10578_1_459 → @Eq Real (ec99905_10578_1_287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_75 e) (ec99905_10578_1_238 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_355 ec99905_10578_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_75 e) (ec99905_10578_1_238 e)) ec99905_10578_1_355 ec99905_10578_1_459 (ec99905_10578_1_672 e)

private theorem ec99905_10578_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_24)) (Nat.mul (nat_lit 256) ec99905_10578_1_346) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_570 e ec99905_10578_1_24 ec99905_10578_1_346 (nat_lit 256) (ec99905_10578_1_678 e)

private theorem ec99905_10578_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_57 (ec99905_10578_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_57 ec99905_10578_1_22 (ec99905_10578_1_397 e) (ec99905_10578_1_676 e)

private theorem ec99905_10578_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_57 ec99905_10578_1_22 (ec99905_10578_1_397 e) (ec99905_10578_1_676 e)

private theorem ec99905_10578_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10578_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_27 (ec99905_10578_1_277 e) ec99905_10578_1_286 (ec99905_10578_1_681 e)

private theorem ec99905_10578_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_27 (ec99905_10578_1_277 e) ec99905_10578_1_286 (ec99905_10578_1_681 e)

private theorem ec99905_10578_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_27 ec99905_10578_1_286 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_27 (ec99905_10578_1_277 e) ec99905_10578_1_286 (ec99905_10578_1_681 e)

private theorem ec99905_10578_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10578_1_207) ec99905_10578_1_334 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10578_1_207) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_356 ec99905_10578_1_334) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_571 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10578_1_207) ec99905_10578_1_356 ec99905_10578_1_334 (ec99905_10578_1_680 e)

private theorem ec99905_10578_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_52 ec99905_10578_1_24) ec99905_10578_1_461 → @Eq Real ec99905_10578_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_52 ec99905_10578_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_344 ec99905_10578_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e ec99905_10578_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_52 ec99905_10578_1_24) ec99905_10578_1_344 ec99905_10578_1_461 (ec99905_10578_1_682 e)

private theorem ec99905_10578_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_0 ec99905_10578_1_207 ec99905_10578_1_139 (ec99905_10578_1_686 e)

private theorem ec99905_10578_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_207) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 ec99905_10578_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e ec99905_10578_1_0 ec99905_10578_1_207 ec99905_10578_1_139 (ec99905_10578_1_686 e)

private theorem ec99905_10578_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_0 ec99905_10578_1_139 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_0 ec99905_10578_1_207 ec99905_10578_1_139 (ec99905_10578_1_686 e)

private theorem ec99905_10578_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_287 e) ec99905_10578_1_354 → @Eq Real (ec99905_10578_1_277 e) (ec99905_10578_1_287 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_335 ec99905_10578_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_277 e) (ec99905_10578_1_287 e) ec99905_10578_1_335 ec99905_10578_1_354 (ec99905_10578_1_684 e)

private theorem ec99905_10578_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181337028267787005633177600)) (ec99905_10578_1_691 e)

private theorem ec99905_10578_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10578_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_565 e (nat_lit 1) ec99905_10578_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181337028267787005633177600)) (ec99905_10578_1_691 e)

private theorem ec99905_10578_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10578_1_207) (Nat.mul (nat_lit 1) ec99905_10578_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_578 e (nat_lit 1) (ec99905_10578_1_689 e)

private theorem ec99905_10578_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10578_1_207) (Nat.mul (nat_lit 406) ec99905_10578_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_578 e (nat_lit 406) (ec99905_10578_1_689 e)

private theorem ec99905_10578_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10578_1_207)) (Nat.mul (nat_lit 100) ec99905_10578_1_330) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_570 e ec99905_10578_1_207 ec99905_10578_1_330 (nat_lit 100) (ec99905_10578_1_690 e)

private theorem ec99905_10578_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_10578_1_207) (Nat.mul (nat_lit 595) ec99905_10578_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_578 e (nat_lit 595) (ec99905_10578_1_689 e)

private theorem ec99905_10578_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_274 e) (ec99905_10578_1_266 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_406 ec99905_10578_1_489) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_610 e (ec99905_10578_1_629 e)

private theorem ec99905_10578_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10578_1_50) (Nat.mul (nat_lit 70) ec99905_10578_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_577 e (nat_lit 70) (ec99905_10578_1_693 e)

private theorem ec99905_10578_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10578_1_50)) (Nat.mul (nat_lit 18446744073709551616) ec99905_10578_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_570 e ec99905_10578_1_50 ec99905_10578_1_321 (nat_lit 18446744073709551616) (ec99905_10578_1_694 e)

private theorem ec99905_10578_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_10578_1_50) (Nat.mul (nat_lit 1048576) ec99905_10578_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_577 e (nat_lit 1048576) (ec99905_10578_1_693 e)

private theorem ec99905_10578_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_76 ec99905_10578_1_332 → @LT.lt Real Real.instLT ec99905_10578_1_222 ec99905_10578_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_338 ec99905_10578_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_567 e ec99905_10578_1_222 ec99905_10578_1_76 ec99905_10578_1_338 ec99905_10578_1_332 (ec99905_10578_1_697 e)

private theorem ec99905_10578_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add (nat_lit 0) ec99905_10578_1_323) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_567 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_50 (nat_lit 0) ec99905_10578_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10578_1_561 e)) (ec99905_10578_1_693 e)

private theorem ec99905_10578_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add (nat_lit 0) ec99905_10578_1_323) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_704 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_10578_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_224 e) ec99905_10578_1_404 → @LT.lt Real Real.instLT ec99905_10578_1_72 (ec99905_10578_1_224 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_331 ec99905_10578_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_567 e ec99905_10578_1_72 (ec99905_10578_1_224 e) ec99905_10578_1_331 ec99905_10578_1_404 (ec99905_10578_1_701 e)

private theorem ec99905_10578_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 45334257066946751267150079)) ec99905_10578_1_329) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_329 Bool.true (nat_lit 45334257066946751267150079) (ec99905_10578_1_705 e)

private theorem ec99905_10578_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10578_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_10578_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_394 ec99905_10578_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_631 e (ec99905_10578_1_619 e)

private theorem ec99905_10578_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_394 ec99905_10578_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_708 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec99905_10578_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_448 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_340 ec99905_10578_1_448) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_340 ec99905_10578_1_448 Bool.true Bool.true (ec99905_10578_1_707 e)

private theorem ec99905_10578_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_480 Bool.false (nat_lit 2457599) (ec99905_10578_1_709 e)

private theorem ec99905_10578_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10578_1_290 e) (ec99905_10578_1_377 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_371 ec99905_10578_1_419) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_670 e (ec99905_10578_1_600 e)

private theorem ec99905_10578_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_241 e) (ec99905_10578_1_224 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_402 ec99905_10578_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_615 e (ec99905_10578_1_648 e)

private theorem ec99905_10578_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_402 ec99905_10578_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_713 e (ec99905_10578_1_234 e).2

private theorem ec99905_10578_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_475 Bool.false (nat_lit 2457599) (ec99905_10578_1_714 e)

private theorem ec99905_10578_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_46 ec99905_10578_1_21) (Nat.add ec99905_10578_1_390 ec99905_10578_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_642 e (ec99905_10578_1_627 e)

private theorem ec99905_10578_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_266 e) (ec99905_10578_1_277 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_425 ec99905_10578_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_592 e (ec99905_10578_1_685 e)

private theorem ec99905_10578_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_425 ec99905_10578_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_717 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10578_1_256 e) (ec99905_10578_1_270 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_10578_1_190 e) (ec99905_10578_1_8 e)))

private theorem ec99905_10578_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_210 e) ec99905_10578_1_223) (Nat.add ec99905_10578_1_428 ec99905_10578_1_336) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e (ec99905_10578_1_210 e) ec99905_10578_1_223 ec99905_10578_1_428 ec99905_10578_1_336 (ec99905_10578_1_562 e ec99905_10578_1_294 (ec99905_10578_1_210 e) (ec99905_10578_1_555 e) (ec99905_10578_1_583 e)) (ec99905_10578_1_695 e)

private theorem ec99905_10578_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_478 ec99905_10578_1_488) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_478 ec99905_10578_1_488 Bool.false Bool.false (ec99905_10578_1_715 e)

private theorem ec99905_10578_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_469) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_469 Bool.false (nat_lit 2457599) (ec99905_10578_1_718 e)

private theorem ec99905_10578_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10578_1_123 e) (ec99905_10578_1_90 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_374 ec99905_10578_1_396) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_662 e (ec99905_10578_1_623 e)

private theorem ec99905_10578_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_524 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_472 ec99905_10578_1_524) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_472 ec99905_10578_1_524 Bool.false Bool.false (ec99905_10578_1_721 e)

private theorem ec99905_10578_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_374 ec99905_10578_1_396) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_722 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_10578_1_70 e) (ec99905_10578_1_51 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_10578_1_31 e) (ec99905_10578_1_4 e) (ec99905_10578_1_25 e ec_h0).2) (ec99905_10578_1_376 e ec_h0))

private theorem ec99905_10578_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 4915199)) ec99905_10578_1_470) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_470 Bool.false (nat_lit 4915199) (ec99905_10578_1_724 e ec_h0)

private theorem ec99905_10578_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_535 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_473 ec99905_10578_1_535) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_572 e ec99905_10578_1_473 ec99905_10578_1_535 Bool.false Bool.false (ec99905_10578_1_725 e ec_h0)

private theorem ec99905_10578_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e) ec99905_10578_1_20) (Nat.add ec99905_10578_1_375 ec99905_10578_1_385) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_661 e (ec99905_10578_1_638 e)

private theorem ec99905_10578_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_241 e) (ec99905_10578_1_75 e))) (Nat.add ec99905_10578_1_380 ec99905_10578_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_653 e (ec99905_10578_1_645 e)

private theorem ec99905_10578_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_290 e) ec99905_10578_1_369 → @Eq Real (ec99905_10578_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_241 e) (ec99905_10578_1_75 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_466 ec99905_10578_1_369) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_566 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_241 e) (ec99905_10578_1_75 e)) (ec99905_10578_1_290 e) ec99905_10578_1_466 ec99905_10578_1_369 (ec99905_10578_1_728 e)

private theorem ec99905_10578_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_224 e) ec99905_10578_1_88) (Nat.add ec99905_10578_1_404 ec99905_10578_1_328) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_614 e (ec99905_10578_1_702 e)

private theorem ec99905_10578_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10578_1_72 (ec99905_10578_1_224 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_331 ec99905_10578_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_706 e (ec99905_10578_1_613 e)

private theorem ec99905_10578_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_75 e) (ec99905_10578_1_238 e)) (Nat.add ec99905_10578_1_383 ec99905_10578_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_647 e (ec99905_10578_1_669 e)

private theorem ec99905_10578_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_52 ec99905_10578_1_24) (Nat.add ec99905_10578_1_393 ec99905_10578_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_641 e (ec99905_10578_1_677 e)

private theorem ec99905_10578_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_10578_1_207) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_401 ec99905_10578_1_337) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_624 e (ec99905_10578_1_698 e)

private theorem ec99905_10578_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_401 ec99905_10578_1_337) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_734 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_10578_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10578_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_210 e) ec99905_10578_1_223) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_424 ec99905_10578_1_471) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_599 e (ec99905_10578_1_719 e)

private theorem ec99905_10578_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 19199)) ec99905_10578_1_464) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_464 Bool.false (nat_lit 19199) (ec99905_10578_1_735 e)

private theorem ec99905_10578_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10578_1_19 ec99905_10578_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_388 ec99905_10578_1_327) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_637 e (ec99905_10578_1_689 e)

private theorem ec99905_10578_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_388 ec99905_10578_1_327) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_738 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_10578_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_468 ec99905_10578_1_525) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_468 ec99905_10578_1_525 Bool.false Bool.false (ec99905_10578_1_737 e)

private theorem ec99905_10578_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 9830399)) ec99905_10578_1_456) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_456 Bool.false (nat_lit 9830399) (ec99905_10578_1_739 e)

private theorem ec99905_10578_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_457 ec99905_10578_1_481) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_457 ec99905_10578_1_481 Bool.false Bool.false (ec99905_10578_1_741 e)

private theorem ec99905_10578_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_10578_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_224 e) ec99905_10578_1_88) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_438 ec99905_10578_1_463) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_567 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_10578_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_224 e) ec99905_10578_1_88) ec99905_10578_1_438 ec99905_10578_1_463 (ec99905_10578_1_570 e (ec99905_10578_1_237 e) ec99905_10578_1_430 (nat_lit 65536) (ec99905_10578_1_565 e ec99905_10578_1_302 (ec99905_10578_1_237 e) (ec99905_10578_1_557 e) (ec99905_10578_1_582 e))) (ec99905_10578_1_730 e)

private theorem ec99905_10578_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_438 ec99905_10578_1_463) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_744 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_10578_1_224 e)).2.1 ((ec99905_10578_1_183 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10578_1_4 e)).1))

private theorem ec99905_10578_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_10578_1_507) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_507 Bool.true (nat_lit 24) (ec99905_10578_1_745 e)

private theorem ec99905_10578_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_331 ec99905_10578_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_731 e (ec99905_10578_1_591 e ec_h0)

private theorem ec99905_10578_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_482 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_508 ec99905_10578_1_482) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_508 ec99905_10578_1_482 Bool.true Bool.true (ec99905_10578_1_746 e)

private theorem ec99905_10578_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457574)) ec99905_10578_1_462) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_462 Bool.true (nat_lit 2457574) (ec99905_10578_1_747 e ec_h0)

private theorem ec99905_10578_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_277 e) (ec99905_10578_1_287 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_335 ec99905_10578_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_692 e (ec99905_10578_1_673 e)

private theorem ec99905_10578_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_465 ec99905_10578_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_572 e ec99905_10578_1_465 ec99905_10578_1_510 Bool.true Bool.false (ec99905_10578_1_749 e ec_h0)

private theorem ec99905_10578_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_335 ec99905_10578_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_752 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10578_1_270 e) (ec99905_10578_1_282 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10578_1_45 e) (ec99905_10578_1_201 e) (ec99905_10578_1_217 e) (ec99905_10578_1_270 e) (ec99905_10578_1_282 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10578_1_171 e (ec99905_10578_1_201 e)) (ec99905_10578_1_270 e) (ec99905_10578_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10578_1_45 e) (ec99905_10578_1_201 e) (ec99905_10578_1_198 e) (ec99905_10578_1_272 e) (ec99905_10578_1_303 e) (ec99905_10578_1_55 e) (ec99905_10578_1_206 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10578_1_45 e) ec99905_10578_1_50 (ec99905_10578_1_272 e) (ec99905_10578_1_272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_10578_1_272 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10578_1_201 e) (ec99905_10578_1_45 e) (ec99905_10578_1_272 e) (ec99905_10578_1_198 e) (ec99905_10578_1_303 e) (ec99905_10578_1_206 e) (ec99905_10578_1_55 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10578_1_45 e) (ec99905_10578_1_272 e) ec99905_10578_1_50 (ec99905_10578_1_272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10578_1_272 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10578_1_282 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_10578_1_41 (ec99905_10578_1_31 e))))

private theorem ec99905_10578_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_450) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_450 Bool.false (nat_lit 2457599) (ec99905_10578_1_754 e)

private theorem ec99905_10578_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10578_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_46 ec99905_10578_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_386 ec99905_10578_1_476) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_643 e (ec99905_10578_1_716 e)

private theorem ec99905_10578_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_386 ec99905_10578_1_476) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_758 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_10578_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_505 Bool.false (nat_lit 2457599) (ec99905_10578_1_759 e)

private theorem ec99905_10578_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_424 ec99905_10578_1_471) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_736 e (ec99905_10578_1_604 e ec_h0)

private theorem ec99905_10578_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10578_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10578_1_207) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_356 ec99905_10578_1_334) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_687 e (ec99905_10578_1_696 e)

private theorem ec99905_10578_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_356 ec99905_10578_1_334) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_762 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_10578_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_509) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_509 Bool.false (nat_lit 2457599) (ec99905_10578_1_761 e ec_h0)

private theorem ec99905_10578_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_506 ec99905_10578_1_523) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_506 ec99905_10578_1_523 Bool.false Bool.false (ec99905_10578_1_760 e)

private theorem ec99905_10578_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 9599)) ec99905_10578_1_449) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_449 Bool.false (nat_lit 9599) (ec99905_10578_1_763 e)

private theorem ec99905_10578_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_478 ec99905_10578_1_488) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_720 e (ec99905_10578_1_657 e)

private theorem ec99905_10578_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10578_1_222 ec99905_10578_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_338 ec99905_10578_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_703 e (ec99905_10578_1_700 e)

private theorem ec99905_10578_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_338 ec99905_10578_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_768 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_10578_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 276095)) ec99905_10578_1_447) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_447 Bool.true (nat_lit 276095) (ec99905_10578_1_769 e)

private theorem ec99905_10578_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_241 e) (ec99905_10578_1_75 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_466 ec99905_10578_1_369) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_729 e (ec99905_10578_1_663 e)

private theorem ec99905_10578_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_466 ec99905_10578_1_369) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_771 e ((ec99905_10578_1_276 e).2.2.2.2.2.2.1 (ec99905_10578_1_451 e ec_h0))

private theorem ec99905_10578_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_238 e) (ec99905_10578_1_149 e ec99905_10578_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_364 ec99905_10578_1_467) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_674 e (ec99905_10578_1_727 e)

private theorem ec99905_10578_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_492 ec99905_10578_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_606 e (ec99905_10578_1_756 e)

private theorem ec99905_10578_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_364 ec99905_10578_1_467) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_773 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_10578_1_217 e) (ec99905_10578_1_70 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_10578_1_242 e) ((by decide +kernel))).1 (ec99905_10578_1_376 e ec_h0))

private theorem ec99905_10578_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_500) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_500 Bool.false (nat_lit 2457599) (ec99905_10578_1_772 e ec_h0)

private theorem ec99905_10578_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_499) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_499 Bool.false (nat_lit 2457599) (ec99905_10578_1_775 e ec_h0)

private theorem ec99905_10578_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_497 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_502 ec99905_10578_1_497) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_572 e ec99905_10578_1_502 ec99905_10578_1_497 Bool.false Bool.false (ec99905_10578_1_776 e ec_h0)

private theorem ec99905_10578_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_532 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_501 ec99905_10578_1_532) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_572 e ec99905_10578_1_501 ec99905_10578_1_532 Bool.false Bool.true (ec99905_10578_1_777 e ec_h0)

private theorem ec99905_10578_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_75 e) (ec99905_10578_1_238 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_355 ec99905_10578_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_679 e (ec99905_10578_1_732 e)

private theorem ec99905_10578_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_355 ec99905_10578_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_780 e ((ec99905_10578_1_264 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_10578_1_264 e).1 (ec99905_10578_1_352 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 804) ec99905_10578_1_35 (ec99905_10578_1_292 e) (Nat.add ec99905_10578_1_174 ec99905_10578_1_199) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_217 e) (nat_lit 0) (ec99905_10578_1_47 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10578_1_314 e)) (ec99905_10578_1_313 e (nat_lit 1) (ec99905_10578_1_217 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_10578_1_460 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_314 e) ec99905_10578_1_174 ec99905_10578_1_199 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_314 e) ec99905_10578_1_136 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10578_1_314 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_70 e) (nat_lit 0) ec99905_10578_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10578_1_314 e)) (ec99905_10578_1_307 e ec99905_10578_1_2 (ec99905_10578_1_70 e) (ec99905_10578_1_252 e) (ec99905_10578_1_310 e)) (ec99905_10578_1_376 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10578_1_314 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_10578_1_70 e)) (ec99905_10578_1_217 e) ec99905_10578_1_147 ec99905_10578_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10578_1_314 e) (ec99905_10578_1_70 e) ec99905_10578_1_115 (nat_lit 200) (ec99905_10578_1_313 e ec99905_10578_1_2 (ec99905_10578_1_70 e) (ec99905_10578_1_252 e) (ec99905_10578_1_310 e))) (ec99905_10578_1_307 e (nat_lit 1) (ec99905_10578_1_217 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_10578_1_460 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_10578_1_217 e) (ec99905_10578_1_70 e) Bool.false (nat_lit 200) (nat_lit 0) (ec99905_10578_1_242 e)))))))

private theorem ec99905_10578_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_494) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_494 Bool.false (nat_lit 2457599) (ec99905_10578_1_781 e ec_h0)

private theorem ec99905_10578_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10578_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10578_1_52 ec99905_10578_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_344 ec99905_10578_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_688 e (ec99905_10578_1_733 e)

private theorem ec99905_10578_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_344 ec99905_10578_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_783 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_10578_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_493) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_569 e ec99905_10578_1_493 Bool.false (nat_lit 2457599) (ec99905_10578_1_784 e)

private theorem ec99905_10578_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_453 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_495 ec99905_10578_1_453) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_495 ec99905_10578_1_453 Bool.false Bool.false (ec99905_10578_1_785 e)

private theorem ec99905_10578_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_457 ec99905_10578_1_481) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_742 e (ec99905_10578_1_711 e)

private theorem ec99905_10578_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_485 ec99905_10578_1_527) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_675 e (ec99905_10578_1_767 e)

private theorem ec99905_10578_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_340 ec99905_10578_1_448) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_710 e (ec99905_10578_1_770 e)

private theorem ec99905_10578_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_472 ec99905_10578_1_524) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_723 e (ec99905_10578_1_774 e)

private theorem ec99905_10578_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_543 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_540 ec99905_10578_1_543) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_540 ec99905_10578_1_543 Bool.false Bool.false (ec99905_10578_1_790 e)

private theorem ec99905_10578_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_465 ec99905_10578_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_753 e ec_h0 (ec99905_10578_1_764 e ec_h0)

private theorem ec99905_10578_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_495 ec99905_10578_1_453) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_786 e (ec99905_10578_1_766 e)

private theorem ec99905_10578_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_506 ec99905_10578_1_523) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_765 e (ec99905_10578_1_787 e)

private theorem ec99905_10578_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_502 ec99905_10578_1_497) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_778 e ec_h0 (ec99905_10578_1_782 e ec_h0)

private theorem ec99905_10578_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_508 ec99905_10578_1_482) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_748 e (ec99905_10578_1_789 e)

private theorem ec99905_10578_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_534 ec99905_10578_1_542) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_534 ec99905_10578_1_542 Bool.true Bool.false (ec99905_10578_1_796 e)

private theorem ec99905_10578_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_468 ec99905_10578_1_525) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_740 e (ec99905_10578_1_793 e)

private theorem ec99905_10578_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_473 ec99905_10578_1_535) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_726 e ec_h0 (ec99905_10578_1_795 e ec_h0)

private theorem ec99905_10578_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_539 ec99905_10578_1_546) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_539 ec99905_10578_1_546 Bool.false Bool.false (ec99905_10578_1_798 e)

private theorem ec99905_10578_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_534 ec99905_10578_1_542) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_797 e (ec99905_10578_1_788 e)

private theorem ec99905_10578_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_556 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_554 ec99905_10578_1_556) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_554 ec99905_10578_1_556 Bool.true Bool.false (ec99905_10578_1_801 e)

private theorem ec99905_10578_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_540 ec99905_10578_1_543) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_791 e (ec99905_10578_1_794 e)

private theorem ec99905_10578_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_539 ec99905_10578_1_546) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_800 e (ec99905_10578_1_799 e ec_h0)

private theorem ec99905_10578_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_576 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_558 ec99905_10578_1_576) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_572 e ec99905_10578_1_558 ec99905_10578_1_576 Bool.false Bool.true (ec99905_10578_1_804 e ec_h0)

private theorem ec99905_10578_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_554 ec99905_10578_1_556) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_802 e (ec99905_10578_1_803 e)

private theorem ec99905_10578_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_581 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_580 ec99905_10578_1_581) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_572 e ec99905_10578_1_580 ec99905_10578_1_581 Bool.true Bool.true (ec99905_10578_1_806 e)

private theorem ec99905_10578_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_10578_1_373 e) (ec99905_10578_1_283 e)) → @LT.lt Real Real.instLT (ec99905_10578_1_283 e) (ec99905_10578_1_373 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_10578_1_373 e) (ec99905_10578_1_283 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_10578_1_373 e) (ec99905_10578_1_283 e) h

private theorem ec99905_10578_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10578_1_373 e) (ec99905_10578_1_283 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10578_1_373 e) (ec99905_10578_1_283 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (Nat.add ec99905_10578_1_580 ec99905_10578_1_581) (ec99905_10578_1_807 e (ec99905_10578_1_805 e ec_h0 (ec99905_10578_1_572 e ec99905_10578_1_548 ec99905_10578_1_550 Bool.true Bool.true (ec99905_10578_1_779 e ec_h0 (ec99905_10578_1_757 e ec_h0 (ec99905_10578_1_569 e ec99905_10578_1_474 Bool.true (nat_lit 2457599) (ec99905_10578_1_712 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_10578_1_283 e) (ec99905_10578_1_373 e) (ec99905_10578_1_808 e h) (ec99905_10578_1_451 e ec_h0)))))) (ec99905_10578_1_572 e ec99905_10578_1_518 ec99905_10578_1_531 Bool.false Bool.true (ec99905_10578_1_569 e ec99905_10578_1_517 Bool.false (nat_lit 2457599) (ec99905_10578_1_699 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10578_1_268 e) (ec99905_10578_1_256 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_373 e) (ec99905_10578_1_381 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_283 e) (ec99905_10578_1_373 e) ((ec99905_10578_1_276 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_230 e) (ec99905_10578_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10578_1_8 e)).1) (ec99905_10578_1_808 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_10578_1_373 e) (ec99905_10578_1_381 e) (ec99905_10578_1_342 e)))))) (ec99905_10578_1_792 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma degree_cost :
    ((e.recipe.length * e.deg : ℕ) : ℝ) ≤ exp ((e.s:ℝ)^3) * e.k := by
  rw [recipe_length]
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_10578_1_373 e) (ec99905_10578_1_283 e)) (ec99905_10578_1_809 e ec_h0)))

private theorem ec99905_11045_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_11045_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec99905_11045_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_11045_1_13 e)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_11045_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec99905_11045_1_13 e))) (And (@LT.lt Real Real.instLT (ec99905_11045_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec99905_11045_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_11045_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec99905_11045_1_13 e))) (@LE.le Real Real.instLE (ec99905_11045_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec99905_11045_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec99905_11045_1_13 e)

private theorem ec99905_11045_1_48 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_11045_1_44)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_11045_1_44)) ec99905_11045_1_44) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_11045_1_44

private theorem ec99905_11045_1_50 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_11045_1_44) :=
  ec99905_11045_1_48.1

private theorem ec99905_11045_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_35 (ec99905_11045_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)

private theorem ec99905_11045_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_11045_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)

private theorem ec99905_11045_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_11045_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)

private theorem ec99905_11045_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 840) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)

private theorem ec99905_11045_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_11045_1_141 e)

private theorem ec99905_11045_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_141 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_11045_1_141 e)

private theorem ec99905_11045_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_141 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_11045_1_141 e)

private theorem ec99905_11045_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_11045_1_141 e)

private theorem ec99905_11045_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_11045_1_141 e)

private theorem ec99905_11045_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)

private theorem ec99905_11045_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_11045_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)

private theorem ec99905_11045_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_54 (ec99905_11045_1_153 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)

private theorem ec99905_11045_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_11045_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e)

private theorem ec99905_11045_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_11045_1_155 e)

private theorem ec99905_11045_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_11045_1_155 e)

private theorem ec99905_11045_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_11045_1_155 e)

private theorem ec99905_11045_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_11045_1_155 e)

private theorem ec99905_11045_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_11045_1_155 e)

private theorem ec99905_11045_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_32 (ec99905_11045_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_140 e ec99905_11045_1_32 (ec99905_11045_1_78 e) (ec99905_11045_1_131 e) (ec99905_11045_1_137 e)

private theorem ec99905_11045_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_29 (ec99905_11045_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_140 e ec99905_11045_1_29 ec99905_11045_1_44 (ec99905_11045_1_128 e) (ec99905_11045_1_165 e)

private theorem ec99905_11045_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_45 (ec99905_11045_1_152 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_45 (ec99905_11045_1_99 e) (ec99905_11045_1_152 e) (ec99905_11045_1_158 e)

private theorem ec99905_11045_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_26 (ec99905_11045_1_119 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_140 e ec99905_11045_1_26 ec99905_11045_1_58 (ec99905_11045_1_119 e) (ec99905_11045_1_166 e)

private theorem ec99905_11045_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_17 (ec99905_11045_1_111 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_140 e ec99905_11045_1_17 (ec99905_11045_1_31 e) (ec99905_11045_1_111 e) (ec99905_11045_1_168 e)

private theorem ec99905_11045_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e)) (ec99905_11045_1_20 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_11045_1_35 ec99905_11045_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_138 e ec99905_11045_1_8 (ec99905_11045_1_20 e) (ec99905_11045_1_97 e) (ec99905_11045_1_169 e)

private theorem ec99905_11045_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_8 (ec99905_11045_1_97 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_140 e ec99905_11045_1_8 (ec99905_11045_1_20 e) (ec99905_11045_1_97 e) (ec99905_11045_1_169 e)

private theorem ec99905_11045_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_41 (ec99905_11045_1_151 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_41 (ec99905_11045_1_59 e) (ec99905_11045_1_151 e) (ec99905_11045_1_167 e)

private theorem ec99905_11045_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) ec99905_11045_1_5 (ec99905_11045_1_83 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_140 e ec99905_11045_1_5 ec99905_11045_1_14 (ec99905_11045_1_83 e) (ec99905_11045_1_171 e)

private theorem ec99905_11045_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_37 (ec99905_11045_1_150 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_37 (ec99905_11045_1_72 e) (ec99905_11045_1_150 e) (ec99905_11045_1_172 e)

private theorem ec99905_11045_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_33 (ec99905_11045_1_147 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_33 (ec99905_11045_1_19 e) (ec99905_11045_1_147 e) (ec99905_11045_1_174 e)

private theorem ec99905_11045_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_30 (ec99905_11045_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_30 (ec99905_11045_1_117 e) (ec99905_11045_1_130 e) (ec99905_11045_1_175 e)

private theorem ec99905_11045_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_24 (ec99905_11045_1_114 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_24 (ec99905_11045_1_98 e) (ec99905_11045_1_114 e) (ec99905_11045_1_176 e)

private theorem ec99905_11045_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_15 (ec99905_11045_1_103 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_15 ec99905_11045_1_18 (ec99905_11045_1_103 e) (ec99905_11045_1_177 e)

private theorem ec99905_11045_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_12 (ec99905_11045_1_69 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_12 ec99905_11045_1_36 (ec99905_11045_1_69 e) (ec99905_11045_1_178 e)

private theorem ec99905_11045_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) ec99905_11045_1_6 ec99905_11045_1_28 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_156 e ec99905_11045_1_6 (ec99905_11045_1_23 e) ec99905_11045_1_28 (ec99905_11045_1_179 e)

private theorem ec99905_11045_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_11045_1_99 e) (ec99905_11045_1_22 e ec99905_11045_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_95 ec99905_11045_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_164 e (ec99905_11045_1_99 e) (ec99905_11045_1_22 e ec99905_11045_1_40) ec99905_11045_1_95 ec99905_11045_1_113 (ec99905_11045_1_159 e ec99905_11045_1_45 (ec99905_11045_1_99 e) (ec99905_11045_1_152 e) (ec99905_11045_1_158 e)) (ec99905_11045_1_162 e (ec99905_11045_1_19 e) ec99905_11045_1_40 ec99905_11045_1_89 ec99905_11045_1_76 (ec99905_11045_1_157 e ec99905_11045_1_33 (ec99905_11045_1_19 e) (ec99905_11045_1_147 e) (ec99905_11045_1_174 e)) (ec99905_11045_1_159 e ec99905_11045_1_12 ec99905_11045_1_36 (ec99905_11045_1_69 e) (ec99905_11045_1_178 e)))

private theorem ec99905_11045_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_95 ec99905_11045_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_181 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec99905_11045_1_34 e) ec99905_11045_1_36)

private theorem ec99905_11045_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) ec99905_11045_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_126 ec99905_11045_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_163 e ec99905_11045_1_126 ec99905_11045_1_120 Bool.false Bool.false (ec99905_11045_1_182 e)

private theorem ec99905_11045_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_18 ec99905_11045_1_14)) (Nat.add ec99905_11045_1_81 ec99905_11045_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_161 e ec99905_11045_1_18 ec99905_11045_1_14 ec99905_11045_1_81 ec99905_11045_1_61 (ec99905_11045_1_159 e ec99905_11045_1_15 ec99905_11045_1_18 (ec99905_11045_1_103 e) (ec99905_11045_1_177 e)) (ec99905_11045_1_159 e (nat_lit 1) ec99905_11045_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec99905_11045_1_180 e))

private theorem ec99905_11045_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_11045_1_98 e) (ec99905_11045_1_22 e (ec99905_11045_1_74 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_116 ec99905_11045_1_84) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_160 e (ec99905_11045_1_22 e (ec99905_11045_1_74 e)) (ec99905_11045_1_98 e) ec99905_11045_1_116 ec99905_11045_1_84 (ec99905_11045_1_161 e (ec99905_11045_1_19 e) (ec99905_11045_1_74 e) ec99905_11045_1_90 ec99905_11045_1_91 (ec99905_11045_1_159 e ec99905_11045_1_33 (ec99905_11045_1_19 e) (ec99905_11045_1_147 e) (ec99905_11045_1_174 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_11045_1_155 e) (ec99905_11045_1_72 e) ec99905_11045_1_91 (ec99905_11045_1_157 e ec99905_11045_1_37 (ec99905_11045_1_72 e) (ec99905_11045_1_150 e) (ec99905_11045_1_172 e)))) (ec99905_11045_1_157 e ec99905_11045_1_24 (ec99905_11045_1_98 e) (ec99905_11045_1_114 e) (ec99905_11045_1_176 e))

private theorem ec99905_11045_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_116 ec99905_11045_1_84) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_185 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec99905_11045_1_19 e) (ec99905_11045_1_72 e))

private theorem ec99905_11045_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) ec99905_11045_1_36 ec99905_11045_1_73 → @Eq Real ec99905_11045_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_18 ec99905_11045_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_108 ec99905_11045_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_160 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_18 ec99905_11045_1_14) ec99905_11045_1_36 ec99905_11045_1_108 ec99905_11045_1_73 (ec99905_11045_1_184 e)

private theorem ec99905_11045_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_11045_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_14 (ec99905_11045_1_27 e)) (Nat.add ec99905_11045_1_60 ec99905_11045_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_162 e ec99905_11045_1_14 (ec99905_11045_1_27 e) ec99905_11045_1_60 ec99905_11045_1_71 (ec99905_11045_1_157 e (nat_lit 1) ec99905_11045_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec99905_11045_1_180 e)) (ec99905_11045_1_159 e ec99905_11045_1_6 (ec99905_11045_1_23 e) ec99905_11045_1_28 (ec99905_11045_1_179 e))

private theorem ec99905_11045_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) (Nat.add ec99905_11045_1_118 ec99905_11045_1_127) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_11045_1_145 e ec99905_11045_1_118 ec99905_11045_1_127 Bool.true Bool.false (ec99905_11045_1_145 e ec99905_11045_1_106 ec99905_11045_1_66 Bool.false Bool.true (ec99905_11045_1_142 e ec99905_11045_1_101 Bool.false (nat_lit 1) (ec99905_11045_1_144 e ec99905_11045_1_58 (ec99905_11045_1_20 e) ec99905_11045_1_68 ec99905_11045_1_53 (ec99905_11045_1_139 e ec99905_11045_1_26 ec99905_11045_1_58 (ec99905_11045_1_119 e) (ec99905_11045_1_166 e)) (ec99905_11045_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_11045_1_49 (ec99905_11045_1_13 e) (ec99905_11045_1_3 e ec_h0) ec99905_11045_1_50))) (ec99905_11045_1_142 e ec99905_11045_1_52 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_11045_1_141 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_11045_1_14 (nat_lit 0) ec99905_11045_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_11045_1_141 e)) (ec99905_11045_1_138 e ec99905_11045_1_5 ec99905_11045_1_14 (ec99905_11045_1_83 e) (ec99905_11045_1_171 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_11045_1_145 e ec99905_11045_1_112 ec99905_11045_1_107 Bool.false Bool.false (ec99905_11045_1_142 e ec99905_11045_1_109 Bool.false (nat_lit 1) (ec99905_11045_1_143 e ec99905_11045_1_44 ec99905_11045_1_58 ec99905_11045_1_75 ec99905_11045_1_67 (ec99905_11045_1_139 e ec99905_11045_1_29 ec99905_11045_1_44 (ec99905_11045_1_128 e) (ec99905_11045_1_165 e)) (ec99905_11045_1_138 e ec99905_11045_1_26 ec99905_11045_1_58 (ec99905_11045_1_119 e) (ec99905_11045_1_166 e)) ec99905_11045_1_48.2)) (ec99905_11045_1_142 e ec99905_11045_1_104 Bool.false (nat_lit 1) (ec99905_11045_1_143 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_11045_1_14) ec99905_11045_1_44 ec99905_11045_1_55 ec99905_11045_1_77 (ec99905_11045_1_146 e ec99905_11045_1_14 ec99905_11045_1_47 (nat_lit 100) (ec99905_11045_1_139 e ec99905_11045_1_5 ec99905_11045_1_14 (ec99905_11045_1_83 e) (ec99905_11045_1_171 e))) (ec99905_11045_1_138 e ec99905_11045_1_29 ec99905_11045_1_44 (ec99905_11045_1_128 e) (ec99905_11045_1_165 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_11045_1_44 ec99905_11045_1_14 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))

private theorem ec99905_11045_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) ec99905_11045_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_141 e) (Nat.add ec99905_11045_1_134 ec99905_11045_1_136) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_11045_1_145 e ec99905_11045_1_134 ec99905_11045_1_136 Bool.true Bool.false (ec99905_11045_1_189 e ec_h0)

private theorem ec99905_11045_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_11045_1_59 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_14 (ec99905_11045_1_27 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_92 ec99905_11045_1_105) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_164 e (ec99905_11045_1_59 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_14 (ec99905_11045_1_27 e)) ec99905_11045_1_92 ec99905_11045_1_105 (ec99905_11045_1_159 e ec99905_11045_1_41 (ec99905_11045_1_59 e) (ec99905_11045_1_151 e) (ec99905_11045_1_167 e)) (ec99905_11045_1_188 e)

private theorem ec99905_11045_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_92 ec99905_11045_1_105) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_191 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule ec99905_11045_1_14 (ec99905_11045_1_23 e))

private theorem ec99905_11045_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_11045_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_11045_1_18 ec99905_11045_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_108 ec99905_11045_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_187 e (ec99905_11045_1_157 e ec99905_11045_1_12 ec99905_11045_1_36 (ec99905_11045_1_69 e) (ec99905_11045_1_178 e))

private theorem ec99905_11045_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_108 ec99905_11045_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_193 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_succ ec99905_11045_1_10)

private theorem ec99905_11045_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_129 ec99905_11045_1_122) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_163 e ec99905_11045_1_129 ec99905_11045_1_122 Bool.false Bool.false (ec99905_11045_1_164 e (ec99905_11045_1_117 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_11045_1_59 e) (ec99905_11045_1_99 e)) ec99905_11045_1_88 ec99905_11045_1_121 (ec99905_11045_1_159 e ec99905_11045_1_30 (ec99905_11045_1_117 e) (ec99905_11045_1_130 e) (ec99905_11045_1_175 e)) (ec99905_11045_1_162 e (ec99905_11045_1_59 e) (ec99905_11045_1_99 e) ec99905_11045_1_93 ec99905_11045_1_94 (ec99905_11045_1_157 e ec99905_11045_1_41 (ec99905_11045_1_59 e) (ec99905_11045_1_151 e) (ec99905_11045_1_167 e)) (ec99905_11045_1_157 e ec99905_11045_1_45 (ec99905_11045_1_99 e) (ec99905_11045_1_152 e) (ec99905_11045_1_158 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_11045_1_59 e) (ec99905_11045_1_99 e))) (ec99905_11045_1_192 e)

private theorem ec99905_11045_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) ec99905_11045_1_135 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_149 ec99905_11045_1_135) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_163 e ec99905_11045_1_149 ec99905_11045_1_135 Bool.false Bool.false (ec99905_11045_1_195 e)

private theorem ec99905_11045_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_126 ec99905_11045_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_183 e (ec99905_11045_1_194 e)

private theorem ec99905_11045_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_11045_1_155 e) (Nat.add ec99905_11045_1_149 ec99905_11045_1_135) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_11045_1_196 e (ec99905_11045_1_197 e)

private theorem ec99905_11045_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_11045_1_117 e) (ec99905_11045_1_98 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_11045_1_117 e) (ec99905_11045_1_98 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 840) ec99905_11045_1_35 (ec99905_11045_1_133 e) (Nat.add ec99905_11045_1_134 ec99905_11045_1_136) (ec99905_11045_1_190 e ec_h0 (ec99905_11045_1_145 e ec99905_11045_1_123 ec99905_11045_1_124 Bool.false Bool.false (ec99905_11045_1_145 e ec99905_11045_1_102 ec99905_11045_1_96 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_11045_1_141 e) (ec99905_11045_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_11045_1_70 e)) ec99905_11045_1_80 ec99905_11045_1_43 (ec99905_11045_1_139 e ec99905_11045_1_32 (ec99905_11045_1_78 e) (ec99905_11045_1_131 e) (ec99905_11045_1_137 e)) (ec99905_11045_1_139 e (nat_lit 1) (ec99905_11045_1_70 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 840)) (ec99905_11045_1_173 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec99905_11045_1_63 e)).1) (ec99905_11045_1_143 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_11045_1_20 e)) (ec99905_11045_1_70 e) ec99905_11045_1_62 ec99905_11045_1_42 (ec99905_11045_1_146 e (ec99905_11045_1_20 e) ec99905_11045_1_51 (nat_lit 3) (ec99905_11045_1_139 e ec99905_11045_1_8 (ec99905_11045_1_20 e) (ec99905_11045_1_97 e) (ec99905_11045_1_169 e))) (ec99905_11045_1_138 e (nat_lit 1) (ec99905_11045_1_70 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 840)) (ec99905_11045_1_173 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_11045_1_13 e) ec99905_11045_1_9 ((by decide +kernel))).2.2.1)) (ec99905_11045_1_145 e ec99905_11045_1_100 ec99905_11045_1_110 Bool.false Bool.false (ec99905_11045_1_143 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_11045_1_20 e)) (ec99905_11045_1_31 e) ec99905_11045_1_53 ec99905_11045_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_11045_1_141 e) (ec99905_11045_1_20 e) ec99905_11045_1_53 (ec99905_11045_1_170 e)) (ec99905_11045_1_138 e ec99905_11045_1_17 (ec99905_11045_1_31 e) (ec99905_11045_1_111 e) (ec99905_11045_1_168 e)) (ec99905_11045_1_21 e).1) (ec99905_11045_1_144 e (ec99905_11045_1_31 e) (ec99905_11045_1_78 e) ec99905_11045_1_64 ec99905_11045_1_82 (ec99905_11045_1_139 e ec99905_11045_1_17 (ec99905_11045_1_31 e) (ec99905_11045_1_111 e) (ec99905_11045_1_168 e)) (ec99905_11045_1_138 e ec99905_11045_1_32 (ec99905_11045_1_78 e) (ec99905_11045_1_131 e) (ec99905_11045_1_137 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec99905_11045_1_23 e) (ec99905_11045_1_72 e) ((ec99905_11045_1_21 e).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_11045_1_49 (ec99905_11045_1_13 e) ec99905_11045_1_50 (ec99905_11045_1_3 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40) ec99905_11045_1_54 (ec99905_11045_1_153 e) (Nat.add ec99905_11045_1_148 ec99905_11045_1_154) (ec99905_11045_1_23 e) (ec99905_11045_1_72 e) (ec99905_11045_1_56 ec99905_11045_1_6) (ec99905_11045_1_57 ec99905_11045_1_37) (ec99905_11045_1_157 e ec99905_11045_1_6 (ec99905_11045_1_23 e) ec99905_11045_1_28 (ec99905_11045_1_179 e)) (ec99905_11045_1_159 e ec99905_11045_1_37 (ec99905_11045_1_72 e) (ec99905_11045_1_150 e) (ec99905_11045_1_172 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_11045_1_163 e ec99905_11045_1_148 ec99905_11045_1_154 Bool.true Bool.false (ec99905_11045_1_163 e ec99905_11045_1_85 ec99905_11045_1_132 Bool.false Bool.true (ec99905_11045_1_160 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_11045_1_18 (nat_lit 0) ec99905_11045_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_11045_1_155 e)) (ec99905_11045_1_157 e ec99905_11045_1_15 ec99905_11045_1_18 (ec99905_11045_1_103 e) (ec99905_11045_1_177 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_11045_1_18 ec99905_11045_1_14 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_11045_1_10))) (ec99905_11045_1_163 e ec99905_11045_1_115 ec99905_11045_1_125 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_11045_1_155 e) (ec99905_11045_1_98 e) (ec99905_11045_1_117 e) ec99905_11045_1_86 ec99905_11045_1_87 (ec99905_11045_1_159 e ec99905_11045_1_24 (ec99905_11045_1_98 e) (ec99905_11045_1_114 e) (ec99905_11045_1_176 e)) (ec99905_11045_1_157 e ec99905_11045_1_30 (ec99905_11045_1_117 e) (ec99905_11045_1_130 e) (ec99905_11045_1_175 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_11045_1_117 e) (ec99905_11045_1_98 e) h)) (ec99905_11045_1_186 e))) (ec99905_11045_1_198 e)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma plane_cost :
    e.planeCount * (e.k:ℝ)^(Fintype.card e.B - 1) ≤
      exp (((Fintype.card e.B : ℝ) - ((e.s:ℝ)^3)⁻¹) * log e.k) := by
  have hk : 0 < (e.k:ℝ) := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.kScale e ec_h0).2))) ((by decide +kernel))))
  have hk' : 0 ≤ log e.k := Real.log_natCast_nonneg _
  rw [Config.planeCount, ← Real.rpow_natCast, ← Real.rpow_add hk,
    Real.rpow_def_of_pos hk, mul_comm (log _), Nat.cast_sub e.valid.b_pos]
  gcongr
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_11045_1_117 e) (ec99905_11045_1_98 e)) (ec99905_11045_1_199 e ec_h0)))

/-- Exact localized down criterion. -/
lemma down_terminal {e : Layout} [Big e] (G : Strategy e.setup)
    {w : e.WorldData} {f : Net w e.frameBound} {m : e.Machine ℂ}
    (hm : f.Local m)
    (l : Lifts m e.frameBound)
    {g : e.B → ℂ} (hg : g ≠ 0) {vals : Finset ℂ}
    (hv : (vals.card : ℝ) ≤ e.planeCount)
    (hc : ∀ i, g ⬝ᵥ l.point (w.P false) i ∈ vals)
    {t r} (ht : t ≤ 1) (hr : r ≤ e.setup.budget) :
    Down G t r m.full := by
  obtain ⟨_,hd,hsize,h⟩ := f.flat_expands l hm
  obtain ⟨_,h',hd',he⟩ := expands_rectified h hd
  refine Down.unwear (g := f.flat false) (g' := f.flat false) ?_
  exact G.terminal_of_expands h' e.format_sector (e.format_Y e.edge_le_deg)
    (e.format_Y le_rfl) hd' e.degree_cost
    (by rw [he,hsize]; exact e.alphabet_cost)
    (Compiler.Samples.covered_of_hyperplanes g hg vals hv (fun s => hc s.1.tag))
    (Nat.sub_le ..) e.plane_cost ht hr

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

private theorem ec48820_2358_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h2

private theorem ec48820_2358_1_16 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_2358_1_6 e ec_h2).2

private theorem ec48820_2358_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_2358_1_6 e ec_h2).1

private theorem ec48820_2358_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_2358_1_2 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48820_2358_1_2 e)

private theorem ec48820_2358_1_19 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_2358_1_16 e ec_h2).1

private theorem ec48820_2358_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec48820_2358_1_2 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_2 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48820_2358_1_2 e)

private theorem ec48820_2358_1_25 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec48820_2358_1_32 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec48820_2358_1_25 (nat_lit 64)

private theorem ec48820_2358_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_2358_1_34 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48820_2358_1_34 e)

private theorem ec48820_2358_1_63 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec48820_2358_1_50 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec48820_2358_1_50 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48820_2358_1_50

private theorem ec48820_2358_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LT.lt Real Real.instLT (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LE.le Real Real.instLE (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LE.le Real Real.instLE (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LE.le Real Real.instLE (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_34 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_34 e) (ec48820_2358_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_34 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48820_2358_1_34 e) (ec48820_2358_1_2 e)

private theorem ec48820_2358_1_91 :
    @LE.le Real Real.instLE ec48820_2358_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec48820_2358_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec48820_2358_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_2358_1_2 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_35 (ec48820_2358_1_2 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec48820_2358_1_16 e ec_h2).2

private theorem ec48820_2358_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_2358_1_34 e) ec48820_2358_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_2358_1_34 e) ec48820_2358_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_2358_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_34 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_34 e) → @LE.le Real Real.instLE (ec48820_2358_1_34 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_2358_1_34 e) ec48820_2358_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec48820_2358_1_34 e) ec48820_2358_1_30 ((by decide +kernel))).2

private theorem ec48820_2358_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_2358_1_31 e) ec48820_2358_1_29)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_2358_1_31 e) ec48820_2358_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_2358_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_31 e) → @LE.le Real Real.instLE (ec48820_2358_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_2358_1_31 e) ec48820_2358_1_29) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec48820_2358_1_31 e) ec48820_2358_1_29 ((by decide +kernel))).2

private theorem ec48820_2358_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_116 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec48820_2358_1_116 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48820_2358_1_116 e)

private theorem ec48820_2358_1_141 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_2358_1_135)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_2358_1_135)) ec48820_2358_1_135) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec48820_2358_1_135

private theorem ec48820_2358_1_144 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_2358_1_135) :=
  ec48820_2358_1_141.1

private theorem ec48820_2358_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_2358_1_154 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48820_2358_1_154 e))) (ec48820_2358_1_154 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48820_2358_1_154 e)

private theorem ec48820_2358_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_2358_1_154 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_2358_1_165 e).1

private theorem ec48820_2358_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_153 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_153 e) → @LT.lt Real Real.instLT (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_2358_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_2358_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_153 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_153 e) → @LE.le Real Real.instLE (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_2358_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_2358_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_153 e) → @LE.le Real Real.instLE (ec48820_2358_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_2358_1_2 e) → @LE.le Real Real.instLE (ec48820_2358_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_2358_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)

private theorem ec48820_2358_1_236 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227

private theorem ec48820_2358_1_237 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227 ec48820_2358_1_23 ec48820_2358_1_227 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227

private theorem ec48820_2358_1_238 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227

private theorem ec48820_2358_1_240 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48820_2358_1_239

private theorem ec48820_2358_1_241 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_239 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48820_2358_1_239

private theorem ec48820_2358_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_2358_1_34 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_2358_1_164 e) (ec48820_2358_1_34 e) (ec48820_2358_1_166 e) (ec48820_2358_1_19 e ec_h2)

private theorem ec48820_2358_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e)

private theorem ec48820_2358_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) ec48820_2358_1_40 (ec48820_2358_1_256 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e)

private theorem ec48820_2358_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_40 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e)

private theorem ec48820_2358_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_40 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e)

private theorem ec48820_2358_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_267 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_267 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_2358_1_267 e)

private theorem ec48820_2358_1_289 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284

private theorem ec48820_2358_1_290 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 ec48820_2358_1_64 ec48820_2358_1_284 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284

private theorem ec48820_2358_1_291 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284

private theorem ec48820_2358_1_292 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284

private theorem ec48820_2358_1_293 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48820_2358_1_288

private theorem ec48820_2358_1_294 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48820_2358_1_288

private theorem ec48820_2358_1_295 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48820_2358_1_288

private theorem ec48820_2358_1_296 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48820_2358_1_288

private theorem ec48820_2358_1_297 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_2358_1_288 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48820_2358_1_288

private theorem ec48820_2358_1_298 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_2358_1_288 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48820_2358_1_288

private theorem ec48820_2358_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)

private theorem ec48820_2358_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) ec48820_2358_1_68 (ec48820_2358_1_286 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)

private theorem ec48820_2358_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)

private theorem ec48820_2358_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)

private theorem ec48820_2358_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_2358_1_300 e)

private theorem ec48820_2358_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_2358_1_300 e)

private theorem ec48820_2358_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_2358_1_300 e)

private theorem ec48820_2358_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_2358_1_300 e)

private theorem ec48820_2358_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_2358_1_300 e)

private theorem ec48820_2358_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_300 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_300 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_2358_1_300 e)

private theorem ec48820_2358_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_2358_1_153 e) (ec48820_2358_1_2 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_2358_1_189 e).1 ((ec48820_2358_1_121 e).1 (ec48820_2358_1_261 e ec_h2)) (ec48820_2358_1_118 e ec_h2)

private theorem ec48820_2358_1_322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227 ec48820_2358_1_12 ec48820_2358_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227 ec48820_2358_1_12 ec48820_2358_1_147 ec48820_2358_1_76 ec48820_2358_1_237

private theorem ec48820_2358_1_330 :
    @LE.le Real Real.instLE ec48820_2358_1_50 ec48820_2358_1_150 :=
  ec48820_2358_1_63 ec48820_2358_1_135 ec48820_2358_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48820_2358_1_135 ec48820_2358_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48820_2358_1_135 ec48820_2358_1_35 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48820_2358_1_150 ec48820_2358_1_135 ec48820_2358_1_141.2)

private theorem ec48820_2358_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) ec48820_2358_1_24 (ec48820_2358_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_263 e ec48820_2358_1_24 (ec48820_2358_1_48 e) (ec48820_2358_1_233 e) (ec48820_2358_1_264 e)

private theorem ec48820_2358_1_344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 ec48820_2358_1_37 ec48820_2358_1_249 :=
  ec48820_2358_1_291 ec48820_2358_1_37 ec48820_2358_1_150 ec48820_2358_1_249 ec48820_2358_1_290

private theorem ec48820_2358_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) ec48820_2358_1_41 ec48820_2358_1_250 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_305 e ec48820_2358_1_41 (ec48820_2358_1_171 e) ec48820_2358_1_250 (ec48820_2358_1_304 e)

private theorem ec48820_2358_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) ec48820_2358_1_5 ec48820_2358_1_88 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_263 e ec48820_2358_1_5 (ec48820_2358_1_171 e) ec48820_2358_1_88 (ec48820_2358_1_333 e)

private theorem ec48820_2358_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_139 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)

private theorem ec48820_2358_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_139 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)

private theorem ec48820_2358_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)

private theorem ec48820_2358_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_139 (ec48820_2358_1_343 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)

private theorem ec48820_2358_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_349 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_2358_1_349 e)

private theorem ec48820_2358_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1401952549601925923024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1401952549601925923024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_148 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)

private theorem ec48820_2358_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1401952549601925923024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1401952549601925923024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)

private theorem ec48820_2358_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1401952549601925923024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1401952549601925923024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_148 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)

private theorem ec48820_2358_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_148 (ec48820_2358_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)

private theorem ec48820_2358_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_2358_1_366 e)

private theorem ec48820_2358_1_376 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 ec48820_2358_1_28 ec48820_2358_1_163 :=
  ec48820_2358_1_291 ec48820_2358_1_28 ec48820_2358_1_147 ec48820_2358_1_163 ec48820_2358_1_344

private theorem ec48820_2358_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) ec48820_2358_1_27 ec48820_2358_1_162 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_305 e ec48820_2358_1_27 ec48820_2358_1_147 ec48820_2358_1_162 (ec48820_2358_1_345 e)

private theorem ec48820_2358_1_378 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 ec48820_2358_1_3 ec48820_2358_1_82 :=
  ec48820_2358_1_291 ec48820_2358_1_3 ec48820_2358_1_54 ec48820_2358_1_82 ec48820_2358_1_376

private theorem ec48820_2358_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) ec48820_2358_1_15 ec48820_2358_1_84 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_305 e ec48820_2358_1_15 ec48820_2358_1_54 ec48820_2358_1_84 (ec48820_2358_1_377 e)

private theorem ec48820_2358_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284) ec48820_2358_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_64 (nat_lit 1)) :=
  ec48820_2358_1_292 (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec48820_2358_1_378

private theorem ec48820_2358_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e)) ec48820_2358_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_68 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_301 e (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec48820_2358_1_379 e)

private theorem ec48820_2358_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_129 (ec48820_2358_1_339 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_129 (ec48820_2358_1_133 e) (ec48820_2358_1_339 e) (ec48820_2358_1_351 e)

private theorem ec48820_2358_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_137 (ec48820_2358_1_341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_137 (ec48820_2358_1_234 e) (ec48820_2358_1_341 e) (ec48820_2358_1_365 e)

private theorem ec48820_2358_1_384 :
    @LT.lt Real Real.instLT ec48820_2358_1_158 ec48820_2358_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227 (Nat.add ec48820_2358_1_78 ec48820_2358_1_66) ec48820_2358_1_158 ec48820_2358_1_51 (Nat.mul (nat_lit 10) ec48820_2358_1_59) (Nat.mul (nat_lit 7) ec48820_2358_1_46) (ec48820_2358_1_241 ec48820_2358_1_147 ec48820_2358_1_59 (nat_lit 10) (ec48820_2358_1_236 ec48820_2358_1_12 ec48820_2358_1_147 ec48820_2358_1_76 ec48820_2358_1_237)) (ec48820_2358_1_240 ec48820_2358_1_35 ec48820_2358_1_46 (nat_lit 7) (ec48820_2358_1_238 (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_2358_1_322)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48820_2358_1_239 ec48820_2358_1_152 ec48820_2358_1_47 ec48820_2358_1_78 ec48820_2358_1_66 (ec48820_2358_1_240 ec48820_2358_1_147 ec48820_2358_1_60 (nat_lit 100) (ec48820_2358_1_238 ec48820_2358_1_12 ec48820_2358_1_147 ec48820_2358_1_76 ec48820_2358_1_237)) (ec48820_2358_1_241 ec48820_2358_1_35 ec48820_2358_1_43 (nat_lit 70) (ec48820_2358_1_236 (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_2358_1_322)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec48820_2358_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_108 (ec48820_2358_1_337 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_108 (ec48820_2358_1_49 e) (ec48820_2358_1_337 e) (ec48820_2358_1_382 e)

private theorem ec48820_2358_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)) (ec48820_2358_1_49 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_139 ec48820_2358_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_348 e ec48820_2358_1_108 (ec48820_2358_1_49 e) (ec48820_2358_1_337 e) (ec48820_2358_1_382 e)

private theorem ec48820_2358_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_126 (ec48820_2358_1_336 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_126 (ec48820_2358_1_210 e) (ec48820_2358_1_336 e) (ec48820_2358_1_383 e)

private theorem ec48820_2358_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_105 (ec48820_2358_1_334 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_105 (ec48820_2358_1_22 e) (ec48820_2358_1_334 e) (ec48820_2358_1_385 e)

private theorem ec48820_2358_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_109 (ec48820_2358_1_331 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_109 (ec48820_2358_1_74 e) (ec48820_2358_1_331 e) (ec48820_2358_1_387 e)

private theorem ec48820_2358_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_80 (ec48820_2358_1_328 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_80 (ec48820_2358_1_173 e) (ec48820_2358_1_328 e) (ec48820_2358_1_388 e)

private theorem ec48820_2358_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_94 (ec48820_2358_1_327 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_94 (ec48820_2358_1_119 e) (ec48820_2358_1_327 e) (ec48820_2358_1_389 e)

private theorem ec48820_2358_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)) (ec48820_2358_1_119 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_148 ec48820_2358_1_94) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_362 e ec48820_2358_1_94 (ec48820_2358_1_119 e) (ec48820_2358_1_327 e) (ec48820_2358_1_389 e)

private theorem ec48820_2358_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_65 (ec48820_2358_1_320 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_65 ec48820_2358_1_147 (ec48820_2358_1_320 e) (ec48820_2358_1_390 e)

private theorem ec48820_2358_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_89 (ec48820_2358_1_312 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_89 (ec48820_2358_1_207 e) (ec48820_2358_1_312 e) (ec48820_2358_1_391 e)

private theorem ec48820_2358_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_38 (ec48820_2358_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_38 (ec48820_2358_1_222 e) (ec48820_2358_1_281 e) (ec48820_2358_1_393 e)

private theorem ec48820_2358_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_26 (ec48820_2358_1_235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_26 (ec48820_2358_1_154 e) (ec48820_2358_1_235 e) (ec48820_2358_1_395 e)

private theorem ec48820_2358_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_67 (ec48820_2358_1_285 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_67 (ec48820_2358_1_2 e) (ec48820_2358_1_285 e) (ec48820_2358_1_394 e)

private theorem ec48820_2358_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)) (ec48820_2358_1_2 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_148 ec48820_2358_1_67) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_362 e ec48820_2358_1_67 (ec48820_2358_1_2 e) (ec48820_2358_1_285 e) (ec48820_2358_1_394 e)

private theorem ec48820_2358_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) ec48820_2358_1_11 (ec48820_2358_1_206 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_350 e ec48820_2358_1_11 ec48820_2358_1_35 (ec48820_2358_1_206 e) (ec48820_2358_1_396 e)

private theorem ec48820_2358_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e)) ec48820_2358_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_139 ec48820_2358_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_348 e ec48820_2358_1_11 ec48820_2358_1_35 (ec48820_2358_1_206 e) (ec48820_2358_1_396 e)

private theorem ec48820_2358_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_42 (ec48820_2358_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_42 (ec48820_2358_1_180 e) (ec48820_2358_1_243 e) (ec48820_2358_1_397 e)

private theorem ec48820_2358_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_21 ec48820_2358_1_223 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_21 (ec48820_2358_1_31 e) ec48820_2358_1_223 (ec48820_2358_1_401 e)

private theorem ec48820_2358_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e)) (ec48820_2358_1_31 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_148 ec48820_2358_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_362 e ec48820_2358_1_21 (ec48820_2358_1_31 e) ec48820_2358_1_223 (ec48820_2358_1_401 e)

private theorem ec48820_2358_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) ec48820_2358_1_13 ec48820_2358_1_83 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_363 e ec48820_2358_1_13 ec48820_2358_1_140 ec48820_2358_1_83 (ec48820_2358_1_402 e)

private theorem ec48820_2358_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) ec48820_2358_1_326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_257 ec48820_2358_1_326) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_368 e ec48820_2358_1_257 ec48820_2358_1_326 Bool.false Bool.false (ec48820_2358_1_370 e ec48820_2358_1_251 Bool.false (nat_lit 18) (ec48820_2358_1_367 e ec48820_2358_1_140 (ec48820_2358_1_31 e) ec48820_2358_1_169 ec48820_2358_1_182 (ec48820_2358_1_364 e ec48820_2358_1_13 ec48820_2358_1_140 ec48820_2358_1_83 (ec48820_2358_1_402 e)) (ec48820_2358_1_403 e) (ec48820_2358_1_17 e ec_h2)))

private theorem ec48820_2358_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_2358_1_57 ec48820_2358_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_178 ec48820_2358_1_168) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_369 e ec48820_2358_1_57 ec48820_2358_1_140 ec48820_2358_1_178 ec48820_2358_1_168 (ec48820_2358_1_371 e ec48820_2358_1_35 ec48820_2358_1_157 (nat_lit 18446744073709551616) (ec48820_2358_1_364 e (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1401952549601925923024)) (ec48820_2358_1_404 e))) (ec48820_2358_1_362 e ec48820_2358_1_13 ec48820_2358_1_140 ec48820_2358_1_83 (ec48820_2358_1_402 e))

private theorem ec48820_2358_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_2358_1_180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_2358_1_2 e) (ec48820_2358_1_119 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_191 ec48820_2358_1_274) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_372 e (ec48820_2358_1_180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_2358_1_2 e) (ec48820_2358_1_119 e)) ec48820_2358_1_191 ec48820_2358_1_274 (ec48820_2358_1_364 e ec48820_2358_1_42 (ec48820_2358_1_180 e) (ec48820_2358_1_243 e) (ec48820_2358_1_397 e)) (ec48820_2358_1_373 e (ec48820_2358_1_2 e) (ec48820_2358_1_119 e) ec48820_2358_1_200 ec48820_2358_1_221 (ec48820_2358_1_398 e) (ec48820_2358_1_392 e))

private theorem ec48820_2358_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_191 ec48820_2358_1_274) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_407 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_2358_1_2 e) (ec48820_2358_1_119 e))

private theorem ec48820_2358_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_2358_1_208 (ec48820_2358_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec48820_2358_1_68 (ec48820_2358_1_286 e) (Nat.add ec48820_2358_1_253 ec48820_2358_1_248) ec48820_2358_1_208 (ec48820_2358_1_171 e) (Nat.add ec48820_2358_1_97 ec48820_2358_1_124) (ec48820_2358_1_73 ec48820_2358_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_2358_1_300 e) ec48820_2358_1_54 ec48820_2358_1_156 ec48820_2358_1_97 ec48820_2358_1_124 (ec48820_2358_1_301 e ec48820_2358_1_15 ec48820_2358_1_54 ec48820_2358_1_84 (ec48820_2358_1_377 e)) (ec48820_2358_1_308 e ec48820_2358_1_147 ec48820_2358_1_113 (nat_lit 64) (ec48820_2358_1_301 e ec48820_2358_1_27 ec48820_2358_1_147 ec48820_2358_1_162 (ec48820_2358_1_345 e)))) (ec48820_2358_1_306 e ec48820_2358_1_41 (ec48820_2358_1_171 e) ec48820_2358_1_250 (ec48820_2358_1_304 e)) (nat_lit 9) ((by decide +kernel)) (ec48820_2358_1_311 e ec48820_2358_1_253 ec48820_2358_1_248 Bool.true Bool.true (ec48820_2358_1_311 e ec48820_2358_1_134 ec48820_2358_1_216 Bool.false Bool.true (ec48820_2358_1_310 e ec48820_2358_1_114 Bool.false (nat_lit 9) (ec48820_2358_1_309 e ec48820_2358_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_104 (nat_lit 0) (ec48820_2358_1_306 e ec48820_2358_1_15 ec48820_2358_1_54 ec48820_2358_1_84 (ec48820_2358_1_377 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48820_2358_1_300 e)) ec48820_2358_1_91)) (ec48820_2358_1_310 e ec48820_2358_1_203 Bool.true (nat_lit 63) (ec48820_2358_1_313 e ec48820_2358_1_158 ec48820_2358_1_51 ec48820_2358_1_130 ec48820_2358_1_99 (ec48820_2358_1_307 e ec48820_2358_1_147 ec48820_2358_1_112 (nat_lit 10) (ec48820_2358_1_306 e ec48820_2358_1_27 ec48820_2358_1_147 ec48820_2358_1_162 (ec48820_2358_1_345 e))) (ec48820_2358_1_308 e ec48820_2358_1_35 ec48820_2358_1_87 (nat_lit 7) (ec48820_2358_1_381 e)) ec48820_2358_1_384))) (ec48820_2358_1_311 e ec48820_2358_1_217 ec48820_2358_1_120 Bool.false Bool.true (ec48820_2358_1_310 e ec48820_2358_1_197 Bool.false (nat_lit 9) (ec48820_2358_1_309 e ec48820_2358_1_52 (ec48820_2358_1_171 e) ec48820_2358_1_106 ec48820_2358_1_128 (ec48820_2358_1_307 e ec48820_2358_1_35 ec48820_2358_1_81 (nat_lit 100000) (ec48820_2358_1_306 e (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec48820_2358_1_379 e))) (ec48820_2358_1_301 e ec48820_2358_1_41 (ec48820_2358_1_171 e) ec48820_2358_1_250 (ec48820_2358_1_304 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec48820_2358_1_40 (ec48820_2358_1_256 e) (Nat.add ec48820_2358_1_188 ec48820_2358_1_183) ec48820_2358_1_52 (ec48820_2358_1_171 e) (Nat.mul (nat_lit 100000) ec48820_2358_1_58) (ec48820_2358_1_55 ec48820_2358_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_2358_1_267 e) ec48820_2358_1_35 ec48820_2358_1_58 (nat_lit 100000) (ec48820_2358_1_268 e (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec48820_2358_1_346 e))) (ec48820_2358_1_266 e ec48820_2358_1_5 (ec48820_2358_1_171 e) ec48820_2358_1_88 (ec48820_2358_1_333 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_2358_1_267 e) ec48820_2358_1_188 ec48820_2358_1_183 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_2358_1_267 e) ec48820_2358_1_176 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_2358_1_267 e) ec48820_2358_1_50 (ec48820_2358_1_48 e) ec48820_2358_1_77 ec48820_2358_1_100 (ec48820_2358_1_272 e ec48820_2358_1_35 ec48820_2358_1_62 (nat_lit 100) (ec48820_2358_1_266 e (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec48820_2358_1_346 e))) (ec48820_2358_1_268 e ec48820_2358_1_24 (ec48820_2358_1_48 e) (ec48820_2358_1_233 e) (ec48820_2358_1_264 e)) (ec48820_2358_1_63 ec48820_2358_1_150 (ec48820_2358_1_48 e) ec48820_2358_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48820_2358_1_140 (ec48820_2358_1_31 e) (ec48820_2358_1_17 e ec_h2) ec48820_2358_1_144)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_2358_1_267 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec48820_2358_1_48 e)) (ec48820_2358_1_171 e) ec48820_2358_1_107 ec48820_2358_1_86 (ec48820_2358_1_272 e (ec48820_2358_1_48 e) ec48820_2358_1_95 (nat_lit 1000) (ec48820_2358_1_266 e ec48820_2358_1_24 (ec48820_2358_1_48 e) (ec48820_2358_1_233 e) (ec48820_2358_1_264 e))) (ec48820_2358_1_268 e ec48820_2358_1_5 (ec48820_2358_1_171 e) ec48820_2358_1_88 (ec48820_2358_1_333 e)) (ec48820_2358_1_122 e).2.1))))) (ec48820_2358_1_310 e ec48820_2358_1_102 Bool.true (nat_lit 999551) (ec48820_2358_1_313 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_35 (nat_lit 0) ec48820_2358_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_2358_1_300 e)) (ec48820_2358_1_381 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec48820_2358_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_2358_1_154 e) ec48820_2358_1_57 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_2358_1_154 e) ec48820_2358_1_57) (ec48820_2358_1_171 e) ec48820_2358_1_208 (ec48820_2358_1_32 (ec48820_2358_1_154 e) ec48820_2358_1_35 ((ec48820_2358_1_122 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_140 (ec48820_2358_1_31 e) ec48820_2358_1_144 (ec48820_2358_1_17 e ec_h2)))) (ec48820_2358_1_409 e ec_h2)

private theorem ec48820_2358_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_2358_1_57 (ec48820_2358_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48820_2358_1_154 e) ec48820_2358_1_57 (ec48820_2358_1_410 e ec_h2)

private theorem ec48820_2358_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_282 ec48820_2358_1_260) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_356 e ec48820_2358_1_282 ec48820_2358_1_260 Bool.false Bool.false (ec48820_2358_1_355 e ec48820_2358_1_277 Bool.false (nat_lit 49) (ec48820_2358_1_353 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48820_2358_1_49 e)) (ec48820_2358_1_173 e) ec48820_2358_1_224 ec48820_2358_1_205 (ec48820_2358_1_354 e (ec48820_2358_1_49 e) ec48820_2358_1_219 (nat_lit 3) (ec48820_2358_1_347 e ec48820_2358_1_108 (ec48820_2358_1_49 e) (ec48820_2358_1_337 e) (ec48820_2358_1_382 e))) (ec48820_2358_1_348 e ec48820_2358_1_80 (ec48820_2358_1_173 e) (ec48820_2358_1_328 e) (ec48820_2358_1_388 e)) (ec48820_2358_1_121 e).2.1)) (ec48820_2358_1_355 e ec48820_2358_1_258 Bool.false (nat_lit 99) (ec48820_2358_1_359 e (ec48820_2358_1_179 e) (ec48820_2358_1_49 e) ec48820_2358_1_146 ec48820_2358_1_220 (ec48820_2358_1_347 e (nat_lit 1) (ec48820_2358_1_179 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649000)) (ec48820_2358_1_399 e)) (ec48820_2358_1_386 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec48820_2358_1_164 e) (ec48820_2358_1_34 e) (ec48820_2358_1_19 e ec_h2) (ec48820_2358_1_166 e))))

private theorem ec48820_2358_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) ec48820_2358_1_323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_303 ec48820_2358_1_323) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_368 e ec48820_2358_1_303 ec48820_2358_1_323 Bool.false Bool.true (ec48820_2358_1_408 e)

private theorem ec48820_2358_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) ec48820_2358_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_325 ec48820_2358_1_342) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_356 e ec48820_2358_1_325 ec48820_2358_1_342 Bool.false Bool.true (ec48820_2358_1_412 e ec_h2)

private theorem ec48820_2358_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_276 ec48820_2358_1_269) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_368 e ec48820_2358_1_276 ec48820_2358_1_269 Bool.false Bool.false (ec48820_2358_1_370 e ec48820_2358_1_270 Bool.false (nat_lit 1) (ec48820_2358_1_367 e (ec48820_2358_1_207 e) (ec48820_2358_1_2 e) ec48820_2358_1_211 ec48820_2358_1_200 (ec48820_2358_1_364 e ec48820_2358_1_89 (ec48820_2358_1_207 e) (ec48820_2358_1_312 e) (ec48820_2358_1_391 e)) (ec48820_2358_1_398 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell e ec_h2))) (ec48820_2358_1_367 e (ec48820_2358_1_74 e) (ec48820_2358_1_31 e) ec48820_2358_1_228 ec48820_2358_1_182 (ec48820_2358_1_364 e ec48820_2358_1_109 (ec48820_2358_1_74 e) (ec48820_2358_1_331 e) (ec48820_2358_1_387 e)) (ec48820_2358_1_403 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.log_cardB e))

private theorem ec48820_2358_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_259 ec48820_2358_1_244) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_356 e ec48820_2358_1_259 ec48820_2358_1_244 Bool.true Bool.false (ec48820_2358_1_357 e ec48820_2358_1_152 ec48820_2358_1_47 ec48820_2358_1_199 ec48820_2358_1_177 (ec48820_2358_1_354 e ec48820_2358_1_147 ec48820_2358_1_193 (nat_lit 100) (ec48820_2358_1_347 e ec48820_2358_1_65 ec48820_2358_1_147 (ec48820_2358_1_320 e) (ec48820_2358_1_390 e))) (ec48820_2358_1_358 e ec48820_2358_1_35 ec48820_2358_1_155 (nat_lit 70) (ec48820_2358_1_400 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec48820_2358_1_355 e ec48820_2358_1_242 Bool.false (nat_lit 99) (ec48820_2358_1_353 e (ec48820_2358_1_154 e) (ec48820_2358_1_179 e) ec48820_2358_1_170 ec48820_2358_1_145 (ec48820_2358_1_347 e ec48820_2358_1_26 (ec48820_2358_1_154 e) (ec48820_2358_1_235 e) (ec48820_2358_1_395 e)) (ec48820_2358_1_348 e (nat_lit 1) (ec48820_2358_1_179 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649000)) (ec48820_2358_1_399 e)) (ec48820_2358_1_165 e).2))

private theorem ec48820_2358_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_271 ec48820_2358_1_317) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_368 e ec48820_2358_1_271 ec48820_2358_1_317 Bool.false Bool.false (ec48820_2358_1_370 e ec48820_2358_1_262 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_2358_1_366 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_2358_1_31 e)) (ec48820_2358_1_207 e) ec48820_2358_1_190 ec48820_2358_1_209 (ec48820_2358_1_371 e (ec48820_2358_1_31 e) ec48820_2358_1_184 (nat_lit 10) (ec48820_2358_1_364 e ec48820_2358_1_21 (ec48820_2358_1_31 e) ec48820_2358_1_223 (ec48820_2358_1_401 e))) (ec48820_2358_1_362 e ec48820_2358_1_89 (ec48820_2358_1_207 e) (ec48820_2358_1_312 e) (ec48820_2358_1_391 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48820_2358_1_207 e) (ec48820_2358_1_31 e) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_2358_1_138 (ec48820_2358_1_31 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))) (ec48820_2358_1_372 e (ec48820_2358_1_234 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_2358_1_180 e) (ec48820_2358_1_74 e)) ec48820_2358_1_231 ec48820_2358_1_275 (ec48820_2358_1_364 e ec48820_2358_1_137 (ec48820_2358_1_234 e) (ec48820_2358_1_341 e) (ec48820_2358_1_365 e)) (ec48820_2358_1_373 e (ec48820_2358_1_180 e) (ec48820_2358_1_74 e) ec48820_2358_1_192 ec48820_2358_1_225 (ec48820_2358_1_362 e ec48820_2358_1_42 (ec48820_2358_1_180 e) (ec48820_2358_1_243 e) (ec48820_2358_1_397 e)) (ec48820_2358_1_362 e ec48820_2358_1_109 (ec48820_2358_1_74 e) (ec48820_2358_1_331 e) (ec48820_2358_1_387 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_2358_1_180 e) (ec48820_2358_1_61 e)))

private theorem ec48820_2358_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) ec48820_2358_1_338 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_332 ec48820_2358_1_338) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_368 e ec48820_2358_1_332 ec48820_2358_1_338 Bool.false Bool.true (ec48820_2358_1_417 e)

private theorem ec48820_2358_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_178 ec48820_2358_1_168) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_406 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec48820_2358_1_140 ec48820_2358_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec48820_2358_1_140 ec48820_2358_1_57) ec48820_2358_1_150 ec48820_2358_1_208 (ec48820_2358_1_32 ec48820_2358_1_140 ec48820_2358_1_35 ec48820_2358_1_144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284 (Nat.add ec48820_2358_1_252 ec48820_2358_1_247) ec48820_2358_1_208 ec48820_2358_1_150 (Nat.add ec48820_2358_1_98 ec48820_2358_1_123) (ec48820_2358_1_72 ec48820_2358_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec48820_2358_1_288 ec48820_2358_1_54 ec48820_2358_1_156 ec48820_2358_1_98 ec48820_2358_1_123 (ec48820_2358_1_292 ec48820_2358_1_3 ec48820_2358_1_54 ec48820_2358_1_82 ec48820_2358_1_376) (ec48820_2358_1_294 ec48820_2358_1_147 ec48820_2358_1_110 (nat_lit 64) (ec48820_2358_1_292 ec48820_2358_1_28 ec48820_2358_1_147 ec48820_2358_1_163 ec48820_2358_1_344))) (ec48820_2358_1_289 ec48820_2358_1_37 ec48820_2358_1_150 ec48820_2358_1_249 ec48820_2358_1_290) (nat_lit 9) ((by decide +kernel)) (ec48820_2358_1_298 ec48820_2358_1_252 ec48820_2358_1_247 Bool.true Bool.true (ec48820_2358_1_298 ec48820_2358_1_132 ec48820_2358_1_214 Bool.false Bool.true (ec48820_2358_1_295 ec48820_2358_1_115 Bool.false (nat_lit 9) (ec48820_2358_1_293 ec48820_2358_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_93 (nat_lit 0) (ec48820_2358_1_289 ec48820_2358_1_3 ec48820_2358_1_54 ec48820_2358_1_82 ec48820_2358_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48820_2358_1_288) ec48820_2358_1_91)) (ec48820_2358_1_295 ec48820_2358_1_201 Bool.true (nat_lit 63) (ec48820_2358_1_297 ec48820_2358_1_158 ec48820_2358_1_51 ec48820_2358_1_127 ec48820_2358_1_92 (ec48820_2358_1_296 ec48820_2358_1_147 ec48820_2358_1_111 (nat_lit 10) (ec48820_2358_1_289 ec48820_2358_1_28 ec48820_2358_1_147 ec48820_2358_1_163 ec48820_2358_1_344)) (ec48820_2358_1_294 ec48820_2358_1_35 ec48820_2358_1_79 (nat_lit 7) ec48820_2358_1_380) ec48820_2358_1_384))) (ec48820_2358_1_298 ec48820_2358_1_215 ec48820_2358_1_117 Bool.false Bool.true (ec48820_2358_1_295 ec48820_2358_1_202 Bool.false (nat_lit 9) (ec48820_2358_1_293 ec48820_2358_1_50 ec48820_2358_1_150 ec48820_2358_1_103 ec48820_2358_1_131 (ec48820_2358_1_296 ec48820_2358_1_35 ec48820_2358_1_75 (nat_lit 100) (ec48820_2358_1_289 (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec48820_2358_1_378)) (ec48820_2358_1_292 ec48820_2358_1_37 ec48820_2358_1_150 ec48820_2358_1_249 ec48820_2358_1_290) ec48820_2358_1_330)) (ec48820_2358_1_295 ec48820_2358_1_101 Bool.true (nat_lit 551) (ec48820_2358_1_297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_35 (nat_lit 0) ec48820_2358_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48820_2358_1_288) ec48820_2358_1_380 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec48820_2358_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_167 ec48820_2358_1_174) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_357 e ec48820_2358_1_57 (ec48820_2358_1_154 e) ec48820_2358_1_167 ec48820_2358_1_174 (ec48820_2358_1_354 e ec48820_2358_1_35 ec48820_2358_1_159 (nat_lit 18446744073709551616) (ec48820_2358_1_347 e ec48820_2358_1_11 ec48820_2358_1_35 (ec48820_2358_1_206 e) (ec48820_2358_1_396 e))) (ec48820_2358_1_348 e ec48820_2358_1_26 (ec48820_2358_1_154 e) (ec48820_2358_1_235 e) (ec48820_2358_1_395 e)) (ec48820_2358_1_411 e ec_h2)

private theorem ec48820_2358_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.mul (Nat.succ (nat_lit 18)) ec48820_2358_1_246) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_370 e ec48820_2358_1_246 Bool.true (nat_lit 18) (ec48820_2358_1_419 e)

private theorem ec48820_2358_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_2358_1_245) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_355 e ec48820_2358_1_245 Bool.true (nat_lit 99) (ec48820_2358_1_420 e ec_h2)

private theorem ec48820_2358_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) ec48820_2358_1_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_255 ec48820_2358_1_280) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_2358_1_368 e ec48820_2358_1_255 ec48820_2358_1_280 Bool.true Bool.false (ec48820_2358_1_421 e)

private theorem ec48820_2358_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_257 ec48820_2358_1_326) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_405 e ec_h2 (ec48820_2358_1_415 e ec_h2)

private theorem ec48820_2358_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_255 ec48820_2358_1_280) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_423 e (ec48820_2358_1_370 e ec48820_2358_1_273 Bool.false (nat_lit 2) (ec48820_2358_1_367 e (ec48820_2358_1_2 e) (ec48820_2358_1_119 e) ec48820_2358_1_204 ec48820_2358_1_221 (ec48820_2358_1_364 e ec48820_2358_1_67 (ec48820_2358_1_2 e) (ec48820_2358_1_285 e) (ec48820_2358_1_394 e)) (ec48820_2358_1_392 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec48820_2358_1_2 e) ec48820_2358_1_35 (ec48820_2358_1_34 e) (ec48820_2358_1_2 e) (ec48820_2358_1_119 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48820_2358_1_116 e) (ec48820_2358_1_2 e) (ec48820_2358_1_116 e) (ec48820_2358_1_20 e ec48820_2358_1_35 (ec48820_2358_1_116 e) ec48820_2358_1_35 (ec48820_2358_1_116 e) (ec48820_2358_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec48820_2358_1_35) (ec48820_2358_1_125 e)) (ec48820_2358_1_18 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48820_2358_1_70 e (ec48820_2358_1_34 e)) (ec48820_2358_1_119 e) (ec48820_2358_1_195 e) (ec48820_2358_1_20 e (ec48820_2358_1_34 e) (ec48820_2358_1_116 e) (ec48820_2358_1_136 e) (ec48820_2358_1_195 e) (ec48820_2358_1_18 e) (ec48820_2358_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec48820_2358_1_34 e) (ec48820_2358_1_116 e) ec48820_2358_1_35 (ec48820_2358_1_116 e) (ec48820_2358_1_125 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48820_2358_1_34 e) (ec48820_2358_1_2 e) (ec48820_2358_1_136 e) (ec48820_2358_1_116 e) (ec48820_2358_1_195 e) (ec48820_2358_1_44 e) (ec48820_2358_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec48820_2358_1_34 e) ec48820_2358_1_35 (ec48820_2358_1_116 e) (ec48820_2358_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48820_2358_1_116 e))))) (ec48820_2358_1_118 e ec_h2) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec48820_2358_1_0 e)).2 (ec48820_2358_1_261 e ec_h2)))))

private theorem ec48820_2358_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_299 ec48820_2358_1_254) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_356 e ec48820_2358_1_299 ec48820_2358_1_254 Bool.false Bool.true (ec48820_2358_1_355 e ec48820_2358_1_287 Bool.false (nat_lit 49) (ec48820_2358_1_353 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_2358_1_173 e) (ec48820_2358_1_22 e)) (ec48820_2358_1_222 e) ec48820_2358_1_265 ec48820_2358_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48820_2358_1_349 e) (ec48820_2358_1_173 e) (ec48820_2358_1_22 e) ec48820_2358_1_196 ec48820_2358_1_212 (ec48820_2358_1_347 e ec48820_2358_1_80 (ec48820_2358_1_173 e) (ec48820_2358_1_328 e) (ec48820_2358_1_388 e)) (ec48820_2358_1_347 e ec48820_2358_1_105 (ec48820_2358_1_22 e) (ec48820_2358_1_334 e) (ec48820_2358_1_385 e))) (ec48820_2358_1_348 e ec48820_2358_1_38 (ec48820_2358_1_222 e) (ec48820_2358_1_281 e) (ec48820_2358_1_393 e)) ((ec48820_2358_1_189 e).2.2.2.2.2.2.2.2.2.2.1 (ec48820_2358_1_321 e ec_h2)))) (ec48820_2358_1_422 e ec_h2)

private theorem ec48820_2358_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_319 ec48820_2358_1_329) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_356 e ec48820_2358_1_319 ec48820_2358_1_329 Bool.false Bool.true (ec48820_2358_1_355 e ec48820_2358_1_315 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48820_2358_1_349 e) (ec48820_2358_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_2358_1_49 e) (ec48820_2358_1_22 e)) ec48820_2358_1_226 ec48820_2358_1_279 (ec48820_2358_1_347 e ec48820_2358_1_129 (ec48820_2358_1_133 e) (ec48820_2358_1_339 e) (ec48820_2358_1_351 e)) (ec48820_2358_1_352 e (ec48820_2358_1_49 e) (ec48820_2358_1_22 e) ec48820_2358_1_220 ec48820_2358_1_213 (ec48820_2358_1_386 e) (ec48820_2358_1_348 e ec48820_2358_1_105 (ec48820_2358_1_22 e) (ec48820_2358_1_334 e) (ec48820_2358_1_385 e))) ((ec48820_2358_1_85 e).2.2.2.2.2.2.2.2.2.2.1 ((ec48820_2358_1_85 e).1 (ec48820_2358_1_261 e ec_h2) (ec48820_2358_1_118 e ec_h2))))) (ec48820_2358_1_426 e ec_h2)

private theorem ec48820_2358_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_303 ec48820_2358_1_323) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_413 e (ec48820_2358_1_425 e ec_h2)

private theorem ec48820_2358_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_349 e) (Nat.add ec48820_2358_1_325 ec48820_2358_1_342) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_414 e ec_h2 (ec48820_2358_1_427 e ec_h2)

private theorem ec48820_2358_1_430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_2358_1_366 e) (Nat.add ec48820_2358_1_332 ec48820_2358_1_338) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_2358_1_418 e (ec48820_2358_1_428 e ec_h2)

private theorem ec48820_2358_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec48820_2358_1_234 e) (ec48820_2358_1_210 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h2 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec48820_2358_1_234 e) (ec48820_2358_1_210 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7378697629483820649000) ec48820_2358_1_139 (ec48820_2358_1_343 e) (Nat.add ec48820_2358_1_340 ec48820_2358_1_374) (ec48820_2358_1_356 e ec48820_2358_1_340 ec48820_2358_1_374 Bool.true Bool.true (ec48820_2358_1_356 e ec48820_2358_1_324 ec48820_2358_1_316 Bool.true Bool.true (ec48820_2358_1_356 e ec48820_2358_1_314 ec48820_2358_1_187 Bool.false Bool.true (ec48820_2358_1_355 e ec48820_2358_1_302 Bool.false (nat_lit 49) (ec48820_2358_1_359 e (ec48820_2358_1_222 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_2358_1_133 e) ec48820_2358_1_161) ec48820_2358_1_181 ec48820_2358_1_278 (ec48820_2358_1_347 e ec48820_2358_1_38 (ec48820_2358_1_222 e) (ec48820_2358_1_281 e) (ec48820_2358_1_393 e)) (ec48820_2358_1_352 e (ec48820_2358_1_133 e) ec48820_2358_1_161 ec48820_2358_1_229 ec48820_2358_1_198 (ec48820_2358_1_348 e ec48820_2358_1_129 (ec48820_2358_1_133 e) (ec48820_2358_1_339 e) (ec48820_2358_1_351 e)) (ec48820_2358_1_358 e ec48820_2358_1_147 ec48820_2358_1_194 (nat_lit 2) (ec48820_2358_1_348 e ec48820_2358_1_65 ec48820_2358_1_147 (ec48820_2358_1_320 e) (ec48820_2358_1_390 e)))) (ec48820_2358_1_25 (nat_lit 2) (ec48820_2358_1_210 e) (ec48820_2358_1_119 e) (ec48820_2358_1_321 e ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1401952549601925923024) ec48820_2358_1_148 (ec48820_2358_1_361 e) (Nat.add ec48820_2358_1_360 ec48820_2358_1_375) (ec48820_2358_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48820_2358_1_119 e)) (ec48820_2358_1_151 ec48820_2358_1_126) (Nat.mul (nat_lit 4) ec48820_2358_1_218) (ec48820_2358_1_362 e ec48820_2358_1_126 (ec48820_2358_1_210 e) (ec48820_2358_1_336 e) (ec48820_2358_1_383 e)) (ec48820_2358_1_371 e (ec48820_2358_1_119 e) ec48820_2358_1_218 (nat_lit 4) (ec48820_2358_1_364 e ec48820_2358_1_94 (ec48820_2358_1_119 e) (ec48820_2358_1_327 e) (ec48820_2358_1_389 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec48820_2358_1_368 e ec48820_2358_1_360 ec48820_2358_1_375 Bool.true Bool.true (ec48820_2358_1_368 e ec48820_2358_1_318 ec48820_2358_1_335 Bool.true Bool.false (ec48820_2358_1_368 e ec48820_2358_1_283 ec48820_2358_1_186 Bool.true Bool.true (ec48820_2358_1_369 e (ec48820_2358_1_210 e) (ec48820_2358_1_234 e) ec48820_2358_1_230 ec48820_2358_1_232 (ec48820_2358_1_364 e ec48820_2358_1_126 (ec48820_2358_1_210 e) (ec48820_2358_1_336 e) (ec48820_2358_1_383 e)) (ec48820_2358_1_362 e ec48820_2358_1_137 (ec48820_2358_1_234 e) (ec48820_2358_1_341 e) (ec48820_2358_1_365 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48820_2358_1_234 e) (ec48820_2358_1_210 e) h)) (ec48820_2358_1_370 e ec48820_2358_1_175 Bool.true (nat_lit 350488137400481480703) (ec48820_2358_1_369 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_35 (nat_lit 0) ec48820_2358_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_2358_1_366 e)) (ec48820_2358_1_362 e (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1401952549601925923024)) (ec48820_2358_1_404 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec48820_2358_1_424 e ec_h2)) (ec48820_2358_1_430 e ec_h2)))))) (ec48820_2358_1_355 e ec48820_2358_1_172 Bool.true (nat_lit 1844674407370955161529) (ec48820_2358_1_357 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_2358_1_35 (nat_lit 0) ec48820_2358_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_2358_1_349 e)) (ec48820_2358_1_400 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec48820_2358_1_416 e)) (ec48820_2358_1_429 e ec_h2)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma bridge_step (hw : w.Valid)
    {σ : qbar →+* K} (h : Bridge w w' z z' σ) (hl : LostAll G w' z' t r) :
    LocalStep G w z t r σ := by
  intro u y hu hy hb ctl
  obtain ⟨τ,D,g,⟨hD,ho,p,hh,hm⟩,hlabel,hs⟩ := h
  obtain ⟨u',hm⟩ := hm _ hu
  obtain ⟨y',hs⟩ := hs _ hy
  let n := (load w z σ u y ctl).cross w' p D g
  have hnb (i) : VecSmall e.cap (n.η i) := ((hb i).gsmul (hD false)).mono
    (by 
          exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48820_2358_1_234 e) (ec48820_2358_1_210 e)) (ec48820_2358_1_431 e ec_h2))))
  have happrox : Machine.Approx e.dust (e.stepPrec w.H - 2*e.quota) n
      (load w' z' τ u' y' n.ctl) := by
    refine Machine.approx (funext hlabel).symm rfl rfl rfl ?_ hnb hs e.cap_pos.le
      (prec_nonneg hw) (by linarith only [e.shift_le, e.quota_pos])
    intro v i
    exact near_pushMove (hm v i) (hD v) e.ell_pos.le (by
      linarith only [e.toll_to_quota e.ell_le_cap, e.move_bits.trans e.bits_le_quota])
  obtain ⟨_,ha,he⟩ := cross_op hh ho z σ u y ctl
  have ht := (hl τ u' y' n.ctl).trail_after happrox
  refine (ht.align he ?_ e.ell_pos.le ?_).mono (by linarith only [e.dust_nonneg]) le_rfl
  · exact fun v => Gauge.Tame.of_linear (fun _ => D v) (fun _ => hD v) (ha v)
  · linarith only [e.dye_le e.ell_le_cap, precision_room hw, e.quota_pos]

variable {σ : GQ} {g : GL e.B e.Z}

lemma terminal_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Terminal z (w.P false) σ g) (ht : t ≤ 1) (hbudget : r ≤ e.setup.budget) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v _ ctl _ f _
  obtain ⟨x,_,_,hx,hb,hg,hv,hc⟩ := h y hy
  have hd := down_terminal G (v.localized_local f ctl) ⟨x,hx,hb⟩ hg hv hc ht hbudget
  exact hd.trail_after (fun _ => (Near.refl _ _).mono (by linarith only [e.dust_nonneg]) le_rfl)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

omit [Big e] in
lemma tick_nonneg (e : Layout) : 0 ≤ e.tick := Real.exp_nonneg _

lemma lost_on_collapse_oai (G : Strategy e.setup)
    {d : ℕ} (h : Collapse w z d)
    (ht : 0 ≤ t)
    (htick : t + (d+1)*e.tick ≤ 1)
    (hchip : r + (d+1)*(4*e.chip) ≤ e.setup.budget) :
    w.Valid ∧ LostAll G w z t r := by
  induction d generalizing w z t r with
  | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul] at htick hchip
      rw [Collapse] at h
      obtain ⟨hw,hz,hl,ho⟩ := h
      refine ⟨hw, paid hw hz ht htick none refHom (ho.mono le_rfl ?_)⟩
      rintro _ ⟨_,hr,he⟩
      exact terminal_step hw hl hr he htick hchip
  | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((_+1)*_), ← add_assoc] at htick hchip
      have ht' : t + e.tick ≤ 1 := le_trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) e.tick_nonneg)) htick
      have go {w' z'} (h' : Collapse w' z' d) :
          LostAll G w' z' (t+e.tick) (r+4*e.chip) :=
        (ih h' (add_nonneg ht e.tick_nonneg) htick hchip).2
      rw [Collapse] at h
      obtain ⟨hw,hz,h⟩ := h
      refine ⟨hw, ?_⟩
      rcases h with ⟨hl,ho⟩ | ⟨p,hp,σ,ho⟩
      · refine paid hw hz ht ht' none refHom (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hr,he,hc⟩
        exact arch_step hw hl hr he (go hc)
      · refine paid hw hz ht ht' (some ⟨p,hp.out⟩) σ (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hb,hc⟩
        exact bridge_step hw hb (go hc)

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_oai
