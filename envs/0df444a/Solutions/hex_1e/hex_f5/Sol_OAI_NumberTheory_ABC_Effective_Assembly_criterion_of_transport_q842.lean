-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:25.567987+00:00
-- url     : https://prove2.me/submissions/87600198-52ef-499d-826e-0aca06357c39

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
import Theorems.hex_16.hex_d1.Thm_OAI_NumberTheory_ABC_Assembly_masked_decode_q842
import Theorems.hex_1a.hex_1a.Thm_OAI_NumberTheory_ABC_Assembly_packet_aspect_q842
import Theorems.hex_85.hex_04.Thm_OAI_NumberTheory_ABC_Assembly_packet_size_q842
import Theorems.hex_ae.hex_62.Thm_OAI_NumberTheory_ABC_Assembly_split_of_composition_q842
import Theorems.hex_f1.hex_c2.Thm_OAI_NumberTheory_ABC_Decoder_decoder_q842
import Theorems.hex_03.hex_41.Thm_OAI_NumberTheory_ABC_Effective_Assembly_network_q842
import Theorems.hex_3f.hex_33.Thm_OAI_NumberTheory_ABC_Effective_Params_T_lo_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_b6.hex_8a.Thm_OAI_NumberTheory_ABC_Effective_Params_two_le_Q_q842
import Theorems.hex_9e.hex_78.Thm_OAI_NumberTheory_ABC_Polar_polar_q842
import Theorems.hex_90.hex_ee.Thm_OAI_NumberTheory_ABC_Polar_signs_q842
import Theorems.hex_d6.hex_d5.Thm_OAI_NumberTheory_ABC_Scale_a_le_q842
import Theorems.hex_b2.hex_bd.Thm_OAI_NumberTheory_ABC_Scale_a_pos_q842
import Theorems.hex_ab.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Assembly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real

/-! ## Multiplicity parameters -/

private theorem ec87256_851_1_13 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec87256_851_1_26 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_851_1_13 p).2

private theorem ec87256_851_1_33 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_851_1_26 p).1

private theorem ec87256_851_1_138 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_92) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_92 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1577058308) ec87256_851_1_92

private theorem ec87256_851_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_73), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 s ec87256_851_1_73 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec87256_851_1_73

private theorem ec87256_851_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec87256_851_1_73

private theorem ec87256_851_1_150 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_92) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1577058308) ec87256_851_1_92

private theorem ec87256_851_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec87256_851_1_73

private theorem ec87256_851_1_157 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_92) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1577058308) ec87256_851_1_92 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1577058308) ec87256_851_1_92

private theorem ec87256_851_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec87256_851_1_73

private theorem ec87256_851_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_92), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 s ec87256_851_1_92 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1577058308) ec87256_851_1_92

private theorem ec87256_851_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_92) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_92 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1577058308) ec87256_851_1_92

private theorem ec87256_851_1_176 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_73) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec87256_851_1_73 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec87256_851_1_73

private theorem ec87256_851_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_851_1_58)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_851_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_851_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_851_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_851_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_851_1_58 ((by decide +kernel))

private theorem ec87256_851_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_851_1_331 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_851_1_331 p))) (ec87256_851_1_331 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_851_1_331 p)

private theorem ec87256_851_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_851_1_332 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_851_1_332 p))) (ec87256_851_1_332 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_851_1_332 p)

private theorem ec87256_851_1_392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec87256_851_1_318 ec87256_851_1_43) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec87256_851_1_43) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec87256_851_1_43) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec87256_851_1_318 ec87256_851_1_43 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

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

private theorem ec87256_851_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) ec87256_851_1_85 (ec87256_851_1_439 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)

private theorem ec87256_851_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)

private theorem ec87256_851_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_85 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)

private theorem ec87256_851_1_461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_455

private theorem ec87256_851_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_85 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)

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

private theorem ec87256_851_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5767172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5767172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)

private theorem ec87256_851_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5242884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5242884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_77 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)

private theorem ec87256_851_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5767172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5767172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)

private theorem ec87256_851_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 791412740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 791412740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_83 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)

private theorem ec87256_851_1_477 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) ec87256_851_1_83 (ec87256_851_1_443 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)

private theorem ec87256_851_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5242884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5242884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_77 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)

private theorem ec87256_851_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5767172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5767172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)

private theorem ec87256_851_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_466 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_466 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_851_1_466 p)

private theorem ec87256_851_1_482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 ec87256_851_1_75 ec87256_851_1_440 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) ec87256_851_1_77 (ec87256_851_1_441 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)

private theorem ec87256_851_1_487 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5242884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5242884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)

private theorem ec87256_851_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) ec87256_851_1_81 (ec87256_851_1_444 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)

private theorem ec87256_851_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 791412740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 791412740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_83 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)

private theorem ec87256_851_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 791412740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 791412740) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)

private theorem ec87256_851_1_493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

private theorem ec87256_851_1_494 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 ec87256_851_1_89 ec87256_851_1_442 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

private theorem ec87256_851_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_485 p)

private theorem ec87256_851_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_485 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_485 p)

private theorem ec87256_851_1_497 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_476 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_476 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_476

private theorem ec87256_851_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_486 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_486 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_486 p)

private theorem ec87256_851_1_499 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_484

private theorem ec87256_851_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_476

private theorem ec87256_851_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_489 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_489 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_489 p)

private theorem ec87256_851_1_502 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_476

private theorem ec87256_851_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_489 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_489 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_489 p)

private theorem ec87256_851_1_504 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_484

private theorem ec87256_851_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_486 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_486 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_486 p)

private theorem ec87256_851_1_506 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447

private theorem ec87256_851_1_507 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447 ec87256_851_1_57 ec87256_851_1_447 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447

private theorem ec87256_851_1_508 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447

private theorem ec87256_851_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_138 (ec87256_851_1_446 p)

private theorem ec87256_851_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_172 (ec87256_851_1_446 p)

private theorem ec87256_851_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_150 (ec87256_851_1_446 p)

private theorem ec87256_851_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) ec87256_851_1_92 (ec87256_851_1_446 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_163 (ec87256_851_1_446 p)

private theorem ec87256_851_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_512 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_512 p)

private theorem ec87256_851_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_512 p)

private theorem ec87256_851_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516272248852578308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516272248852578308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)

private theorem ec87256_851_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_84 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)

private theorem ec87256_851_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) ec87256_851_1_88 (ec87256_851_1_448 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)

private theorem ec87256_851_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)

private theorem ec87256_851_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516272248852578308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516272248852578308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)

private theorem ec87256_851_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) ec87256_851_1_84 (ec87256_851_1_451 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)

private theorem ec87256_851_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_84 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)

private theorem ec87256_851_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516272248852578308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516272248852578308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)

private theorem ec87256_851_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231610454164132331520000000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231610454164132331520000000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_90 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)

private theorem ec87256_851_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_518 p)

private theorem ec87256_851_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_518 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_518 p)

private theorem ec87256_851_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231610454164132331520000000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231610454164132331520000000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_90 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)

private theorem ec87256_851_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_522 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_522 p)

private theorem ec87256_851_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231610454164132331520000000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231610454164132331520000000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)

private theorem ec87256_851_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_522 p)

private theorem ec87256_851_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) ec87256_851_1_90 (ec87256_851_1_457 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)

private theorem ec87256_851_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_518 p)

private theorem ec87256_851_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_531 p)

private theorem ec87256_851_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_531 p)

private theorem ec87256_851_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_531 p)

private theorem ec87256_851_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_531 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_531 p)

private theorem ec87256_851_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) ec87256_851_1_74 (ec87256_851_1_525 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)

private theorem ec87256_851_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)

private theorem ec87256_851_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_74 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)

private theorem ec87256_851_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_74 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)

private theorem ec87256_851_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_551 p)

private theorem ec87256_851_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_551 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_551 p)

private theorem ec87256_851_1_555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_73 d) :=
  ec87256_851_1_148 ec87256_851_1_541

private theorem ec87256_851_1_556 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 d t :=
  ec87256_851_1_161 ec87256_851_1_541

private theorem ec87256_851_1_557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_73 d) :=
  ec87256_851_1_153 ec87256_851_1_541

private theorem ec87256_851_1_558 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 ec87256_851_1_73 ec87256_851_1_541 :=
  ec87256_851_1_145 ec87256_851_1_541

private theorem ec87256_851_1_559 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_851_1_66) ec87256_851_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_851_1_66)) (Nat.mul n ec87256_851_1_260) :=
  ec87256_851_1_468 ec87256_851_1_66 ec87256_851_1_260

private theorem ec87256_851_1_560 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_554 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec87256_851_1_554

private theorem ec87256_851_1_561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec87256_851_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_554

private theorem ec87256_851_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_73 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_148 (ec87256_851_1_543 p)

private theorem ec87256_851_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_161 (ec87256_851_1_543 p)

private theorem ec87256_851_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) ec87256_851_1_73 (ec87256_851_1_543 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_145 (ec87256_851_1_543 p)

private theorem ec87256_851_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_73 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_153 (ec87256_851_1_543 p)

private theorem ec87256_851_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)

private theorem ec87256_851_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) ec87256_851_1_78 (ec87256_851_1_545 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)

private theorem ec87256_851_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) ec87256_851_1_79 (ec87256_851_1_544 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)

private theorem ec87256_851_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_564 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_564 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_564 p)

private theorem ec87256_851_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)

private theorem ec87256_851_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)

private theorem ec87256_851_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 876174119010308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 876174119010308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_79 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)

private theorem ec87256_851_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_564 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_564 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_564 p)

private theorem ec87256_851_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 876174119010308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 876174119010308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)

private theorem ec87256_851_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 876174119010308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 876174119010308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_79 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)

private theorem ec87256_851_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_150 (ec87256_851_1_546 p)

private theorem ec87256_851_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_570 p)

private theorem ec87256_851_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_571 p)

private theorem ec87256_851_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_570 p)

private theorem ec87256_851_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_571 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_571 p)

private theorem ec87256_851_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_138 (ec87256_851_1_546 p)

private theorem ec87256_851_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_570 p)

private theorem ec87256_851_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) ec87256_851_1_92 (ec87256_851_1_546 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_163 (ec87256_851_1_546 p)

private theorem ec87256_851_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_172 (ec87256_851_1_546 p)

private theorem ec87256_851_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_571 p)

private theorem ec87256_851_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_570 p)

private theorem ec87256_851_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_851_1_584 p)

private theorem ec87256_851_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_584 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_584 p)

private theorem ec87256_851_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) ec87256_851_1_66 ec87256_851_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_570 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_851_1_66) (Nat.mul n ec87256_851_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_590 p ec87256_851_1_66 ec87256_851_1_144

private theorem ec87256_851_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) ec87256_851_1_66 ec87256_851_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_851_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec87256_851_1_66) (Nat.mul n ec87256_851_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_581 p ec87256_851_1_66 ec87256_851_1_162

private theorem ec87256_851_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 ec87256_851_1_48 ec87256_851_1_325 :=
  ec87256_851_1_425 ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325 ec87256_851_1_427

private theorem ec87256_851_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_86 ec87256_851_1_401 :=
  ec87256_851_1_452 ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401 ec87256_851_1_456

private theorem ec87256_851_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) ec87256_851_1_37 ec87256_851_1_407 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_459 p ec87256_851_1_37 (ec87256_851_1_38 p) ec87256_851_1_407 (ec87256_851_1_458 p)

private theorem ec87256_851_1_599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 ec87256_851_1_51 ec87256_851_1_412 :=
  ec87256_851_1_471 ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412 ec87256_851_1_482

private theorem ec87256_851_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) ec87256_851_1_41 (ec87256_851_1_413 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_492 p ec87256_851_1_41 (ec87256_851_1_29 p) (ec87256_851_1_413 p) (ec87256_851_1_478 p)

private theorem ec87256_851_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) ec87256_851_1_42 (ec87256_851_1_410 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_473 p ec87256_851_1_42 (ec87256_851_1_30 p) (ec87256_851_1_410 p) (ec87256_851_1_490 p)

private theorem ec87256_851_1_602 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 ec87256_851_1_52 ec87256_851_1_327 :=
  ec87256_851_1_469 ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327 ec87256_851_1_494

private theorem ec87256_851_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) ec87256_851_1_47 (ec87256_851_1_409 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_488 p ec87256_851_1_47 (ec87256_851_1_30 p) (ec87256_851_1_409 p) (ec87256_851_1_483 p)

private theorem ec87256_851_1_604 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 ec87256_851_1_19 ec87256_851_1_155 :=
  ec87256_851_1_425 ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155 ec87256_851_1_596

private theorem ec87256_851_1_605 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447 ec87256_851_1_2 ec87256_851_1_195 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447 ec87256_851_1_2 ec87256_851_1_408 ec87256_851_1_195 ec87256_851_1_507

private theorem ec87256_851_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) ec87256_851_1_49 (ec87256_851_1_431 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_513 p ec87256_851_1_49 (ec87256_851_1_29 p) (ec87256_851_1_431 p) (ec87256_851_1_514 p)

private theorem ec87256_851_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) ec87256_851_1_40 (ec87256_851_1_423 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_527 p ec87256_851_1_40 (ec87256_851_1_91 p) (ec87256_851_1_423 p) (ec87256_851_1_520 p)

private theorem ec87256_851_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) ec87256_851_1_44 (ec87256_851_1_419 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_521 p ec87256_851_1_44 (ec87256_851_1_82 p) (ec87256_851_1_419 p) (ec87256_851_1_524 p)

private theorem ec87256_851_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) ec87256_851_1_55 (ec87256_851_1_429 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_534 p ec87256_851_1_55 (ec87256_851_1_91 p) (ec87256_851_1_429 p) (ec87256_851_1_536 p)

private theorem ec87256_851_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) ec87256_851_1_39 (ec87256_851_1_411 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_548 p ec87256_851_1_39 (ec87256_851_1_323 p) (ec87256_851_1_411 p) (ec87256_851_1_547 p)

private theorem ec87256_851_1_611 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 ec87256_851_1_34 ec87256_851_1_450 :=
  ec87256_851_1_556 ec87256_851_1_34 ec87256_851_1_27 ec87256_851_1_450 ec87256_851_1_558

private theorem ec87256_851_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) ec87256_851_1_34 (ec87256_851_1_338 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_563 p ec87256_851_1_34 ec87256_851_1_414 (ec87256_851_1_338 p) (ec87256_851_1_565 p)

private theorem ec87256_851_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) ec87256_851_1_59 (ec87256_851_1_421 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_577 p ec87256_851_1_59 (ec87256_851_1_332 p) (ec87256_851_1_421 p) (ec87256_851_1_569 p)

private theorem ec87256_851_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) ec87256_851_1_46 (ec87256_851_1_422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_573 p ec87256_851_1_46 (ec87256_851_1_331 p) (ec87256_851_1_422 p) (ec87256_851_1_568 p)

private theorem ec87256_851_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) ec87256_851_1_49 (ec87256_851_1_431 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_579 p ec87256_851_1_49 (ec87256_851_1_332 p) (ec87256_851_1_431 p) (ec87256_851_1_587 p)

private theorem ec87256_851_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 ec87256_851_1_21 ec87256_851_1_224 :=
  ec87256_851_1_469 ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224 ec87256_851_1_602

private theorem ec87256_851_1_617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_45 ec87256_851_1_326 :=
  ec87256_851_1_452 ec87256_851_1_45 ec87256_851_1_27 ec87256_851_1_326 ec87256_851_1_597

private theorem ec87256_851_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) ec87256_851_1_8 ec87256_851_1_185 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_459 p ec87256_851_1_8 ec87256_851_1_319 ec87256_851_1_185 (ec87256_851_1_598 p)

private theorem ec87256_851_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) ec87256_851_1_22 ec87256_851_1_214 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_473 p ec87256_851_1_22 (ec87256_851_1_328 p) ec87256_851_1_214 (ec87256_851_1_601 p)

private theorem ec87256_851_1_620 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 ec87256_851_1_0 ec87256_851_1_229 :=
  ec87256_851_1_471 ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229 ec87256_851_1_599

private theorem ec87256_851_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) ec87256_851_1_14 ec87256_851_1_203 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_492 p ec87256_851_1_14 (ec87256_851_1_328 p) ec87256_851_1_203 (ec87256_851_1_600 p)

private theorem ec87256_851_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) ec87256_851_1_6 ec87256_851_1_239 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_488 p ec87256_851_1_6 (ec87256_851_1_330 p) ec87256_851_1_239 (ec87256_851_1_603 p)

private theorem ec87256_851_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_446 p) ec87256_851_1_24 ec87256_851_1_217 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_513 p ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217 (ec87256_851_1_606 p)

private theorem ec87256_851_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) ec87256_851_1_10 ec87256_851_1_186 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_521 p ec87256_851_1_10 (ec87256_851_1_347 p) ec87256_851_1_186 (ec87256_851_1_608 p)

private theorem ec87256_851_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) ec87256_851_1_4 ec87256_851_1_247 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_527 p ec87256_851_1_4 (ec87256_851_1_346 p) ec87256_851_1_247 (ec87256_851_1_607 p)

private theorem ec87256_851_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) ec87256_851_1_18 ec87256_851_1_245 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_534 p ec87256_851_1_18 (ec87256_851_1_355 p) ec87256_851_1_245 (ec87256_851_1_609 p)

private theorem ec87256_851_1_627 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 ec87256_851_1_9 ec87256_851_1_134 :=
  ec87256_851_1_452 ec87256_851_1_9 ec87256_851_1_66 ec87256_851_1_134 ec87256_851_1_617

private theorem ec87256_851_1_628 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_851_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_133 ec87256_851_1_9) :=
  ec87256_851_1_454 ec87256_851_1_9 ec87256_851_1_66 ec87256_851_1_134 ec87256_851_1_617

private theorem ec87256_851_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_851_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_85 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_460 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec87256_851_1_618 p)

private theorem ec87256_851_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) ec87256_851_1_25 ec87256_851_1_199 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_548 p ec87256_851_1_25 (ec87256_851_1_330 p) ec87256_851_1_199 (ec87256_851_1_610 p)

private theorem ec87256_851_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 (ec87256_851_1_543 p) ec87256_851_1_15 ec87256_851_1_196 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_563 p ec87256_851_1_15 (ec87256_851_1_82 p) ec87256_851_1_196 (ec87256_851_1_612 p)

private theorem ec87256_851_1_632 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec87256_851_1_73 ec87256_851_1_541 ec87256_851_1_15 ec87256_851_1_196 :=
  ec87256_851_1_556 ec87256_851_1_15 ec87256_851_1_414 ec87256_851_1_196 ec87256_851_1_611

private theorem ec87256_851_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) ec87256_851_1_20 ec87256_851_1_210 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_573 p ec87256_851_1_20 (ec87256_851_1_347 p) ec87256_851_1_210 (ec87256_851_1_614 p)

private theorem ec87256_851_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) ec87256_851_1_5 ec87256_851_1_197 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_577 p ec87256_851_1_5 (ec87256_851_1_346 p) ec87256_851_1_197 (ec87256_851_1_613 p)

private theorem ec87256_851_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1577058308) ec87256_851_1_92 (ec87256_851_1_546 p) ec87256_851_1_24 ec87256_851_1_217 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_579 p ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217 (ec87256_851_1_615 p)

private theorem ec87256_851_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)) ec87256_851_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_90 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_532 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231610454164132331520000000)) (ec87256_851_1_626 p)

private theorem ec87256_851_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)) ec87256_851_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_74 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_549 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec87256_851_1_630 p)

private theorem ec87256_851_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)) ec87256_851_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_79 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_578 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 876174119010308)) (ec87256_851_1_634 p)

private theorem ec87256_851_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)) ec87256_851_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_78 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_567 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec87256_851_1_633 p)

private theorem ec87256_851_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_455 (Nat.add ec87256_851_1_415 ec87256_851_1_593) (Bool.or Bool.true Bool.true) :=
  ec87256_851_1_464 ec87256_851_1_415 ec87256_851_1_593 Bool.true Bool.true (ec87256_851_1_465 ec87256_851_1_406 Bool.true (nat_lit 12799) (ec87256_851_1_461 ec87256_851_1_93 ec87256_851_1_67 ec87256_851_1_312 ec87256_851_1_320 (ec87256_851_1_559 (nat_lit 69) ec87256_851_1_628) (ec87256_851_1_467 ec87256_851_1_32 ec87256_851_1_317 (nat_lit 100) (ec87256_851_1_453 ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401 ec87256_851_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440 (Nat.add ec87256_851_1_360 ec87256_851_1_382) ec87256_851_1_93 ec87256_851_1_67 (Nat.mul (nat_lit 69) ec87256_851_1_165) (Nat.mul (nat_lit 100) ec87256_851_1_270) (ec87256_851_1_504 ec87256_851_1_66 ec87256_851_1_165 (nat_lit 69) (ec87256_851_1_477 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec87256_851_1_620)) (ec87256_851_1_499 ec87256_851_1_32 ec87256_851_1_270 (nat_lit 100) (ec87256_851_1_493 ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412 ec87256_851_1_482)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_484 ec87256_851_1_360 ec87256_851_1_382 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_484 ec87256_851_1_93 ec87256_851_1_339 ec87256_851_1_227 ec87256_851_1_266 (ec87256_851_1_499 ec87256_851_1_66 ec87256_851_1_170 (nat_lit 69) (ec87256_851_1_493 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec87256_851_1_620)) (ec87256_851_1_504 ec87256_851_1_329 ec87256_851_1_213 (nat_lit 100) (ec87256_851_1_477 ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229 ec87256_851_1_599)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_484 ec87256_851_1_363 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_484 ec87256_851_1_329 ec87256_851_1_32 ec87256_851_1_232 ec87256_851_1_288 (ec87256_851_1_493 ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229 ec87256_851_1_599) (ec87256_851_1_477 ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412 ec87256_851_1_482) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec87256_851_1_464 ec87256_851_1_404 ec87256_851_1_445 Bool.true Bool.false (ec87256_851_1_465 ec87256_851_1_390 Bool.true (nat_lit 99) (ec87256_851_1_461 ec87256_851_1_101 ec87256_851_1_64 ec87256_851_1_306 ec87256_851_1_273 (ec87256_851_1_559 (nat_lit 20493) ec87256_851_1_628) (ec87256_851_1_467 ec87256_851_1_31 ec87256_851_1_244 (nat_lit 1280) (ec87256_851_1_453 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec87256_851_1_627)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399 (Nat.add ec87256_851_1_402 ec87256_851_1_381) ec87256_851_1_101 ec87256_851_1_64 (Nat.mul (nat_lit 20493) ec87256_851_1_194) (Nat.mul (nat_lit 1280) ec87256_851_1_154) (ec87256_851_1_433 ec87256_851_1_66 ec87256_851_1_194 (nat_lit 20493) (ec87256_851_1_420 ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155 ec87256_851_1_596)) (ec87256_851_1_432 ec87256_851_1_31 ec87256_851_1_154 (nat_lit 1280) (ec87256_851_1_428 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec87256_851_1_604)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_426 ec87256_851_1_402 ec87256_851_1_381 Bool.true Bool.false (ec87256_851_1_430 ec87256_851_1_389 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_426 ec87256_851_1_101 ec87256_851_1_69 ec87256_851_1_262 ec87256_851_1_315 (ec87256_851_1_432 ec87256_851_1_66 ec87256_851_1_249 (nat_lit 20493) (ec87256_851_1_428 ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155 ec87256_851_1_596)) (ec87256_851_1_433 ec87256_851_1_28 ec87256_851_1_259 (nat_lit 12800) (ec87256_851_1_420 ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325 ec87256_851_1_427)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442 (Nat.add ec87256_851_1_398 ec87256_851_1_403) ec87256_851_1_101 ec87256_851_1_69 (Nat.mul (nat_lit 20493) ec87256_851_1_173) (Nat.mul (nat_lit 12800) ec87256_851_1_237) (ec87256_851_1_502 ec87256_851_1_66 ec87256_851_1_173 (nat_lit 20493) (ec87256_851_1_474 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec87256_851_1_616)) (ec87256_851_1_500 ec87256_851_1_28 ec87256_851_1_237 (nat_lit 12800) (ec87256_851_1_487 ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224 ec87256_851_1_602)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_476 ec87256_851_1_398 ec87256_851_1_403 Bool.true Bool.false (ec87256_851_1_497 ec87256_851_1_370 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_476 ec87256_851_1_93 ec87256_851_1_339 ec87256_851_1_236 ec87256_851_1_309 (ec87256_851_1_500 ec87256_851_1_66 ec87256_851_1_142 (nat_lit 69) (ec87256_851_1_487 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec87256_851_1_616)) (ec87256_851_1_502 ec87256_851_1_329 ec87256_851_1_254 (nat_lit 100) (ec87256_851_1_474 ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327 ec87256_851_1_494)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec87256_851_1_497 ec87256_851_1_391 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec87256_851_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_851_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_851_1_28) ec87256_851_1_304 ec87256_851_1_278 (ec87256_851_1_500 ec87256_851_1_329 ec87256_851_1_263 (nat_lit 594) (ec87256_851_1_487 ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327 ec87256_851_1_494)) (ec87256_851_1_502 ec87256_851_1_28 ec87256_851_1_230 (nat_lit 256) (ec87256_851_1_474 ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224 ec87256_851_1_602)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec87256_851_1_430 ec87256_851_1_358 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_851_1_28) ec87256_851_1_31 ec87256_851_1_301 ec87256_851_1_167 (ec87256_851_1_432 ec87256_851_1_28 ec87256_851_1_257 (nat_lit 10) (ec87256_851_1_428 ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325 ec87256_851_1_427)) (ec87256_851_1_420 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec87256_851_1_604) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec87256_851_1_465 ec87256_851_1_438 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_851_1_62 ec87256_851_1_31) ec87256_851_1_27 ec87256_851_1_400 ec87256_851_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec87256_851_1_455 ec87256_851_1_62 ec87256_851_1_31 ec87256_851_1_321 ec87256_851_1_225 (ec87256_851_1_468 ec87256_851_1_32 ec87256_851_1_316 (nat_lit 10) (ec87256_851_1_454 ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401 ec87256_851_1_456)) (ec87256_851_1_454 (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec87256_851_1_627)) (ec87256_851_1_453 ec87256_851_1_45 ec87256_851_1_27 ec87256_851_1_326 ec87256_851_1_597) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec87256_851_1_641 :
    @LT.lt Real Real.instLT ec87256_851_1_124 ec87256_851_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437 (Nat.add ec87256_851_1_415 ec87256_851_1_593) ec87256_851_1_124 ec87256_851_1_68 (Nat.mul (nat_lit 5865) ec87256_851_1_285) (Nat.mul (nat_lit 256) ec87256_851_1_311) (ec87256_851_1_467 ec87256_851_1_66 ec87256_851_1_285 (nat_lit 5865) (ec87256_851_1_453 ec87256_851_1_9 ec87256_851_1_66 ec87256_851_1_134 ec87256_851_1_617)) (ec87256_851_1_468 ec87256_851_1_27 ec87256_851_1_311 (nat_lit 256) (ec87256_851_1_454 ec87256_851_1_45 ec87256_851_1_27 ec87256_851_1_326 ec87256_851_1_597)) (nat_lit 499) ((by decide +kernel)) ec87256_851_1_640

private theorem ec87256_851_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_554 (Nat.add ec87256_851_1_198 ec87256_851_1_298) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_554 ec87256_851_1_124 ec87256_851_1_68 ec87256_851_1_198 ec87256_851_1_298 (ec87256_851_1_561 ec87256_851_1_66 ec87256_851_1_160 (nat_lit 5865) (ec87256_851_1_557 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec87256_851_1_632)) (ec87256_851_1_560 ec87256_851_1_27 ec87256_851_1_282 (nat_lit 256) (ec87256_851_1_555 ec87256_851_1_34 ec87256_851_1_27 ec87256_851_1_450 ec87256_851_1_558)) ec87256_851_1_641

private theorem ec87256_851_1_643 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_554 ec87256_851_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_554 (Nat.add ec87256_851_1_372 ec87256_851_1_388) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_554 ec87256_851_1_372 ec87256_851_1_388 Bool.true Bool.false ec87256_851_1_642

private theorem ec87256_851_1_644 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec87256_851_1_554 (Nat.add ec87256_851_1_372 ec87256_851_1_388) (Bool.or Bool.true Bool.false) :=
  ec87256_851_1_643 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_554 ec87256_851_1_361 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_554 ec87256_851_1_27 ec87256_851_1_414 ec87256_851_1_265 ec87256_851_1_218 (ec87256_851_1_557 ec87256_851_1_34 ec87256_851_1_27 ec87256_851_1_450 ec87256_851_1_558) (ec87256_851_1_555 ec87256_851_1_15 ec87256_851_1_414 ec87256_851_1_196 ec87256_851_1_611) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec87256_851_1_408 Bool.false (nat_lit 10000000000) (nat_lit 1) ec87256_851_1_392)))

private theorem ec87256_851_1_645 :
    @LT.lt Real Real.instLT ec87256_851_1_124 ec87256_851_1_424 :=
  ec87256_851_1_176 ec87256_851_1_541 ec87256_851_1_463 ec87256_851_1_124 ec87256_851_1_424 ec87256_851_1_223 ec87256_851_1_296 (ec87256_851_1_560 ec87256_851_1_66 ec87256_851_1_171 (nat_lit 5865) (ec87256_851_1_555 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec87256_851_1_632)) (ec87256_851_1_561 ec87256_851_1_414 ec87256_851_1_209 (nat_lit 256) (ec87256_851_1_557 ec87256_851_1_15 ec87256_851_1_414 ec87256_851_1_196 ec87256_851_1_611)) (nat_lit 0) ((by decide +kernel)) ec87256_851_1_644

private theorem ec87256_851_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_564 p) (Nat.add ec87256_851_1_198 ec87256_851_1_298) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_564 p) ec87256_851_1_124 ec87256_851_1_424 ec87256_851_1_198 ec87256_851_1_298 (ec87256_851_1_572 p ec87256_851_1_66 ec87256_851_1_160 (nat_lit 5865) (ec87256_851_1_566 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec87256_851_1_631 p))) (ec87256_851_1_576 p ec87256_851_1_414 ec87256_851_1_282 (nat_lit 256) (ec87256_851_1_562 p ec87256_851_1_34 ec87256_851_1_414 (ec87256_851_1_338 p) (ec87256_851_1_565 p))) ec87256_851_1_645

private theorem ec87256_851_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_564 p) ec87256_851_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_564 p) (Nat.add ec87256_851_1_372 ec87256_851_1_388) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_564 p) ec87256_851_1_372 ec87256_851_1_388 Bool.true Bool.false (ec87256_851_1_646 p)

private theorem ec87256_851_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_564 p) (Nat.add ec87256_851_1_372 ec87256_851_1_388) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_647 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_564 p) ec87256_851_1_361 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_851_1_564 p) ec87256_851_1_414 (ec87256_851_1_82 p) ec87256_851_1_265 ec87256_851_1_218 (ec87256_851_1_566 p ec87256_851_1_34 ec87256_851_1_414 (ec87256_851_1_338 p) (ec87256_851_1_565 p)) (ec87256_851_1_562 p ec87256_851_1_15 (ec87256_851_1_82 p) ec87256_851_1_196 (ec87256_851_1_612 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec87256_851_1_408 (ec87256_851_1_54 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447 (Nat.add ec87256_851_1_252 ec87256_851_1_324) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_851_1_408 (nat_lit 0) (ec87256_851_1_70 ec87256_851_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec87256_851_1_509) (ec87256_851_1_506 ec87256_851_1_2 ec87256_851_1_408 ec87256_851_1_195 ec87256_851_1_507) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_851_1_509 ec87256_851_1_252 ec87256_851_1_324 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_851_1_509 ec87256_851_1_151 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_851_1_509 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_851_1_66 (nat_lit 0) ec87256_851_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec87256_851_1_509) (ec87256_851_1_508 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_851_1_605) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_851_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec87256_851_1_66) ec87256_851_1_408 ec87256_851_1_156 ec87256_851_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_851_1_509 ec87256_851_1_66 ec87256_851_1_72 (nat_lit 10000000000) (ec87256_851_1_506 (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_851_1_605)) (ec87256_851_1_508 ec87256_851_1_2 ec87256_851_1_408 ec87256_851_1_195 ec87256_851_1_507) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec87256_851_1_408 ec87256_851_1_66 Bool.false (nat_lit 10000000000) (nat_lit 0) ec87256_851_1_392)))))))

private theorem ec87256_851_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_851_1_124 (ec87256_851_1_146 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_176 (ec87256_851_1_543 p) ec87256_851_1_463 ec87256_851_1_124 (ec87256_851_1_146 p) ec87256_851_1_223 ec87256_851_1_296 (ec87256_851_1_576 p ec87256_851_1_66 ec87256_851_1_171 (nat_lit 5865) (ec87256_851_1_562 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec87256_851_1_631 p))) (ec87256_851_1_572 p (ec87256_851_1_82 p) ec87256_851_1_209 (nat_lit 256) (ec87256_851_1_566 p ec87256_851_1_15 (ec87256_851_1_82 p) ec87256_851_1_196 (ec87256_851_1_612 p))) (nat_lit 0) ((by decide +kernel)) (ec87256_851_1_648 p)

private theorem ec87256_851_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) (Nat.add ec87256_851_1_222 ec87256_851_1_305) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_518 p) ec87256_851_1_124 (ec87256_851_1_146 p) ec87256_851_1_222 ec87256_851_1_305 (ec87256_851_1_529 p ec87256_851_1_66 ec87256_851_1_136 (nat_lit 5865) (ec87256_851_1_519 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec87256_851_1_624 p))) (ec87256_851_1_530 p (ec87256_851_1_82 p) ec87256_851_1_274 (nat_lit 256) (ec87256_851_1_526 p ec87256_851_1_44 (ec87256_851_1_82 p) (ec87256_851_1_419 p) (ec87256_851_1_524 p))) (ec87256_851_1_649 p)

private theorem ec87256_851_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) (Nat.mul (Nat.succ (nat_lit 299)) ec87256_851_1_376) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_537 p ec87256_851_1_376 Bool.true (nat_lit 299) (ec87256_851_1_650 p)

private theorem ec87256_851_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) ec87256_851_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) (Nat.add ec87256_851_1_395 ec87256_851_1_393) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_518 p) ec87256_851_1_395 ec87256_851_1_393 Bool.true Bool.false (ec87256_851_1_651 p)

private theorem ec87256_851_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_518 p) (Nat.add ec87256_851_1_395 ec87256_851_1_393) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_652 p (ec87256_851_1_537 p ec87256_851_1_377 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_851_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_851_1_82 p)) (ec87256_851_1_347 p) ec87256_851_1_313 ec87256_851_1_215 (ec87256_851_1_529 p (ec87256_851_1_82 p) ec87256_851_1_284 (nat_lit 300) (ec87256_851_1_519 p ec87256_851_1_44 (ec87256_851_1_82 p) (ec87256_851_1_419 p) (ec87256_851_1_524 p))) (ec87256_851_1_526 p ec87256_851_1_10 (ec87256_851_1_347 p) ec87256_851_1_186 (ec87256_851_1_608 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_851_1_54 p) ec87256_851_1_56 ((by decide +kernel))).2.2.1))

private theorem ec87256_851_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_851_1_105 (ec87256_851_1_367 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p) (Nat.add ec87256_851_1_395 ec87256_851_1_393) ec87256_851_1_105 (ec87256_851_1_367 p) (Nat.mul (nat_lit 439875) ec87256_851_1_175) (Nat.mul (nat_lit 64) ec87256_851_1_235) (ec87256_851_1_530 p ec87256_851_1_66 ec87256_851_1_175 (nat_lit 439875) (ec87256_851_1_526 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec87256_851_1_624 p))) (ec87256_851_1_529 p (ec87256_851_1_347 p) ec87256_851_1_235 (nat_lit 64) (ec87256_851_1_519 p ec87256_851_1_10 (ec87256_851_1_347 p) ec87256_851_1_186 (ec87256_851_1_608 p))) (nat_lit 3) ((by decide +kernel)) (ec87256_851_1_653 p)

private theorem ec87256_851_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) (Nat.add ec87256_851_1_234 ec87256_851_1_261) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_586 p ec87256_851_1_105 (ec87256_851_1_367 p) ec87256_851_1_234 ec87256_851_1_261 (ec87256_851_1_580 p ec87256_851_1_66 ec87256_851_1_149 (nat_lit 439875) (ec87256_851_1_574 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec87256_851_1_633 p))) (ec87256_851_1_590 p (ec87256_851_1_347 p) ec87256_851_1_221 (nat_lit 64) (ec87256_851_1_567 p ec87256_851_1_20 (ec87256_851_1_347 p) ec87256_851_1_210 (ec87256_851_1_614 p))) (ec87256_851_1_654 p)

private theorem ec87256_851_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec87256_851_1_354) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_582 p ec87256_851_1_354 Bool.true (nat_lit 65535) (ec87256_851_1_655 p)

private theorem ec87256_851_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) ec87256_851_1_435 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) (Nat.add ec87256_851_1_383 ec87256_851_1_435) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_570 p) ec87256_851_1_383 ec87256_851_1_435 Bool.true Bool.true (ec87256_851_1_656 p)

private theorem ec87256_851_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_570 p) (Nat.add ec87256_851_1_383 ec87256_851_1_435) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_657 p (ec87256_851_1_582 p ec87256_851_1_416 Bool.true (nat_lit 63) (ec87256_851_1_586 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_851_1_347 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_851_1_331 p) ec87256_851_1_119) ec87256_851_1_287 ec87256_851_1_353 (ec87256_851_1_580 p (ec87256_851_1_347 p) ec87256_851_1_191 (nat_lit 65536) (ec87256_851_1_574 p ec87256_851_1_20 (ec87256_851_1_347 p) ec87256_851_1_210 (ec87256_851_1_614 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_851_1_570 p) (ec87256_851_1_331 p) ec87256_851_1_119 ec87256_851_1_271 ec87256_851_1_189 (ec87256_851_1_567 p ec87256_851_1_46 (ec87256_851_1_331 p) (ec87256_851_1_422 p) (ec87256_851_1_568 p)) (ec87256_851_1_594 p (nat_lit 1048576) (ec87256_851_1_639 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_851_1_331 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_851_1_54 p) ec87256_851_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)))

private theorem ec87256_851_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_851_1_116 (ec87256_851_1_331 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p) (Nat.add ec87256_851_1_383 ec87256_851_1_435) ec87256_851_1_116 (ec87256_851_1_331 p) (Nat.mul (nat_lit 449383424) ec87256_851_1_144) (ec87256_851_1_98 ec87256_851_1_46) (ec87256_851_1_594 p (nat_lit 449383424) (ec87256_851_1_639 p)) (ec87256_851_1_574 p ec87256_851_1_46 (ec87256_851_1_331 p) (ec87256_851_1_422 p) (ec87256_851_1_568 p)) (nat_lit 63) ((by decide +kernel)) (ec87256_851_1_658 p)

private theorem ec87256_851_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_851_1_331 p) (ec87256_851_1_355 p) → @LT.lt Real Real.instLT ec87256_851_1_116 (ec87256_851_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec87256_851_1_116 (ec87256_851_1_331 p) (ec87256_851_1_355 p) (ec87256_851_1_659 p)

private theorem ec87256_851_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec87256_851_1_116 (ec87256_851_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_660 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec87256_851_1_355 p) (ec87256_851_1_331 p) (ec87256_851_1_343 p).2)

private theorem ec87256_851_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) (Nat.add ec87256_851_1_216 ec87256_851_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_542 p ec87256_851_1_116 (ec87256_851_1_355 p) ec87256_851_1_216 ec87256_851_1_184 (ec87256_851_1_539 p ec87256_851_1_66 ec87256_851_1_166 (nat_lit 449383424) (ec87256_851_1_528 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231610454164132331520000000)) (ec87256_851_1_626 p))) (ec87256_851_1_532 p ec87256_851_1_18 (ec87256_851_1_355 p) ec87256_851_1_245 (ec87256_851_1_609 p)) (ec87256_851_1_661 p)

private theorem ec87256_851_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_851_1_531 p) (Nat.mul (Nat.succ (nat_lit 128849018879999999)) ec87256_851_1_342) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_540 p ec87256_851_1_342 Bool.true (nat_lit 128849018879999999) (ec87256_851_1_662 p)

private theorem ec87256_851_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Nat instLENat ec87256_851_1_53 (OAI.NumberTheory.ABC.Effective.Params.q p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Nat instLENat ec87256_851_1_53 (OAI.NumberTheory.ABC.Effective.Params.q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p) (Nat.add ec87256_851_1_449 ec87256_851_1_436) (ec87256_851_1_538 p ec87256_851_1_449 ec87256_851_1_436 Bool.true Bool.true (ec87256_851_1_538 p ec87256_851_1_371 ec87256_851_1_366 Bool.true Bool.true (ec87256_851_1_542 p (ec87256_851_1_180 p) ec87256_851_1_108 ec87256_851_1_310 ec87256_851_1_240 (ec87256_851_1_539 p (ec87256_851_1_91 p) ec87256_851_1_289 (nat_lit 128849018880000000) (ec87256_851_1_528 p ec87256_851_1_55 (ec87256_851_1_91 p) (ec87256_851_1_429 p) (ec87256_851_1_536 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_531 p) ec87256_851_1_66 ec87256_851_1_174 (nat_lit 206158431256577) (ec87256_851_1_636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p) (Nat.add ec87256_851_1_351 ec87256_851_1_396) (ec87256_851_1_180 p) ec87256_851_1_108 (Nat.mul (nat_lit 128849018880000000) ec87256_851_1_283) (Nat.mul (nat_lit 206158431256577) ec87256_851_1_135) (ec87256_851_1_533 p (ec87256_851_1_91 p) ec87256_851_1_283 (nat_lit 128849018880000000) (ec87256_851_1_523 p ec87256_851_1_40 (ec87256_851_1_91 p) (ec87256_851_1_423 p) (ec87256_851_1_520 p))) (ec87256_851_1_535 p ec87256_851_1_66 ec87256_851_1_135
    (nat_lit 206158431256577) (ec87256_851_1_517 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516272248852578308)) (ec87256_851_1_625 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_522 p) ec87256_851_1_351 ec87256_851_1_396 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_522 p) (ec87256_851_1_368 p) ec87256_851_1_108 ec87256_851_1_290 ec87256_851_1_187 (ec87256_851_1_535 p (ec87256_851_1_346 p) ec87256_851_1_219 (nat_lit 12884901888000) (ec87256_851_1_517 p ec87256_851_1_4 (ec87256_851_1_346 p) ec87256_851_1_247 (ec87256_851_1_607 p))) (ec87256_851_1_533 p ec87256_851_1_66 ec87256_851_1_147 (nat_lit 206158431256577) (ec87256_851_1_523 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516272248852578308)) (ec87256_851_1_625 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p) (Nat.add ec87256_851_1_379 ec87256_851_1_434) (ec87256_851_1_368 p) ec87256_851_1_108 (Nat.mul (nat_lit 12884901888000) ec87256_851_1_231) (Nat.mul (nat_lit 206158431256577) ec87256_851_1_158) (ec87256_851_1_581 p (ec87256_851_1_346 p) ec87256_851_1_231 (nat_lit 12884901888000) (ec87256_851_1_578 p ec87256_851_1_5 (ec87256_851_1_346 p) ec87256_851_1_197 (ec87256_851_1_613 p))) (ec87256_851_1_589 p ec87256_851_1_66 ec87256_851_1_158
    (nat_lit 206158431256577) (ec87256_851_1_575 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 876174119010308)) (ec87256_851_1_634 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_571 p) ec87256_851_1_379 ec87256_851_1_434 Bool.true Bool.true (ec87256_851_1_583 p (ec87256_851_1_345 p) ec87256_851_1_111 ec87256_851_1_299 ec87256_851_1_190 (ec87256_851_1_589 p (ec87256_851_1_332 p) ec87256_851_1_269 (nat_lit 196608000) (ec87256_851_1_575 p ec87256_851_1_59 (ec87256_851_1_332 p) (ec87256_851_1_421 p) (ec87256_851_1_569 p))) (ec87256_851_1_595 p (nat_lit 1048577) (ec87256_851_1_638 p)) (ec87256_851_1_157 (ec87256_851_1_546 p) (Nat.add ec87256_851_1_350 ec87256_851_1_387) (ec87256_851_1_345 p) ec87256_851_1_111 (Nat.mul (nat_lit 196608000) ec87256_851_1_255) ec87256_851_1_193 (ec87256_851_1_592 p (ec87256_851_1_332 p) ec87256_851_1_255 (nat_lit 196608000) (ec87256_851_1_588 p ec87256_851_1_49 (ec87256_851_1_332 p) (ec87256_851_1_431 p) (ec87256_851_1_587 p))) (ec87256_851_1_591 p ec87256_851_1_66 ec87256_851_1_181 (nat_lit 1048577) (ec87256_851_1_585 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1577058308)) (ec87256_851_1_635 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_584 p) ec87256_851_1_350 ec87256_851_1_387 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842
    (ec87256_851_1_584 p) (ec87256_851_1_369 p) ec87256_851_1_111 ec87256_851_1_256 ec87256_851_1_206 (ec87256_851_1_591 p (ec87256_851_1_357 p) ec87256_851_1_208 (nat_lit 196608000) (ec87256_851_1_585 p ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217 (ec87256_851_1_615 p))) (ec87256_851_1_592 p ec87256_851_1_66 ec87256_851_1_139 (nat_lit 1048577) (ec87256_851_1_588 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1577058308)) (ec87256_851_1_635 p))) (ec87256_851_1_157 (ec87256_851_1_446 p) (Nat.add ec87256_851_1_373 ec87256_851_1_384) (ec87256_851_1_369 p) ec87256_851_1_111 (Nat.mul (nat_lit 196608000) ec87256_851_1_250) ec87256_851_1_193 (ec87256_851_1_515 p (ec87256_851_1_357 p) ec87256_851_1_250 (nat_lit 196608000) (ec87256_851_1_511 p ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217 (ec87256_851_1_606 p))) (ec87256_851_1_516 p ec87256_851_1_66 ec87256_851_1_181 (nat_lit 1048577) (ec87256_851_1_510 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1577058308)) (ec87256_851_1_623 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_512 p) ec87256_851_1_373 ec87256_851_1_384 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_512 p) (ec87256_851_1_63 p) ec87256_851_1_111 ec87256_851_1_300 ec87256_851_1_206 (ec87256_851_1_516 p (ec87256_851_1_29 p) ec87256_851_1_293 (nat_lit 196608000)
    (ec87256_851_1_510 p ec87256_851_1_49 (ec87256_851_1_29 p) (ec87256_851_1_431 p) (ec87256_851_1_514 p))) (ec87256_851_1_515 p ec87256_851_1_66 ec87256_851_1_139 (nat_lit 1048577) (ec87256_851_1_511 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1577058308)) (ec87256_851_1_623 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p) (Nat.add ec87256_851_1_364 ec87256_851_1_397) (ec87256_851_1_63 p) ec87256_851_1_111 (Nat.mul (nat_lit 196608000) ec87256_851_1_268) (Nat.mul (nat_lit 1048577) ec87256_851_1_178) (ec87256_851_1_496 p (ec87256_851_1_29 p) ec87256_851_1_268 (nat_lit 196608000) (ec87256_851_1_491 p ec87256_851_1_41 (ec87256_851_1_29 p) (ec87256_851_1_413 p) (ec87256_851_1_478 p))) (ec87256_851_1_495 p ec87256_851_1_66 ec87256_851_1_178 (nat_lit 1048577) (ec87256_851_1_475 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 791412740)) (ec87256_851_1_621 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_485 p) ec87256_851_1_364 ec87256_851_1_397 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_485 p) (ec87256_851_1_341 p) ec87256_851_1_111 ec87256_851_1_294 ec87256_851_1_211 (ec87256_851_1_495 p (ec87256_851_1_328 p) ec87256_851_1_204 (nat_lit 196608) (ec87256_851_1_475 p ec87256_851_1_14 (ec87256_851_1_328 p) ec87256_851_1_203
    (ec87256_851_1_600 p))) (ec87256_851_1_496 p ec87256_851_1_66 ec87256_851_1_140 (nat_lit 1048577) (ec87256_851_1_491 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 791412740)) (ec87256_851_1_621 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p) (Nat.add ec87256_851_1_375 ec87256_851_1_386) (ec87256_851_1_341 p) ec87256_851_1_111 (Nat.mul (nat_lit 196608) ec87256_851_1_243) (Nat.mul (nat_lit 1048577) ec87256_851_1_159) (ec87256_851_1_503 p (ec87256_851_1_328 p) ec87256_851_1_243 (nat_lit 196608) (ec87256_851_1_470 p ec87256_851_1_22 (ec87256_851_1_328 p) ec87256_851_1_214 (ec87256_851_1_601 p))) (ec87256_851_1_501 p ec87256_851_1_66 ec87256_851_1_159 (nat_lit 1048577) (ec87256_851_1_480 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5767172)) (ec87256_851_1_619 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_489 p) ec87256_851_1_375 ec87256_851_1_386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_489 p) (ec87256_851_1_61 p) ec87256_851_1_111 ec87256_851_1_308 ec87256_851_1_233 (ec87256_851_1_501 p (ec87256_851_1_30 p) ec87256_851_1_258 (nat_lit 196608) (ec87256_851_1_480 p ec87256_851_1_42 (ec87256_851_1_30 p) (ec87256_851_1_410 p) (ec87256_851_1_490 p))) (ec87256_851_1_503 p ec87256_851_1_66 ec87256_851_1_141
    (nat_lit 1048577) (ec87256_851_1_470 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5767172)) (ec87256_851_1_619 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p) (Nat.add ec87256_851_1_349 ec87256_851_1_394) (ec87256_851_1_61 p) ec87256_851_1_111 (Nat.mul (nat_lit 196608) ec87256_851_1_276) (Nat.mul (nat_lit 1048577) ec87256_851_1_177) (ec87256_851_1_498 p (ec87256_851_1_30 p) ec87256_851_1_276 (nat_lit 196608) (ec87256_851_1_472 p ec87256_851_1_47 (ec87256_851_1_30 p) (ec87256_851_1_409 p) (ec87256_851_1_483 p))) (ec87256_851_1_505 p ec87256_851_1_66 ec87256_851_1_177 (nat_lit 1048577) (ec87256_851_1_479 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5242884)) (ec87256_851_1_622 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_486 p) ec87256_851_1_349 ec87256_851_1_394 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_486 p) (ec87256_851_1_340 p) ec87256_851_1_111 ec87256_851_1_295 ec87256_851_1_205 (ec87256_851_1_505 p (ec87256_851_1_330 p) ec87256_851_1_228 (nat_lit 65536) (ec87256_851_1_479 p ec87256_851_1_6 (ec87256_851_1_330 p) ec87256_851_1_239 (ec87256_851_1_603 p))) (ec87256_851_1_498 p ec87256_851_1_66 ec87256_851_1_164 (nat_lit 1048577) (ec87256_851_1_472 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 5242884)) (ec87256_851_1_622 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p) (Nat.add ec87256_851_1_336 ec87256_851_1_417) (ec87256_851_1_340 p) ec87256_851_1_111 (Nat.mul (nat_lit 65536) ec87256_851_1_202) (Nat.mul (nat_lit 1048577) ec87256_851_1_168) (ec87256_851_1_553 p (ec87256_851_1_330 p) ec87256_851_1_202 (nat_lit 65536) (ec87256_851_1_549 p ec87256_851_1_25 (ec87256_851_1_330 p) ec87256_851_1_199 (ec87256_851_1_610 p))) (ec87256_851_1_552 p ec87256_851_1_66 ec87256_851_1_168 (nat_lit 1048577) (ec87256_851_1_550 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec87256_851_1_630 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_551 p) ec87256_851_1_336 ec87256_851_1_417 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_851_1_551 p) (ec87256_851_1_323 p) ec87256_851_1_66 ec87256_851_1_286 ec87256_851_1_143 (ec87256_851_1_550 p ec87256_851_1_39 (ec87256_851_1_323 p) (ec87256_851_1_411 p) (ec87256_851_1_547 p)) (ec87256_851_1_637 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 (ec87256_851_1_323 p) (ec87256_851_1_38 p) ec87256_851_1_66 (ec87256_851_1_26 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p) (Nat.add ec87256_851_1_334 ec87256_851_1_405) (ec87256_851_1_38 p) ec87256_851_1_66
    (ec87256_851_1_121 ec87256_851_1_37) ec87256_851_1_137 (ec87256_851_1_462 p ec87256_851_1_37 (ec87256_851_1_38 p) ec87256_851_1_407 (ec87256_851_1_458 p)) (ec87256_851_1_629 p) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_851_1_466 p) ec87256_851_1_334 ec87256_851_1_405 Bool.false Bool.false (ec87256_851_1_481 p ec87256_851_1_319 ec87256_851_1_95 ec87256_851_1_226 ec87256_851_1_241 (ec87256_851_1_460 p ec87256_851_1_8 ec87256_851_1_319 ec87256_851_1_185 (ec87256_851_1_598 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_851_1_466 p) ec87256_851_1_66 ec87256_851_1_179 (nat_lit 2) (ec87256_851_1_462 p (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec87256_851_1_618 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec87256_851_1_319 ec87256_851_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec87256_851_1_319 ec87256_851_1_66 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))))) (ec87256_851_1_481 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_851_1_38 p) ec87256_851_1_66) ec87256_851_1_319 ec87256_851_1_335 ec87256_851_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec87256_851_1_466 p) (ec87256_851_1_38 p) ec87256_851_1_66 ec87256_851_1_291 ec87256_851_1_137 (ec87256_851_1_460 p ec87256_851_1_37 (ec87256_851_1_38 p) ec87256_851_1_407
    (ec87256_851_1_458 p)) (ec87256_851_1_629 p)) (ec87256_851_1_462 p ec87256_851_1_8 ec87256_851_1_319 ec87256_851_1_185 (ec87256_851_1_598 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842 ec87256_851_1_53 (OAI.NumberTheory.ABC.Effective.Params.q p) h).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_851_1_551 p) (ec87256_851_1_340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_851_1_323 p) ec87256_851_1_119) ec87256_851_1_292 ec87256_851_1_356 (ec87256_851_1_552 p (ec87256_851_1_330 p) ec87256_851_1_238 (nat_lit 65536) (ec87256_851_1_550 p ec87256_851_1_25 (ec87256_851_1_330 p) ec87256_851_1_199 (ec87256_851_1_610 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_851_1_551 p) (ec87256_851_1_323 p) ec87256_851_1_119 ec87256_851_1_281 ec87256_851_1_192 (ec87256_851_1_549 p ec87256_851_1_39 (ec87256_851_1_323 p) (ec87256_851_1_411 p) (ec87256_851_1_547 p)) (ec87256_851_1_553 p ec87256_851_1_66 ec87256_851_1_143 (nat_lit 1048576) (ec87256_851_1_637 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_851_1_323 p)).2.1 ((ec87256_851_1_253 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_851_1_322 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_851_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842
    (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_851_1_322 p) (ec87256_851_1_33 p))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_486 p) ec87256_851_1_378 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_851_1_486 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_851_1_30 p)) (ec87256_851_1_330 p) ec87256_851_1_302 ec87256_851_1_242 (ec87256_851_1_505 p (ec87256_851_1_30 p) ec87256_851_1_279 (nat_lit 3) (ec87256_851_1_479 p ec87256_851_1_47 (ec87256_851_1_30 p) (ec87256_851_1_409 p) (ec87256_851_1_483 p))) (ec87256_851_1_472 p ec87256_851_1_6 (ec87256_851_1_330 p) ec87256_851_1_239 (ec87256_851_1_603 p)) (ec87256_851_1_253 p).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_489 p) ec87256_851_1_352 Bool.false (nat_lit 196607) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_851_1_489 p) (ec87256_851_1_328 p) (ec87256_851_1_30 p) ec87256_851_1_212 ec87256_851_1_264 (ec87256_851_1_480 p ec87256_851_1_22 (ec87256_851_1_328 p) ec87256_851_1_214 (ec87256_851_1_601 p)) (ec87256_851_1_470 p ec87256_851_1_42 (ec87256_851_1_30 p) (ec87256_851_1_410 p) (ec87256_851_1_490 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_851_1_322 p) (ec87256_851_1_33 p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842
    (ec87256_851_1_485 p) ec87256_851_1_380 Bool.false (nat_lit 196607) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_851_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_851_1_29 p)) (ec87256_851_1_328 p) ec87256_851_1_303 ec87256_851_1_207 (ec87256_851_1_495 p (ec87256_851_1_29 p) ec87256_851_1_272 (nat_lit 1000) (ec87256_851_1_475 p ec87256_851_1_41 (ec87256_851_1_29 p) (ec87256_851_1_413 p) (ec87256_851_1_478 p))) (ec87256_851_1_491 p ec87256_851_1_14 (ec87256_851_1_328 p) ec87256_851_1_203 (ec87256_851_1_600 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_851_1_36 ((by decide +kernel))).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_512 p) ec87256_851_1_365 Bool.false (nat_lit 196607999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_851_1_512 p) (ec87256_851_1_357 p) (ec87256_851_1_29 p) ec87256_851_1_208 ec87256_851_1_255 (ec87256_851_1_510 p ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217 (ec87256_851_1_606 p)) (ec87256_851_1_511 p ec87256_851_1_49 (ec87256_851_1_29 p) (ec87256_851_1_431 p) (ec87256_851_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_851_1_333 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_851_1_13 p).1 (ec87256_851_1_344 p).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_584 p) ec87256_851_1_362 Bool.false
    (nat_lit 196607999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_851_1_584 p) (ec87256_851_1_332 p) (ec87256_851_1_357 p) ec87256_851_1_293 ec87256_851_1_250 (ec87256_851_1_585 p ec87256_851_1_49 (ec87256_851_1_332 p) (ec87256_851_1_431 p) (ec87256_851_1_587 p)) (ec87256_851_1_588 p ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217 (ec87256_851_1_615 p)) (ec87256_851_1_344 p).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_571 p) ec87256_851_1_418 Bool.true (nat_lit 196607999) (ec87256_851_1_583 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_851_1_346 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_851_1_332 p) ec87256_851_1_119) ec87256_851_1_267 ec87256_851_1_348 (ec87256_851_1_589 p (ec87256_851_1_346 p) ec87256_851_1_200 (nat_lit 65536) (ec87256_851_1_575 p ec87256_851_1_5 (ec87256_851_1_346 p) ec87256_851_1_197 (ec87256_851_1_613 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_851_1_571 p) (ec87256_851_1_332 p) ec87256_851_1_119 ec87256_851_1_280 ec87256_851_1_246 (ec87256_851_1_578 p ec87256_851_1_59 (ec87256_851_1_332 p) (ec87256_851_1_421 p) (ec87256_851_1_569 p)) (ec87256_851_1_595 p (nat_lit 1048576) (ec87256_851_1_638 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_851_1_332 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_851_1_60 p) ec87256_851_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842
    (nat_lit 5000))).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_851_1_522 p) ec87256_851_1_374 Bool.false (nat_lit 12884901887999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_851_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_851_1_91 p)) (ec87256_851_1_346 p) ec87256_851_1_307 ec87256_851_1_188 (ec87256_851_1_535 p (ec87256_851_1_91 p) ec87256_851_1_275 (nat_lit 10000) (ec87256_851_1_517 p ec87256_851_1_40 (ec87256_851_1_91 p) (ec87256_851_1_423 p) (ec87256_851_1_520 p))) (ec87256_851_1_523 p ec87256_851_1_4 (ec87256_851_1_346 p) ec87256_851_1_247 (ec87256_851_1_607 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_851_1_60 p) ec87256_851_1_35 ((by decide +kernel))).2.2.1))))) (ec87256_851_1_663 p)) (ec87256_851_1_538 p ec87256_851_1_297 ec87256_851_1_385 Bool.true Bool.false (ec87256_851_1_540 p ec87256_851_1_248 Bool.true (nat_lit 57902613283128886688743422) (ec87256_851_1_542 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_851_1_66 (nat_lit 0) ec87256_851_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_851_1_531 p)) (ec87256_851_1_636 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec87256_851_1_540 p ec87256_851_1_359 Bool.false (nat_lit 128849018879999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_851_1_531 p) (ec87256_851_1_355 p) (ec87256_851_1_91 p) ec87256_851_1_220 ec87256_851_1_277
    (ec87256_851_1_528 p ec87256_851_1_18 (ec87256_851_1_355 p) ec87256_851_1_245 (ec87256_851_1_609 p)) (ec87256_851_1_532 p ec87256_851_1_55 (ec87256_851_1_91 p) (ec87256_851_1_429 p) (ec87256_851_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_851_1_337 p) (ec87256_851_1_60 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec87256_851_1_343 p).1))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem fits (p : Params) : Fits p.σ p.T p.q := by
  have ht : p.σ.gamma * p.σ.n * p.q = (p.T : ℝ) := by
    simp only [Params.σ, Scale.gamma, Nat.cast_pow]
    exact p.T_eq.symm
  refine ⟨by exact (@Classical.byContradiction (@LE.le Nat instLENat ec87256_851_1_53 (OAI.NumberTheory.ABC.Effective.Params.q p)) (ec87256_851_1_664 p)), ?_, ht.le, ?_⟩
  · exact (Nat.cast_le.mp p.T_lo_q842).trans (Nat.le_self_pow (by decide) _)
  · rw [mul_assoc 2, mul_assoc 2, ht]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

/-! ## Channels -/

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

private theorem signs :
    ∃ A : Fin p.σ.n → e.Axis → ℤ, (∀ j x, |A j x| = 1) ∧ Polar.Moments A := by
  refine Polar.signs_q842 p.Q p.two_le_Q_q842 ?_ _ _ e.axis_bound ?_
  · obtain ⟨l, hl⟩ := p.k_pow
    exact ⟨l * 3, by rw [Params.Q, hl, pow_mul]⟩
  · exact dvd_of_eq (pow_mul _ _ _).symm

variable {P : PacketSys (G p.s ℤ)}

/-! ## Price data -/

variable {e A}
variable (net : Fold.Network p P (y e A))

private theorem decodable (mom : Polar.Moments A)
    (strong : P.Strong p.σ.a p.q)
    (robust : ∀ (l : ℕ) [Fact l.Prime], (P l).Robust p.σ.a p.q)
    (f : Fin p.σ.N → p.Label) :
    ((data net).restrict f).Decodable := by
  have hs : (p.s : ℝ) ≤ p.σ.S := le_rfl
  obtain ⟨b, size⟩ := packet_size_q842 strong
  have decode := masked_decode_q842 Polar.polar_q842 hs (fits p) mom P robust (Box.val (L := net.hub))
  have decomp := split_of_composition_q842 (net.via_good none) (fun i => net.leg_good (f i))
  refine ⟨b, (e.cert.and_eventually (size.and (decode.and decomp))).mono ?_⟩
  rintro l ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : ((data net).restrict f).Residue l := {
    red
    V := (P l).V
    B := (P l).B
    aspect := packet_aspect_q842 hs (strong l)
    «π» := (P l).π
    Fminus := fun m => (P l).F (Box.val m)
    Fplus := fun i j m => (P l).F (Box.val m * central p.s (y e A (f i) j))
    proj_minus := fun _ => (P l).left_inv _
    proj_plus := fun _ _ _ => (P l).left_inv _
    split := split
    decode := dec (fun i => e.z (f i)) fun target => by
      -- Certificates pull back along f.
      obtain ⟨g, deg, jet, targetJet⟩ := cert (f target)
      exact ⟨g, deg, fun i => jet (f i), targetJet⟩ }
  exact ⟨inst, witness, sz⟩

private theorem ec87256_5147_1_2 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec87256_5147_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_5147_1_2 p).1

private theorem ec87256_5147_1_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_5147_1_2 p).2

private theorem ec87256_5147_1_15 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_5147_1_10 p).1

private theorem ec87256_5147_1_18 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_5147_1_10 p).2.1

private theorem ec87256_5147_1_37 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_5147_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_5147_1_25 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_5147_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_5147_1_25 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_5147_1_25 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_25 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec87256_5147_1_25 p) → @LE.le Real Real.instLE (ec87256_5147_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec87256_5147_1_25 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_5147_1_25 p)

private theorem ec87256_5147_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_5147_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_5147_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_5147_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_5147_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_5147_1_28 ((by decide +kernel))).2

private theorem ec87256_5147_1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_5147_1_23)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_5147_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec87256_5147_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_5147_1_23) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_5147_1_23 ((by decide +kernel))).2

private theorem ec87256_5147_1_73 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_5147_1_67 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_5147_1_67 p))) (ec87256_5147_1_67 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_5147_1_67 p)

private theorem ec87256_5147_1_75 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_5147_1_68 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec87256_5147_1_68 p))) (ec87256_5147_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec87256_5147_1_68 p)

private theorem ec87256_5147_1_76 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec87256_5147_1_67 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_5147_1_73 p).1

private theorem ec87256_5147_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec87256_5147_1_57 ec87256_5147_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec87256_5147_1_19) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec87256_5147_1_19) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec87256_5147_1_57 ec87256_5147_1_19 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec87256_5147_1_123 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110

private theorem ec87256_5147_1_126 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110 ec87256_5147_1_26 ec87256_5147_1_110 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110

private theorem ec87256_5147_1_127 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110

private theorem ec87256_5147_1_182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_5147_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec87256_5147_1_50 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_5147_1_56 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec87256_5147_1_51 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_5147_1_74 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_5147_1_76 p) (ec87256_5147_1_9 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_5147_1_56 p) (ec87256_5147_1_15 p)))

private theorem ec87256_5147_1_209 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110 ec87256_5147_1_4 ec87256_5147_1_47 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110 ec87256_5147_1_4 ec87256_5147_1_91 ec87256_5147_1_47 ec87256_5147_1_126

private theorem ec87256_5147_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)

private theorem ec87256_5147_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)

private theorem ec87256_5147_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_98 (ec87256_5147_1_249 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)

private theorem ec87256_5147_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)

private theorem ec87256_5147_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec87256_5147_1_253 p)

private theorem ec87256_5147_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_96 (ec87256_5147_1_248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_96 (ec87256_5147_1_77 p) (ec87256_5147_1_248 p) (ec87256_5147_1_252 p)

private theorem ec87256_5147_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_95 (ec87256_5147_1_246 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_95 (ec87256_5147_1_17 p) (ec87256_5147_1_246 p) (ec87256_5147_1_268 p)

private theorem ec87256_5147_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_94 (ec87256_5147_1_245 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_94 (ec87256_5147_1_64 p) (ec87256_5147_1_245 p) (ec87256_5147_1_269 p)

private theorem ec87256_5147_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_92 (ec87256_5147_1_244 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_92 (ec87256_5147_1_13 p) (ec87256_5147_1_244 p) (ec87256_5147_1_270 p)

private theorem ec87256_5147_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_90 (ec87256_5147_1_242 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_90 (ec87256_5147_1_65 p) (ec87256_5147_1_242 p) (ec87256_5147_1_271 p)

private theorem ec87256_5147_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_17 p) ec87256_5147_1_163 → @Eq Real (ec87256_5147_1_17 p) (ec87256_5147_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_156 ec87256_5147_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (ec87256_5147_1_65 p) (ec87256_5147_1_17 p) ec87256_5147_1_156 ec87256_5147_1_163 (ec87256_5147_1_251 p ec87256_5147_1_90 (ec87256_5147_1_65 p) (ec87256_5147_1_242 p) (ec87256_5147_1_271 p))

private theorem ec87256_5147_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_89 (ec87256_5147_1_240 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_89 (ec87256_5147_1_67 p) (ec87256_5147_1_240 p) (ec87256_5147_1_272 p)

private theorem ec87256_5147_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_89 (ec87256_5147_1_67 p) (ec87256_5147_1_240 p) (ec87256_5147_1_272 p)

private theorem ec87256_5147_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_89 (ec87256_5147_1_67 p) (ec87256_5147_1_240 p) (ec87256_5147_1_272 p)

private theorem ec87256_5147_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) ec87256_5147_1_40 ec87256_5147_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_67 p) ec87256_5147_1_40) (Nat.add ec87256_5147_1_153 ec87256_5147_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_255 p (ec87256_5147_1_67 p) ec87256_5147_1_40 ec87256_5147_1_153 ec87256_5147_1_106 (ec87256_5147_1_275 p)

private theorem ec87256_5147_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_82 p) ec87256_5147_1_151 → @Eq Real (ec87256_5147_1_82 p) (ec87256_5147_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_155 ec87256_5147_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (ec87256_5147_1_67 p) (ec87256_5147_1_82 p) ec87256_5147_1_155 ec87256_5147_1_151 (ec87256_5147_1_276 p)

private theorem ec87256_5147_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_88 (ec87256_5147_1_238 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_88 (ec87256_5147_1_82 p) (ec87256_5147_1_238 p) (ec87256_5147_1_274 p)

private theorem ec87256_5147_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_82 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_88 (ec87256_5147_1_82 p) (ec87256_5147_1_238 p) (ec87256_5147_1_274 p)

private theorem ec87256_5147_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_88 (ec87256_5147_1_82 p) (ec87256_5147_1_238 p) (ec87256_5147_1_274 p)

private theorem ec87256_5147_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_17 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_167 ec87256_5147_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_17 p)) (ec87256_5147_1_64 p) ec87256_5147_1_167 ec87256_5147_1_162 (ec87256_5147_1_256 p (ec87256_5147_1_17 p) ec87256_5147_1_164 (nat_lit 3) (ec87256_5147_1_251 p ec87256_5147_1_95 (ec87256_5147_1_17 p) (ec87256_5147_1_246 p) (ec87256_5147_1_268 p))) (ec87256_5147_1_250 p ec87256_5147_1_94 (ec87256_5147_1_64 p) (ec87256_5147_1_245 p) (ec87256_5147_1_269 p))

private theorem ec87256_5147_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_167 ec87256_5147_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_282 p (ec87256_5147_1_50 p).2.1

private theorem ec87256_5147_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_13 p) ec87256_5147_1_158 → @LE.le Real Real.instLE (ec87256_5147_1_82 p) (ec87256_5147_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_152 ec87256_5147_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_263 p (ec87256_5147_1_82 p) (ec87256_5147_1_13 p) ec87256_5147_1_152 ec87256_5147_1_158 (ec87256_5147_1_281 p)

private theorem ec87256_5147_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_85 (ec87256_5147_1_234 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_85 (ec87256_5147_1_68 p) (ec87256_5147_1_234 p) (ec87256_5147_1_279 p)

private theorem ec87256_5147_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_85 (ec87256_5147_1_68 p) (ec87256_5147_1_234 p) (ec87256_5147_1_279 p)

private theorem ec87256_5147_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_85 (ec87256_5147_1_68 p) (ec87256_5147_1_234 p) (ec87256_5147_1_279 p)

private theorem ec87256_5147_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 255)) ec87256_5147_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_213 Bool.false (nat_lit 255) (ec87256_5147_1_283 p)

private theorem ec87256_5147_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) ec87256_5147_1_40 ec87256_5147_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_68 p) ec87256_5147_1_40) (Nat.add ec87256_5147_1_150 ec87256_5147_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_255 p (ec87256_5147_1_68 p) ec87256_5147_1_40 ec87256_5147_1_150 ec87256_5147_1_106 (ec87256_5147_1_286 p)

private theorem ec87256_5147_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_83 p) ec87256_5147_1_145 → @Eq Real (ec87256_5147_1_83 p) (ec87256_5147_1_68 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_149 ec87256_5147_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (ec87256_5147_1_68 p) (ec87256_5147_1_83 p) ec87256_5147_1_149 ec87256_5147_1_145 (ec87256_5147_1_287 p)

private theorem ec87256_5147_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_17 p) (ec87256_5147_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_156 ec87256_5147_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_273 p (ec87256_5147_1_250 p ec87256_5147_1_95 (ec87256_5147_1_17 p) (ec87256_5147_1_246 p) (ec87256_5147_1_268 p))

private theorem ec87256_5147_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_156 ec87256_5147_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_291 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_5147_1_56 p) (ec87256_5147_1_15 p))

private theorem ec87256_5147_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_84 ec87256_5147_1_93 (ec87256_5147_1_232 p) (ec87256_5147_1_285 p)

private theorem ec87256_5147_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_84 ec87256_5147_1_93 (ec87256_5147_1_232 p) (ec87256_5147_1_285 p)

private theorem ec87256_5147_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_84 (ec87256_5147_1_232 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_84 ec87256_5147_1_93 (ec87256_5147_1_232 p) (ec87256_5147_1_285 p)

private theorem ec87256_5147_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 767)) ec87256_5147_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_210 Bool.false (nat_lit 767) (ec87256_5147_1_292 p)

private theorem ec87256_5147_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_35 p) ec87256_5147_1_133 → @LE.le Real Real.instLE ec87256_5147_1_93 (ec87256_5147_1_35 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_147 ec87256_5147_1_133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_263 p ec87256_5147_1_93 (ec87256_5147_1_35 p) ec87256_5147_1_147 ec87256_5147_1_133 (ec87256_5147_1_293 p)

private theorem ec87256_5147_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_81 (ec87256_5147_1_83 p) (ec87256_5147_1_226 p) (ec87256_5147_1_295 p)

private theorem ec87256_5147_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_81 (ec87256_5147_1_226 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_81 (ec87256_5147_1_83 p) (ec87256_5147_1_226 p) (ec87256_5147_1_295 p)

private theorem ec87256_5147_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_81 (ec87256_5147_1_83 p) (ec87256_5147_1_226 p) (ec87256_5147_1_295 p)

private theorem ec87256_5147_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_212 ec87256_5147_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_212 ec87256_5147_1_198 Bool.false Bool.false (ec87256_5147_1_296 p)

private theorem ec87256_5147_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_34 p) ec87256_5147_1_141 → @LE.le Real Real.instLE (ec87256_5147_1_83 p) (ec87256_5147_1_34 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_146 ec87256_5147_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_263 p (ec87256_5147_1_83 p) (ec87256_5147_1_34 p) ec87256_5147_1_146 ec87256_5147_1_141 (ec87256_5147_1_298 p)

private theorem ec87256_5147_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_72 (ec87256_5147_1_223 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_72 (ec87256_5147_1_78 p) (ec87256_5147_1_223 p) (ec87256_5147_1_299 p)

private theorem ec87256_5147_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_72 (ec87256_5147_1_78 p) (ec87256_5147_1_223 p) (ec87256_5147_1_299 p)

private theorem ec87256_5147_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_72 (ec87256_5147_1_78 p) (ec87256_5147_1_223 p) (ec87256_5147_1_299 p)

private theorem ec87256_5147_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_35 p)) ec87256_5147_1_136 → @Eq Real (ec87256_5147_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_142 ec87256_5147_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_258 p (ec87256_5147_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_35 p)) ec87256_5147_1_142 ec87256_5147_1_136 (ec87256_5147_1_304 p)

private theorem ec87256_5147_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_34 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_63 (ec87256_5147_1_34 p) (ec87256_5147_1_221 p) (ec87256_5147_1_303 p)

private theorem ec87256_5147_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_63 (ec87256_5147_1_221 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_63 (ec87256_5147_1_34 p) (ec87256_5147_1_221 p) (ec87256_5147_1_303 p)

private theorem ec87256_5147_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_34 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_63 (ec87256_5147_1_34 p) (ec87256_5147_1_221 p) (ec87256_5147_1_303 p)

private theorem ec87256_5147_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_5147_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_160 ec87256_5147_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec87256_5147_1_13 p)) (ec87256_5147_1_65 p) ec87256_5147_1_160 ec87256_5147_1_157 (ec87256_5147_1_256 p (ec87256_5147_1_13 p) ec87256_5147_1_159 (nat_lit 1000) (ec87256_5147_1_251 p ec87256_5147_1_92 (ec87256_5147_1_13 p) (ec87256_5147_1_244 p) (ec87256_5147_1_270 p))) (ec87256_5147_1_250 p ec87256_5147_1_90 (ec87256_5147_1_65 p) (ec87256_5147_1_242 p) (ec87256_5147_1_271 p))

private theorem ec87256_5147_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_160 ec87256_5147_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_310 p (ec87256_5147_1_51 p).2.1

private theorem ec87256_5147_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_5147_1_34 p))) (Nat.mul (nat_lit 10000) ec87256_5147_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p (ec87256_5147_1_34 p) ec87256_5147_1_140 (nat_lit 10000) (ec87256_5147_1_309 p)

private theorem ec87256_5147_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_58 (ec87256_5147_1_215 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_58 (ec87256_5147_1_80 p) (ec87256_5147_1_215 p) (ec87256_5147_1_308 p)

private theorem ec87256_5147_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_58 (ec87256_5147_1_80 p) (ec87256_5147_1_215 p) (ec87256_5147_1_308 p)

private theorem ec87256_5147_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_58 (ec87256_5147_1_80 p) (ec87256_5147_1_215 p) (ec87256_5147_1_308 p)

private theorem ec87256_5147_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 767)) ec87256_5147_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_208 Bool.false (nat_lit 767) (ec87256_5147_1_311 p)

private theorem ec87256_5147_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_80 p) ec87256_5147_1_138 → @Eq Real (ec87256_5147_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_5147_1_34 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_143 ec87256_5147_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_5147_1_34 p)) (ec87256_5147_1_80 p) ec87256_5147_1_143 ec87256_5147_1_138 (ec87256_5147_1_312 p)

private theorem ec87256_5147_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_80 p))) (Nat.mul (nat_lit 65536) ec87256_5147_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p (ec87256_5147_1_80 p) ec87256_5147_1_135 (nat_lit 65536) (ec87256_5147_1_315 p)

private theorem ec87256_5147_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_55 (ec87256_5147_1_200 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_55 (ec87256_5147_1_35 p) (ec87256_5147_1_200 p) (ec87256_5147_1_313 p)

private theorem ec87256_5147_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_35 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_55 (ec87256_5147_1_35 p) (ec87256_5147_1_200 p) (ec87256_5147_1_313 p)

private theorem ec87256_5147_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_35 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_55 (ec87256_5147_1_35 p) (ec87256_5147_1_200 p) (ec87256_5147_1_313 p)

private theorem ec87256_5147_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_5147_1_82 p) (ec87256_5147_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_152 ec87256_5147_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_284 p (ec87256_5147_1_250 p ec87256_5147_1_92 (ec87256_5147_1_13 p) (ec87256_5147_1_244 p) (ec87256_5147_1_270 p))

private theorem ec87256_5147_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_152 ec87256_5147_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_322 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_5147_1_74 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec87256_5147_1_9 p) (ec87256_5147_1_76 p))

private theorem ec87256_5147_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_77 p) (ec87256_5147_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_165 ec87256_5147_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_258 p (ec87256_5147_1_77 p) (ec87256_5147_1_78 p) ec87256_5147_1_165 ec87256_5147_1_144 (ec87256_5147_1_251 p ec87256_5147_1_96 (ec87256_5147_1_77 p) (ec87256_5147_1_248 p) (ec87256_5147_1_252 p)) (ec87256_5147_1_305 p)

private theorem ec87256_5147_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_165 ec87256_5147_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_324 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec87256_5147_1_69 p) (ec87256_5147_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.s p) ec87256_5147_1_28))

private theorem ec87256_5147_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_211 ec87256_5147_1_214) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_211 ec87256_5147_1_214 Bool.false Bool.false (ec87256_5147_1_316 p)

private theorem ec87256_5147_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_35 p)) (Nat.mul (nat_lit 3) ec87256_5147_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_259 p (ec87256_5147_1_35 p) ec87256_5147_1_133 (nat_lit 3) (ec87256_5147_1_321 p)

private theorem ec87256_5147_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_5147_1_35 p))) (Nat.mul (nat_lit 300) ec87256_5147_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p (ec87256_5147_1_35 p) ec87256_5147_1_134 (nat_lit 300) (ec87256_5147_1_320 p)

private theorem ec87256_5147_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_53 (ec87256_5147_1_79 p) (ec87256_5147_1_174 p) (ec87256_5147_1_319 p)

private theorem ec87256_5147_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_53 (ec87256_5147_1_79 p) (ec87256_5147_1_174 p) (ec87256_5147_1_319 p)

private theorem ec87256_5147_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_53 (ec87256_5147_1_174 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_53 (ec87256_5147_1_79 p) (ec87256_5147_1_174 p) (ec87256_5147_1_319 p)

private theorem ec87256_5147_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_67 p) ec87256_5147_1_40) ec87256_5147_1_184 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_67 p) ec87256_5147_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_139 ec87256_5147_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_262 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_67 p) ec87256_5147_1_40) ec87256_5147_1_139 ec87256_5147_1_184 (ec87256_5147_1_318 p)

private theorem ec87256_5147_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 767999)) ec87256_5147_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_205 Bool.false (nat_lit 767999) (ec87256_5147_1_323 p)

private theorem ec87256_5147_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 255)) ec87256_5147_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_203 Bool.false (nat_lit 255) (ec87256_5147_1_325 p)

private theorem ec87256_5147_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_79 p) ec87256_5147_1_128 → @Eq Real (ec87256_5147_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_5147_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_137 ec87256_5147_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_5147_1_35 p)) (ec87256_5147_1_79 p) ec87256_5147_1_137 ec87256_5147_1_128 (ec87256_5147_1_328 p)

private theorem ec87256_5147_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_79 p))) (Nat.mul (nat_lit 65536) ec87256_5147_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p (ec87256_5147_1_79 p) ec87256_5147_1_131 (nat_lit 65536) (ec87256_5147_1_330 p)

private theorem ec87256_5147_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_52 ec87256_5147_1_66 (ec87256_5147_1_154 p) (ec87256_5147_1_331 p)

private theorem ec87256_5147_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_52 ec87256_5147_1_66 (ec87256_5147_1_154 p) (ec87256_5147_1_331 p)

private theorem ec87256_5147_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_52 (ec87256_5147_1_154 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_52 ec87256_5147_1_66 (ec87256_5147_1_154 p) (ec87256_5147_1_331 p)

private theorem ec87256_5147_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_206 ec87256_5147_1_224) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_206 ec87256_5147_1_224 Bool.false Bool.false (ec87256_5147_1_334 p)

private theorem ec87256_5147_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (ec87256_5147_1_36 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_46 (ec87256_5147_1_36 p) ec87256_5147_1_122 (ec87256_5147_1_339 p)

private theorem ec87256_5147_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_46 ec87256_5147_1_122 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_46 (ec87256_5147_1_36 p) ec87256_5147_1_122 (ec87256_5147_1_339 p)

private theorem ec87256_5147_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec87256_5147_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_46 (ec87256_5147_1_36 p) ec87256_5147_1_122 (ec87256_5147_1_339 p)

private theorem ec87256_5147_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_5147_1_66) (Nat.mul (nat_lit 100) ec87256_5147_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_259 p ec87256_5147_1_66 ec87256_5147_1_121 (nat_lit 100) (ec87256_5147_1_338 p)

private theorem ec87256_5147_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_5147_1_66)) (Nat.mul (nat_lit 594) ec87256_5147_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p ec87256_5147_1_66 ec87256_5147_1_124 (nat_lit 594) (ec87256_5147_1_337 p)

private theorem ec87256_5147_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) ec87256_5147_1_14 ec87256_5147_1_107 → @Eq Real ec87256_5147_1_14 ec87256_5147_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_124 ec87256_5147_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p ec87256_5147_1_66 ec87256_5147_1_14 ec87256_5147_1_124 ec87256_5147_1_107 (ec87256_5147_1_337 p)

private theorem ec87256_5147_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_68 p) ec87256_5147_1_40) ec87256_5147_1_181 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_68 p) ec87256_5147_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_132 ec87256_5147_1_181) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_262 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_68 p) ec87256_5147_1_40) ec87256_5147_1_132 ec87256_5147_1_181 (ec87256_5147_1_336 p)

private theorem ec87256_5147_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_82 p) (ec87256_5147_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_155 ec87256_5147_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_278 p (ec87256_5147_1_280 p)

private theorem ec87256_5147_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_155 ec87256_5147_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_348 p (ec87256_5147_1_73 p).2

private theorem ec87256_5147_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_45 ec87256_5147_1_11 ec87256_5147_1_97 (ec87256_5147_1_342 p)

private theorem ec87256_5147_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_45 ec87256_5147_1_97 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_45 ec87256_5147_1_11 ec87256_5147_1_97 (ec87256_5147_1_342 p)

private theorem ec87256_5147_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_45 ec87256_5147_1_11 ec87256_5147_1_97 (ec87256_5147_1_342 p)

private theorem ec87256_5147_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_5147_1_11) ec87256_5147_1_118 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_5147_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_5147_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_129 ec87256_5147_1_118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_263 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_5147_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_5147_1_11) ec87256_5147_1_129 ec87256_5147_1_118 (ec87256_5147_1_345 p)

private theorem ec87256_5147_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (ec87256_5147_1_77 p) ec87256_5147_1_166 → @LT.lt Real Real.instLT (ec87256_5147_1_36 p) (ec87256_5147_1_77 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_117 ec87256_5147_1_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_262 p (ec87256_5147_1_36 p) (ec87256_5147_1_77 p) ec87256_5147_1_117 ec87256_5147_1_166 (ec87256_5147_1_343 p)

private theorem ec87256_5147_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 767999)) ec87256_5147_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_201 Bool.false (nat_lit 767999) (ec87256_5147_1_349 p)

private theorem ec87256_5147_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_38 ec87256_5147_1_87 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_38 ec87256_5147_1_16 ec87256_5147_1_87 (ec87256_5147_1_351 p)

private theorem ec87256_5147_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_38 ec87256_5147_1_16 ec87256_5147_1_87 (ec87256_5147_1_351 p)

private theorem ec87256_5147_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_38 ec87256_5147_1_16 ec87256_5147_1_87 (ec87256_5147_1_351 p)

private theorem ec87256_5147_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_5147_1_11)) (Nat.mul (nat_lit 10) ec87256_5147_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p ec87256_5147_1_11 ec87256_5147_1_116 (nat_lit 10) (ec87256_5147_1_350 p)

private theorem ec87256_5147_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_5147_1_11) (Nat.mul (nat_lit 256) ec87256_5147_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_259 p ec87256_5147_1_11 ec87256_5147_1_115 (nat_lit 256) (ec87256_5147_1_352 p)

private theorem ec87256_5147_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_204 ec87256_5147_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_204 ec87256_5147_1_229 Bool.false Bool.false (ec87256_5147_1_355 p)

private theorem ec87256_5147_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_21 ec87256_5147_1_62 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_21 ec87256_5147_1_14 ec87256_5147_1_62 (ec87256_5147_1_356 p)

private theorem ec87256_5147_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_21 ec87256_5147_1_14 ec87256_5147_1_62 (ec87256_5147_1_356 p)

private theorem ec87256_5147_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_21 ec87256_5147_1_14 ec87256_5147_1_62 (ec87256_5147_1_356 p)

private theorem ec87256_5147_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) ec87256_5147_1_16 ec87256_5147_1_112 → @Eq Real ec87256_5147_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_5147_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_120 ec87256_5147_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_5147_1_11) ec87256_5147_1_16 ec87256_5147_1_120 ec87256_5147_1_112 (ec87256_5147_1_359 p)

private theorem ec87256_5147_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec87256_5147_1_36 p) (ec87256_5147_1_77 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_117 ec87256_5147_1_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_354 p (ec87256_5147_1_250 p ec87256_5147_1_96 (ec87256_5147_1_77 p) (ec87256_5147_1_248 p) (ec87256_5147_1_252 p))

private theorem ec87256_5147_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 ec87256_5147_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p ec87256_5147_1_3 ec87256_5147_1_31 ec87256_5147_1_42 (ec87256_5147_1_362 p)

private theorem ec87256_5147_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 ec87256_5147_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p ec87256_5147_1_3 ec87256_5147_1_31 ec87256_5147_1_42 (ec87256_5147_1_362 p)

private theorem ec87256_5147_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) ec87256_5147_1_3 ec87256_5147_1_42 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_254 p ec87256_5147_1_3 ec87256_5147_1_31 ec87256_5147_1_42 (ec87256_5147_1_362 p)

private theorem ec87256_5147_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_5147_1_14)) (Nat.mul (nat_lit 10) ec87256_5147_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p ec87256_5147_1_14 ec87256_5147_1_109 (nat_lit 10) (ec87256_5147_1_363 p)

private theorem ec87256_5147_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_251 p (nat_lit 1) ec87256_5147_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3171209381287236215575204)) (ec87256_5147_1_369 p)

private theorem ec87256_5147_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)) ec87256_5147_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_250 p (nat_lit 1) ec87256_5147_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3171209381287236215575204)) (ec87256_5147_1_369 p)

private theorem ec87256_5147_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_5147_1_31) (Nat.mul (nat_lit 1048576) ec87256_5147_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_259 p ec87256_5147_1_31 ec87256_5147_1_103 (nat_lit 1048576) (ec87256_5147_1_368 p)

private theorem ec87256_5147_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_5147_1_31)) (Nat.mul (nat_lit 69) ec87256_5147_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_256 p ec87256_5147_1_31 ec87256_5147_1_104 (nat_lit 69) (ec87256_5147_1_367 p)

private theorem ec87256_5147_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec87256_5147_1_16) ec87256_5147_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_5147_1_32 ec87256_5147_1_16)) (Nat.add ec87256_5147_1_111 ec87256_5147_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec87256_5147_1_253 p) ec87256_5147_1_32 ec87256_5147_1_16 ec87256_5147_1_111 ec87256_5147_1_113 (ec87256_5147_1_370 p)

private theorem ec87256_5147_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_5147_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add (nat_lit 0) ec87256_5147_1_103) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_262 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_5147_1_31 (nat_lit 0) ec87256_5147_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec87256_5147_1_253 p)) (ec87256_5147_1_368 p)

private theorem ec87256_5147_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add (nat_lit 0) ec87256_5147_1_103) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_376 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec87256_5147_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) ec87256_5147_1_93 ec87256_5147_1_148 → @Eq Real ec87256_5147_1_93 ec87256_5147_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_101 ec87256_5147_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p ec87256_5147_1_12 ec87256_5147_1_93 ec87256_5147_1_101 ec87256_5147_1_148 (ec87256_5147_1_371 p)

private theorem ec87256_5147_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_5147_1_66) ec87256_5147_1_130 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_5147_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_5147_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_105 ec87256_5147_1_130) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_262 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_5147_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_5147_1_66) ec87256_5147_1_105 ec87256_5147_1_130 (ec87256_5147_1_374 p)

private theorem ec87256_5147_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 226182083137222213614404)) ec87256_5147_1_108) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_108 Bool.true (nat_lit 226182083137222213614404) (ec87256_5147_1_377 p)

private theorem ec87256_5147_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_83 p) (ec87256_5147_1_68 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_149 ec87256_5147_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_290 p (ec87256_5147_1_300 p)

private theorem ec87256_5147_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_149 ec87256_5147_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_381 p (ec87256_5147_1_75 p).2

private theorem ec87256_5147_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_5147_1_64 p) (ec87256_5147_1_36 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_161 ec87256_5147_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_263 p (ec87256_5147_1_64 p) (ec87256_5147_1_36 p) ec87256_5147_1_161 ec87256_5147_1_119 (ec87256_5147_1_251 p ec87256_5147_1_94 (ec87256_5147_1_64 p) (ec87256_5147_1_245 p) (ec87256_5147_1_269 p)) (ec87256_5147_1_341 p)

private theorem ec87256_5147_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_161 ec87256_5147_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_383 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_5147_1_60 p) (ec87256_5147_1_27 p) (ec87256_5147_1_18 p) (ec87256_5147_1_182 p))

private theorem ec87256_5147_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 503316479999999)) ec87256_5147_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_195 Bool.false (nat_lit 503316479999999) (ec87256_5147_1_382 p)

private theorem ec87256_5147_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 255)) ec87256_5147_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_193 Bool.false (nat_lit 255) (ec87256_5147_1_384 p)

private theorem ec87256_5147_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_211 ec87256_5147_1_214) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_326 p (ec87256_5147_1_288 p)

private theorem ec87256_5147_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec87256_5147_1_83 p) (ec87256_5147_1_34 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_146 ec87256_5147_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_302 p (ec87256_5147_1_307 p)

private theorem ec87256_5147_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_146 ec87256_5147_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_388 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec87256_5147_1_71 p) (ec87256_5147_1_20 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec87256_5147_1_75 p).1)

private theorem ec87256_5147_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec87256_5147_1_93 (ec87256_5147_1_35 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_147 ec87256_5147_1_133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_297 p (ec87256_5147_1_321 p)

private theorem ec87256_5147_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 503316479999999)) ec87256_5147_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_190 Bool.false (nat_lit 503316479999999) (ec87256_5147_1_389 p)

private theorem ec87256_5147_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_192 ec87256_5147_1_207) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_192 ec87256_5147_1_207 Bool.false Bool.false (ec87256_5147_1_391 p)

private theorem ec87256_5147_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_147 ec87256_5147_1_133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_390 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec87256_5147_1_91 (ec87256_5147_1_25 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110 (Nat.add ec87256_5147_1_48 ec87256_5147_1_59) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_5147_1_91 (nat_lit 0) (ec87256_5147_1_30 ec87256_5147_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec87256_5147_1_125) (ec87256_5147_1_127 ec87256_5147_1_4 ec87256_5147_1_91 ec87256_5147_1_47 ec87256_5147_1_126) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec87256_5147_1_125 ec87256_5147_1_48 ec87256_5147_1_59 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec87256_5147_1_125 ec87256_5147_1_41 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec87256_5147_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec87256_5147_1_31 (nat_lit 0) ec87256_5147_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec87256_5147_1_125) (ec87256_5147_1_123 (nat_lit 1) ec87256_5147_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_5147_1_209) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec87256_5147_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec87256_5147_1_31) ec87256_5147_1_91 ec87256_5147_1_43 ec87256_5147_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec87256_5147_1_125 ec87256_5147_1_31 ec87256_5147_1_33 (nat_lit 10000000000) (ec87256_5147_1_127 (nat_lit 1) ec87256_5147_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec87256_5147_1_209)) (ec87256_5147_1_123 ec87256_5147_1_4 ec87256_5147_1_91 ec87256_5147_1_47 ec87256_5147_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec87256_5147_1_91 ec87256_5147_1_31 Bool.false (nat_lit 10000000000) (nat_lit 0) ec87256_5147_1_86)))))

private theorem ec87256_5147_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 9895604649983999999231)) ec87256_5147_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_187 Bool.false (nat_lit 9895604649983999999231) (ec87256_5147_1_393 p)

private theorem ec87256_5147_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_5147_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_142 ec87256_5147_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_306 p (ec87256_5147_1_327 p)

private theorem ec87256_5147_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_142 ec87256_5147_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_395 p (ec87256_5147_1_37 p ec87256_5147_1_28 ((by decide +kernel))).2.2.1

private theorem ec87256_5147_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_5147_1_34 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_143 ec87256_5147_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_317 p (ec87256_5147_1_314 p)

private theorem ec87256_5147_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_143 ec87256_5147_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec87256_5147_1_20 p) ec87256_5147_1_22 ((by decide +kernel))).2.2.1

private theorem ec87256_5147_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_67 p) ec87256_5147_1_40) (Nat.add ec87256_5147_1_153 ec87256_5147_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_277 p (ec87256_5147_1_373 p)

private theorem ec87256_5147_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_191 ec87256_5147_1_227) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_191 ec87256_5147_1_227 Bool.false Bool.false (ec87256_5147_1_394 p)

private theorem ec87256_5147_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 255)) ec87256_5147_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_185 Bool.false (nat_lit 255) (ec87256_5147_1_396 p)

private theorem ec87256_5147_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec87256_5147_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_186 Bool.false (nat_lit 50331647999) (ec87256_5147_1_398 p)

private theorem ec87256_5147_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_189 ec87256_5147_1_225) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_189 ec87256_5147_1_225 Bool.false Bool.false (ec87256_5147_1_401 p)

private theorem ec87256_5147_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_68 p) ec87256_5147_1_40) (Nat.add ec87256_5147_1_150 ec87256_5147_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_289 p (ec87256_5147_1_373 p)

private theorem ec87256_5147_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_5147_1_93 ec87256_5147_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_101 ec87256_5147_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_378 p (ec87256_5147_1_294 p)

private theorem ec87256_5147_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_101 ec87256_5147_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_405 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec87256_5147_1_91 Bool.false (nat_lit 10000000000) (nat_lit 1) ec87256_5147_1_86)

private theorem ec87256_5147_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec87256_5147_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec87256_5147_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_137 ec87256_5147_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_335 p (ec87256_5147_1_329 p)

private theorem ec87256_5147_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_137 ec87256_5147_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_407 p (ec87256_5147_1_37 p ec87256_5147_1_24 ((by decide +kernel))).2.2.1

private theorem ec87256_5147_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 9895604649983999999231)) ec87256_5147_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_177 Bool.false (nat_lit 9895604649983999999231) (ec87256_5147_1_406 p)

private theorem ec87256_5147_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 32985348833279999999)) ec87256_5147_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_180 Bool.false (nat_lit 32985348833279999999) (ec87256_5147_1_408 p)

private theorem ec87256_5147_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_179 ec87256_5147_1_202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_179 ec87256_5147_1_202 Bool.false Bool.false (ec87256_5147_1_409 p)

private theorem ec87256_5147_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_188 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_183 ec87256_5147_1_188) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_183 ec87256_5147_1_188 Bool.false Bool.false (ec87256_5147_1_410 p)

private theorem ec87256_5147_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_212 ec87256_5147_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_301 p (ec87256_5147_1_385 p)

private theorem ec87256_5147_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_5147_1_14 ec87256_5147_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_124 ec87256_5147_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_346 p (ec87256_5147_1_364 p)

private theorem ec87256_5147_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_124 ec87256_5147_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_414 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec87256_5147_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec87256_5147_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_5147_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_129 ec87256_5147_1_118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_353 p (ec87256_5147_1_360 p)

private theorem ec87256_5147_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_129 ec87256_5147_1_118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_416 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec87256_5147_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 98956046499839999992319)) ec87256_5147_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_169 Bool.false (nat_lit 98956046499839999992319) (ec87256_5147_1_415 p)

private theorem ec87256_5147_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 386547056639999999969)) ec87256_5147_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_176 Bool.false (nat_lit 386547056639999999969) (ec87256_5147_1_417 p)

private theorem ec87256_5147_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_5147_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_5147_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_120 ec87256_5147_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_365 p (ec87256_5147_1_358 p)

private theorem ec87256_5147_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_120 ec87256_5147_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_420 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec87256_5147_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_173 ec87256_5147_1_222) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_173 ec87256_5147_1_222 Bool.false Bool.false (ec87256_5147_1_418 p)

private theorem ec87256_5147_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_5147_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_5147_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_105 ec87256_5147_1_130) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_379 p (ec87256_5147_1_344 p)

private theorem ec87256_5147_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_105 ec87256_5147_1_130) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_423 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec87256_5147_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 9895604649983999999231)) ec87256_5147_1_170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_170 Bool.false (nat_lit 9895604649983999999231) (ec87256_5147_1_421 p)

private theorem ec87256_5147_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_5147_1_32 ec87256_5147_1_16)) (Nat.add ec87256_5147_1_111 ec87256_5147_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_375 p (ec87256_5147_1_357 p)

private theorem ec87256_5147_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 3285649981439999999744)) ec87256_5147_1_171) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_171 Bool.true (nat_lit 3285649981439999999744) (ec87256_5147_1_424 p)

private theorem ec87256_5147_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_172 ec87256_5147_1_178) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_172 ec87256_5147_1_178 Bool.false Bool.false (ec87256_5147_1_425 p)

private theorem ec87256_5147_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec87256_5147_1_253 p) ec87256_5147_1_12 ec87256_5147_1_102 → @Eq Real ec87256_5147_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_5147_1_32 ec87256_5147_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_168 ec87256_5147_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_257 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_5147_1_32 ec87256_5147_1_16) ec87256_5147_1_12 ec87256_5147_1_168 ec87256_5147_1_102 (ec87256_5147_1_426 p)

private theorem ec87256_5147_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_228 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_175 ec87256_5147_1_228) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_175 ec87256_5147_1_228 Bool.true Bool.false (ec87256_5147_1_427 p)

private theorem ec87256_5147_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_192 ec87256_5147_1_207) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_392 p (ec87256_5147_1_333 p)

private theorem ec87256_5147_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_204 ec87256_5147_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_361 p (ec87256_5147_1_387 p)

private theorem ec87256_5147_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_67 p) ec87256_5147_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_139 ec87256_5147_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_332 p (ec87256_5147_1_399 p)

private theorem ec87256_5147_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_139 ec87256_5147_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_433 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_5147_1_67 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_5147_1_20 p) ec87256_5147_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec87256_5147_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 767999)) ec87256_5147_1_218) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_218 Bool.true (nat_lit 767999) (ec87256_5147_1_434 p)

private theorem ec87256_5147_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_239 ec87256_5147_1_235) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_239 ec87256_5147_1_235 Bool.false Bool.false (ec87256_5147_1_432 p)

private theorem ec87256_5147_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_219 ec87256_5147_1_194) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_219 ec87256_5147_1_194 Bool.true Bool.false (ec87256_5147_1_435 p)

private theorem ec87256_5147_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_5147_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_5147_1_68 p) ec87256_5147_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_132 ec87256_5147_1_181) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_347 p (ec87256_5147_1_404 p)

private theorem ec87256_5147_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_132 ec87256_5147_1_181) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_438 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec87256_5147_1_68 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec87256_5147_1_25 p) ec87256_5147_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec87256_5147_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 503316479999999)) ec87256_5147_1_216) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_216 Bool.true (nat_lit 503316479999999) (ec87256_5147_1_439 p)

private theorem ec87256_5147_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_230 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_217 ec87256_5147_1_230) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_217 ec87256_5147_1_230 Bool.true Bool.true (ec87256_5147_1_440 p)

private theorem ec87256_5147_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec87256_5147_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_5147_1_32 ec87256_5147_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_168 ec87256_5147_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_429 p (ec87256_5147_1_372 p)

private theorem ec87256_5147_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_168 ec87256_5147_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_442 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec87256_5147_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.mul (Nat.succ (nat_lit 9895604649983999999231)) ec87256_5147_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_261 p ec87256_5147_1_199 Bool.false (nat_lit 9895604649983999999231) (ec87256_5147_1_443 p)

private theorem ec87256_5147_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_183 ec87256_5147_1_188) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_412 p (ec87256_5147_1_402 p)

private theorem ec87256_5147_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_219 ec87256_5147_1_194) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_437 p (ec87256_5147_1_386 p)

private theorem ec87256_5147_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_191 ec87256_5147_1_227) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_400 p (ec87256_5147_1_431 p)

private theorem ec87256_5147_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_241 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_237 ec87256_5147_1_241) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_237 ec87256_5147_1_241 Bool.false Bool.true (ec87256_5147_1_447 p)

private theorem ec87256_5147_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_175 ec87256_5147_1_228) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_430 p (ec87256_5147_1_413 p)

private theorem ec87256_5147_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_172 ec87256_5147_1_178) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_428 p (ec87256_5147_1_419 p)

private theorem ec87256_5147_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_206 ec87256_5147_1_224) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_340 p (ec87256_5147_1_445 p)

private theorem ec87256_5147_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_179 ec87256_5147_1_202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_411 p (ec87256_5147_1_444 p)

private theorem ec87256_5147_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_173 ec87256_5147_1_222) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_422 p (ec87256_5147_1_450 p)

private theorem ec87256_5147_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_217 ec87256_5147_1_230) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_441 p (ec87256_5147_1_446 p)

private theorem ec87256_5147_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_189 ec87256_5147_1_225) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_403 p (ec87256_5147_1_452 p)

private theorem ec87256_5147_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_239 ec87256_5147_1_235) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_436 p (ec87256_5147_1_451 p)

private theorem ec87256_5147_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_231 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_233 ec87256_5147_1_231) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_233 ec87256_5147_1_231 Bool.false Bool.false (ec87256_5147_1_455 p)

private theorem ec87256_5147_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_237 ec87256_5147_1_241) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_448 p (ec87256_5147_1_454 p)

private theorem ec87256_5147_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_233 ec87256_5147_1_231) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_457 p (ec87256_5147_1_453 p)

private theorem ec87256_5147_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) ec87256_5147_1_265 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_247 ec87256_5147_1_265) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_260 p ec87256_5147_1_247 ec87256_5147_1_265 Bool.false Bool.true (ec87256_5147_1_459 p)

private theorem ec87256_5147_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec87256_5147_1_253 p) (Nat.add ec87256_5147_1_247 ec87256_5147_1_265) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_460 p (ec87256_5147_1_458 p)

private theorem ec87256_5147_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Nat instLENat (ec87256_5147_1_61 p) (OAI.NumberTheory.ABC.Effective.Params.q p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Nat instLENat (ec87256_5147_1_61 p) (OAI.NumberTheory.ABC.Effective.Params.q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p) (Nat.add ec87256_5147_1_266 ec87256_5147_1_267) (ec87256_5147_1_260 p ec87256_5147_1_266 ec87256_5147_1_267 Bool.true Bool.true (ec87256_5147_1_260 p ec87256_5147_1_243 ec87256_5147_1_264 Bool.true Bool.false (ec87256_5147_1_260 p ec87256_5147_1_220 ec87256_5147_1_236 Bool.true Bool.true (ec87256_5147_1_260 p ec87256_5147_1_197 ec87256_5147_1_114 Bool.true Bool.true (ec87256_5147_1_261 p ec87256_5147_1_196 Bool.true (nat_lit 255) (ec87256_5147_1_366 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec87256_5147_1_27 p) (ec87256_5147_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842 (ec87256_5147_1_61 p) (OAI.NumberTheory.ABC.Effective.Params.q p) h).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec87256_5147_1_60 p) (ec87256_5147_1_27 p) (ec87256_5147_1_182 p) (ec87256_5147_1_18 p))))) (ec87256_5147_1_380 p)) (ec87256_5147_1_449 p)) (ec87256_5147_1_456 p)) (ec87256_5147_1_461 p)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Deduce the one-target criterion from folding and the price obstruction. -/
theorem criterion_of_transport_q842_oai (fold : Fold.SimultaneousTransport)
    (price : Price.Obstruction) : Criterion := by
  intro p K _ _ e
  obtain ⟨A, sgn, mom⟩ := signs e
  obtain ⟨P, strong, robust⟩ := Decoder.decoder_q842 p.s (by 
                                                          exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.ABC.Effective.Params.s p)) fun (h : Not (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.ABC.Effective.Params.s p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999999997)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999999997)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))))
    (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 40000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))))) (OAI.NumberTheory.ABC.Effective.Params.s_lo p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.mul (Nat.succ (nat_lit 9999999997)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 9999999997) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842 (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.ABC.Effective.Params.s p) h).1))) ((by decide +kernel))))) p.σ.a
    p.σ.a_pos_q842 p.σ.a_le_q842 p.q (by 
                                 exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Nat instLENat (ec87256_5147_1_61 p) (OAI.NumberTheory.ABC.Effective.Params.q p)) (ec87256_5147_1_462 p))))
  obtain ⟨net⟩ := network_q842 e A fold sgn strong
  refine price p (data net) e.controlled net.size ?_ (decodable net mom strong robust)
  intro ℓ j
  change red ℓ (net.leg (some ℓ) j * net.via) = red ℓ (net.leg none j * net.via)
  rw [red_mul, red_mul, net.leg_cong]

end OAI.NumberTheory.ABC.Effective.Assembly
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842_oai := @OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842_oai
