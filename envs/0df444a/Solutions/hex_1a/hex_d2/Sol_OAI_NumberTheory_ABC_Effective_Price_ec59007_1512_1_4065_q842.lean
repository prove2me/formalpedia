-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4065_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:08.157043+00:00
-- url     : https://prove2.me/submissions/776e9ca6-8a9d-422b-b4d8-5b0a8ad47a71

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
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
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

private theorem ec59007_1512_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1512_1_49 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).2

private theorem ec59007_1512_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).1

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).2

private theorem ec59007_1512_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).1

private theorem ec59007_1512_1_116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_63 p).2.2.1

private theorem ec59007_1512_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_91 p)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_55 p ec59007_1512_1_100 ((by decide +kernel))

private theorem ec59007_1512_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_343 p).2

private theorem ec59007_1512_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_72 ((by decide +kernel))).2

private theorem ec59007_1512_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_91 p) ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec59007_1512_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_345 p).2.1

private theorem ec59007_1512_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_346 p).2.1

private theorem ec59007_1512_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_102 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_344 p).2.1

private theorem ec59007_1512_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_115 ((by decide +kernel))).2

private theorem ec59007_1512_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_102 ((by decide +kernel))).2

private theorem ec59007_1512_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_420 p).2.1

private theorem ec59007_1512_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_419 p).2.1

private theorem ec59007_1512_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_96 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_421 p).2.1

private theorem ec59007_1512_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_502 p)

private theorem ec59007_1512_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_501 p)

private theorem ec59007_1512_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).2

private theorem ec59007_1512_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).2

private theorem ec59007_1512_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).1

private theorem ec59007_1512_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (@LE.le Real Real.instLE (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1512_1_500 p)

private theorem ec59007_1512_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_527 p).1

private theorem ec59007_1512_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_462 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1512_1_462 p) (ec59007_1512_1_65 p)

private theorem ec59007_1512_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p)

private theorem ec59007_1512_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) ec59007_1512_1_81 (ec59007_1512_1_640 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p)

private theorem ec59007_1512_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p)

private theorem ec59007_1512_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p)

private theorem ec59007_1512_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) ec59007_1512_1_98 (ec59007_1512_1_647 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p)

private theorem ec59007_1512_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p)

private theorem ec59007_1512_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_50 p) (ec59007_1512_1_526 p)

private theorem ec59007_1512_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_1062 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_85 p) (ec59007_1512_1_1062 p) (ec59007_1512_1_116 p)

private theorem ec59007_1512_1_1370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) ec59007_1512_1_18 (ec59007_1512_1_555 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) ec59007_1512_1_18 (ec59007_1512_1_51 p) (ec59007_1512_1_555 p) (ec59007_1512_1_723 p)

private theorem ec59007_1512_1_1372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) ec59007_1512_1_45 (ec59007_1512_1_561 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) ec59007_1512_1_45 (ec59007_1512_1_59 p) (ec59007_1512_1_561 p) (ec59007_1512_1_717 p)

private theorem ec59007_1512_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) (ec59007_1512_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) (ec59007_1512_1_523 p))) (ec59007_1512_1_800 p)

private theorem ec59007_1512_1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_133 ec59007_1512_1_865 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2237 p r c d i ec59007_1512_1_133 ec59007_1512_1_865

private theorem ec59007_1512_1_2272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) ec59007_1512_1_1348 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_163 p))) (Nat.mul n ec59007_1512_1_1348) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2242 p r c d i (ec59007_1512_1_163 p) ec59007_1512_1_1348

private theorem ec59007_1512_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_144 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_459 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec59007_1512_1_144 d) (ec59007_1512_1_459 p) hd (Real.log_natCast_nonneg d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) (Nat.add ec59007_1512_1_394 ec59007_1512_1_458) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_493 p) (nat_lit 0) (ec59007_1512_1_128 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_719 p)) (ec59007_1512_1_718 p (nat_lit 1) (ec59007_1512_1_493 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_1512_1_1370 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_719 p) ec59007_1512_1_394 ec59007_1512_1_458 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_719 p) ec59007_1512_1_310 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_719 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_51 p) (nat_lit 0) ec59007_1512_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_719 p)) (ec59007_1512_1_716 p ec59007_1512_1_18 (ec59007_1512_1_51 p) (ec59007_1512_1_555 p) (ec59007_1512_1_723 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_495 p) (ec59007_1512_1_51 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) (Nat.add ec59007_1512_1_392 ec59007_1512_1_466) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_495 p) (nat_lit 0) (ec59007_1512_1_117 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_727 p)) (ec59007_1512_1_722 p (nat_lit 1) (ec59007_1512_1_495 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec59007_1512_1_1372 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_727 p) ec59007_1512_1_392 ec59007_1512_1_466 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_727 p) ec59007_1512_1_298 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_727 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) (nat_lit 0) ec59007_1512_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_727 p)) (ec59007_1512_1_724 p ec59007_1512_1_45 (ec59007_1512_1_59 p) (ec59007_1512_1_561 p) (ec59007_1512_1_717 p)) (ec59007_1512_1_1760 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_727 p) (ec59007_1512_1_143 p) (ec59007_1512_1_495 p) ec59007_1512_1_334 ec59007_1512_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_727 p) (ec59007_1512_1_59 p) ec59007_1512_1_237 (nat_lit 1000) (ec59007_1512_1_722 p ec59007_1512_1_45 (ec59007_1512_1_59 p) (ec59007_1512_1_561 p) (ec59007_1512_1_717 p))) (ec59007_1512_1_724 p (nat_lit 1) (ec59007_1512_1_495 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec59007_1512_1_1372 p)) (ec59007_1512_1_389 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) (ec59007_1512_1_575 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_719 p) (ec59007_1512_1_140 p) (ec59007_1512_1_493 p) ec59007_1512_1_289 ec59007_1512_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_719 p) (ec59007_1512_1_51 p) ec59007_1512_1_265 (nat_lit 3) (ec59007_1512_1_718 p ec59007_1512_1_18 (ec59007_1512_1_51 p) (ec59007_1512_1_555 p) (ec59007_1512_1_723 p))) (ec59007_1512_1_716 p (nat_lit 1) (ec59007_1512_1_493 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_1512_1_1370 p)) (ec59007_1512_1_391 p))))

private theorem ec59007_1512_1_2376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_811 (ec59007_1512_1_2217 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_811 (ec59007_1512_1_163 p) (ec59007_1512_1_2217 p r c d i) (ec59007_1512_1_2230 p r c d i)

private theorem ec59007_1512_1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_811) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_811 (ec59007_1512_1_163 p) (ec59007_1512_1_2217 p r c d i) (ec59007_1512_1_2230 p r c d i)

private theorem ec59007_1512_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_797 (ec59007_1512_1_2190 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_797 (ec59007_1512_1_531 p) (ec59007_1512_1_2190 p r c d i) (ec59007_1512_1_2376 p r c d i)

private theorem ec59007_1512_1_2409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_776 (ec59007_1512_1_155 p) (ec59007_1512_1_2185 p r c d i) (ec59007_1512_1_2388 p r c d i)

private theorem ec59007_1512_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_776 (ec59007_1512_1_155 p) (ec59007_1512_1_2185 p r c d i) (ec59007_1512_1_2388 p r c d i)

private theorem ec59007_1512_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_776 (ec59007_1512_1_2185 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_776 (ec59007_1512_1_155 p) (ec59007_1512_1_2185 p r c d i) (ec59007_1512_1_2388 p r c d i)

private theorem ec59007_1512_1_2428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_155 p))) (Nat.mul (nat_lit 300) ec59007_1512_1_1320) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2242 p r c d i (ec59007_1512_1_155 p) ec59007_1512_1_1320 (nat_lit 300) (ec59007_1512_1_2409 p r c d i)

private theorem ec59007_1512_1_2429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_155 p)) (Nat.mul (nat_lit 3) ec59007_1512_1_1322) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2237 p r c d i (ec59007_1512_1_155 p) ec59007_1512_1_1322 (nat_lit 3) (ec59007_1512_1_2410 p r c d i)

private theorem ec59007_1512_1_2441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_767) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_767 (ec59007_1512_1_529 p) (ec59007_1512_1_2174 p r c d i) (ec59007_1512_1_2411 p r c d i)

private theorem ec59007_1512_1_2442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_767 (ec59007_1512_1_2174 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_767 (ec59007_1512_1_529 p) (ec59007_1512_1_2174 p r c d i) (ec59007_1512_1_2411 p r c d i)

private theorem ec59007_1512_1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_529 p) ec59007_1512_1_1306 → @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1342 ec59007_1512_1_1306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_220 p) (ec59007_1512_1_529 p) ec59007_1512_1_1342 ec59007_1512_1_1306 (ec59007_1512_1_2428 p r c d i)

private theorem ec59007_1512_1_2469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1360 ec59007_1512_1_1343) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_263 p) (ec59007_1512_1_531 p) ec59007_1512_1_1360 ec59007_1512_1_1343 (ec59007_1512_1_2272 p r c d i (nat_lit 10000) (ec59007_1512_1_2377 p r c d i)) (ec59007_1512_1_2232 p r c d i ec59007_1512_1_797 (ec59007_1512_1_531 p) (ec59007_1512_1_2190 p r c d i) (ec59007_1512_1_2376 p r c d i))

private theorem ec59007_1512_1_2470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1360 ec59007_1512_1_1343) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2469 p r c d i (ec59007_1512_1_428 p)

private theorem ec59007_1512_1_2476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_761 (ec59007_1512_1_2164 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_761 (ec59007_1512_1_738 r c d) (ec59007_1512_1_2164 p r c d i) (ec59007_1512_1_2442 p r c d i)

private theorem ec59007_1512_1_2499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 298500227071999)) ec59007_1512_1_1793) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1793 Bool.false (nat_lit 298500227071999) (ec59007_1512_1_2470 p r c d i)

private theorem ec59007_1512_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_753 (ec59007_1512_1_2157 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2157 p r c d i) (ec59007_1512_1_2476 p r c d i)

private theorem ec59007_1512_1_2547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_733 (ec59007_1512_1_2142 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_733 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2142 p d i) (ec59007_1512_1_2508 p r c d i)

private theorem ec59007_1512_1_2578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_703) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_703 (ec59007_1512_1_490 p) (ec59007_1512_1_2133 p d i) (ec59007_1512_1_2547 p r c d i)

private theorem ec59007_1512_1_2579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_703 (ec59007_1512_1_2133 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_703 (ec59007_1512_1_490 p) (ec59007_1512_1_2133 p d i) (ec59007_1512_1_2547 p r c d i)

private theorem ec59007_1512_1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_686 (ec59007_1512_1_161 p) (ec59007_1512_1_2125 p d i) (ec59007_1512_1_2579 p r c d i)

private theorem ec59007_1512_1_2602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_686 (ec59007_1512_1_2125 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_686 (ec59007_1512_1_161 p) (ec59007_1512_1_2125 p d i) (ec59007_1512_1_2579 p r c d i)

private theorem ec59007_1512_1_2608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1342 ec59007_1512_1_1306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2448 p r c d i (ec59007_1512_1_2441 p r c d i)

private theorem ec59007_1512_1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1342 ec59007_1512_1_1306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2608 p r c d i (ec59007_1512_1_429 p)

private theorem ec59007_1512_1_2630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_669 (ec59007_1512_1_2111 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_669 (ec59007_1512_1_627 p) (ec59007_1512_1_2111 p d i) (ec59007_1512_1_2602 p r c d i)

private theorem ec59007_1512_1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1761 Bool.false (nat_lit 65535) (ec59007_1512_1_2609 p r c d i)

private theorem ec59007_1512_1_2654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1803 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1772 ec59007_1512_1_1803) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1772 ec59007_1512_1_1803 Bool.false Bool.false (ec59007_1512_1_2631 p r c d i)

private theorem ec59007_1512_1_2655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_650 (ec59007_1512_1_484 p) (ec59007_1512_1_2095 p d i) (ec59007_1512_1_2630 p r c d i)

private theorem ec59007_1512_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_650 (ec59007_1512_1_2095 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_650 (ec59007_1512_1_484 p) (ec59007_1512_1_2095 p d i) (ec59007_1512_1_2630 p r c d i)

private theorem ec59007_1512_1_2669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_130 p) ec59007_1512_1_1118 → @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1178 ec59007_1512_1_1118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2240 p r c d i (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) ec59007_1512_1_1178 ec59007_1512_1_1118 (ec59007_1512_1_2655 p r c d i)

private theorem ec59007_1512_1_2673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_624 (ec59007_1512_1_2090 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_624 (ec59007_1512_1_176 p) (ec59007_1512_1_2090 p d i) (ec59007_1512_1_2656 p r c d i)

private theorem ec59007_1512_1_2700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_615 (ec59007_1512_1_2070 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_615 (ec59007_1512_1_946 p) (ec59007_1512_1_2070 p d i) (ec59007_1512_1_2673 p r c d i)

private theorem ec59007_1512_1_2725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_595 (ec59007_1512_1_2040 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_595 (ec59007_1512_1_1076 p) (ec59007_1512_1_2040 p d i) (ec59007_1512_1_2700 p r c d i)

private theorem ec59007_1512_1_2727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_1076 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_595 (ec59007_1512_1_1076 p) (ec59007_1512_1_2040 p d i) (ec59007_1512_1_2700 p r c d i)

private theorem ec59007_1512_1_2739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_161 p) ec59007_1512_1_1218 → @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1128 ec59007_1512_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_1076 p) (ec59007_1512_1_161 p) ec59007_1512_1_1128 ec59007_1512_1_1218 (ec59007_1512_1_2727 p r c d i)

private theorem ec59007_1512_1_2741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_571 (ec59007_1512_1_493 p) (ec59007_1512_1_2009 p d i) (ec59007_1512_1_2725 p r c d i)

private theorem ec59007_1512_1_2743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_571 (ec59007_1512_1_2009 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_571 (ec59007_1512_1_493 p) (ec59007_1512_1_2009 p d i) (ec59007_1512_1_2725 p r c d i)

private theorem ec59007_1512_1_2768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_535 (ec59007_1512_1_59 p) (ec59007_1512_1_1996 p d i) (ec59007_1512_1_2743 p r c d i)

private theorem ec59007_1512_1_2769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_535 (ec59007_1512_1_1996 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_535 (ec59007_1512_1_59 p) (ec59007_1512_1_1996 p d i) (ec59007_1512_1_2743 p r c d i)

private theorem ec59007_1512_1_2770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_535 (ec59007_1512_1_59 p) (ec59007_1512_1_1996 p d i) (ec59007_1512_1_2743 p r c d i)

private theorem ec59007_1512_1_2788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 995) ec59007_1512_1_1106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2242 p r c d i (ec59007_1512_1_59 p) ec59007_1512_1_1106 (nat_lit 995) (ec59007_1512_1_2768 p r c d i)

private theorem ec59007_1512_1_2789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 300) ec59007_1512_1_1098) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2237 p r c d i (ec59007_1512_1_59 p) ec59007_1512_1_1098 (nat_lit 300) (ec59007_1512_1_2770 p r c d i)

private theorem ec59007_1512_1_2791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_501 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_504 (ec59007_1512_1_501 p) (ec59007_1512_1_1970 p d i) (ec59007_1512_1_2769 p r c d i)

private theorem ec59007_1512_1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_504 (ec59007_1512_1_1970 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_504 (ec59007_1512_1_501 p) (ec59007_1512_1_1970 p d i) (ec59007_1512_1_2769 p r c d i)

private theorem ec59007_1512_1_2807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_490 p) ec59007_1512_1_1222 → @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1126 ec59007_1512_1_1222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_131 p) (ec59007_1512_1_490 p) ec59007_1512_1_1126 ec59007_1512_1_1222 (ec59007_1512_1_2788 p r c d i)

private theorem ec59007_1512_1_2809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_543 p) ec59007_1512_1_1071 → @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1085 ec59007_1512_1_1071) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) ec59007_1512_1_1085 ec59007_1512_1_1071 (ec59007_1512_1_2791 p r c d i)

private theorem ec59007_1512_1_2810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1937 p d i) (ec59007_1512_1_2792 p r c d i)

private theorem ec59007_1512_1_2811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_489 (ec59007_1512_1_1937 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1937 p d i) (ec59007_1512_1_2792 p r c d i)

private theorem ec59007_1512_1_2834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_465 (ec59007_1512_1_1919 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_465 (ec59007_1512_1_99 p i) (ec59007_1512_1_1919 p d) (ec59007_1512_1_2811 p r c d i)

private theorem ec59007_1512_1_2845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1772 ec59007_1512_1_1803) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2654 p r c d i (ec59007_1512_1_2499 p r c d i)

private theorem ec59007_1512_1_2861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_502 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_434 (ec59007_1512_1_502 p) (ec59007_1512_1_1873 p d) (ec59007_1512_1_2834 p r c d i)

private theorem ec59007_1512_1_2862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_434 (ec59007_1512_1_1873 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_434 (ec59007_1512_1_502 p) (ec59007_1512_1_1873 p d) (ec59007_1512_1_2834 p r c d i)

private theorem ec59007_1512_1_2883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_547 p) ec59007_1512_1_1004 → @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1036 ec59007_1512_1_1004) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_502 p) (ec59007_1512_1_547 p) ec59007_1512_1_1036 ec59007_1512_1_1004 (ec59007_1512_1_2861 p r c d i)

private theorem ec59007_1512_1_2888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_397 (ec59007_1512_1_1804 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_397 (ec59007_1512_1_547 p) (ec59007_1512_1_1804 p d) (ec59007_1512_1_2862 p r c d i)

private theorem ec59007_1512_1_2889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_397 (ec59007_1512_1_547 p) (ec59007_1512_1_1804 p d) (ec59007_1512_1_2862 p r c d i)

private theorem ec59007_1512_1_2918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_351 (ec59007_1512_1_1538 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_351 (ec59007_1512_1_822 p) (ec59007_1512_1_1538 p d) (ec59007_1512_1_2888 p r c d i)

private theorem ec59007_1512_1_2941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_312 (ec59007_1512_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_312 (ec59007_1512_1_185 d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2918 p r c d i)

private theorem ec59007_1512_1_2942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_185 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_312 (ec59007_1512_1_185 d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2918 p r c d i)

private theorem ec59007_1512_1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_533 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2941 p r c d i)

private theorem ec59007_1512_1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2941 p r c d i)

private theorem ec59007_1512_1_2964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_217 (ec59007_1512_1_1270 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2941 p r c d i)

private theorem ec59007_1512_1_2967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_493 p) ec59007_1512_1_1123 → @LE.le Real Real.instLE (ec59007_1512_1_185 d) (ec59007_1512_1_493 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_967 ec59007_1512_1_1123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2239 p r c d i (ec59007_1512_1_185 d) (ec59007_1512_1_493 p) ec59007_1512_1_967 ec59007_1512_1_1123 (ec59007_1512_1_2942 p r c d i)

private theorem ec59007_1512_1_2986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p))) ec59007_1512_1_943 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_533 p) ec59007_1512_1_943 (ec59007_1512_1_2962 p r c d i)

private theorem ec59007_1512_1_2987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_159 (ec59007_1512_1_945 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2964 p r c d i)

private theorem ec59007_1512_1_2989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2964 p r c d i)

private theorem ec59007_1512_1_2994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_223 p) ec59007_1512_1_1336 → @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_940 ec59007_1512_1_1336) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2240 p r c d i (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) ec59007_1512_1_940 ec59007_1512_1_1336 (ec59007_1512_1_2963 p r c d i)

private theorem ec59007_1512_1_3018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2987 p r c d i)

private theorem ec59007_1512_1_3019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_79 (ec59007_1512_1_701 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2987 p r c d i)

private theorem ec59007_1512_1_3020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_574 p) ec59007_1512_1_926 → @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_943 ec59007_1512_1_926) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_540 p) (ec59007_1512_1_574 p) ec59007_1512_1_943 ec59007_1512_1_926 (ec59007_1512_1_2986 p r c d i)

private theorem ec59007_1512_1_3039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294 (ec59007_1512_1_3019 p r c d i)

private theorem ec59007_1512_1_3040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_7 ec59007_1512_1_294 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294 (ec59007_1512_1_3019 p r c d i)

private theorem ec59007_1512_1_3043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_488)) (Nat.mul (nat_lit 100) ec59007_1512_1_897) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2242 p r c d i ec59007_1512_1_488 ec59007_1512_1_897 (nat_lit 100) (ec59007_1512_1_3018 p r c d i)

private theorem ec59007_1512_1_3074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 220254291792556280439161536971628871680)) (ec59007_1512_1_3040 p r c d i)

private theorem ec59007_1512_1_3077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_186 ec59007_1512_1_884 → @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_931 ec59007_1512_1_884) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2238 p r c d i ec59007_1512_1_519 ec59007_1512_1_186 ec59007_1512_1_931 ec59007_1512_1_884 (ec59007_1512_1_3043 p r c d i)

private theorem ec59007_1512_1_3097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1512_1_133) (Nat.mul (nat_lit 70) ec59007_1512_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2251 p r c d i (nat_lit 70) (ec59007_1512_1_3074 p r c d i)

private theorem ec59007_1512_1_3115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1128 ec59007_1512_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2739 p r c d i (ec59007_1512_1_2601 p r c d i)

private theorem ec59007_1512_1_3116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add (nat_lit 0) ec59007_1512_1_865) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2238 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_865 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_2233 p r c d i)) (ec59007_1512_1_3074 p r c d i)

private theorem ec59007_1512_1_3117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add (nat_lit 0) ec59007_1512_1_865) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3116 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1512_1_3122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1128 ec59007_1512_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3115 p r c d i (ec59007_1512_1_1155 p)

private theorem ec59007_1512_1_3137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 55063572948139070100830302910995365887)) ec59007_1512_1_888) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_888 Bool.true (nat_lit 55063572948139070100830302910995365887) (ec59007_1512_1_3117 p r c d i)

private theorem ec59007_1512_1_3141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1616 Bool.false (nat_lit 6553599) (ec59007_1512_1_3122 p r c d i)

private theorem ec59007_1512_1_3153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1126 ec59007_1512_1_1222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2807 p r c d i (ec59007_1512_1_2578 p r c d i)

private theorem ec59007_1512_1_3154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1126 ec59007_1512_1_1222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3153 p r c d i (ec59007_1512_1_387 p)

private theorem ec59007_1512_1_3160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1361 ec59007_1512_1_880) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_214 p) (ec59007_1512_1_532 p) ec59007_1512_1_1361 ec59007_1512_1_880 (ec59007_1512_1_2272 p r c d i (nat_lit 6) (ec59007_1512_1_2377 p r c d i)) (ec59007_1512_1_3039 p r c d i)

private theorem ec59007_1512_1_3161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1361 ec59007_1512_1_880) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3160 p r c d i (ec59007_1512_1_426 p)

private theorem ec59007_1512_1_3162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1439 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_915 ec59007_1512_1_1439) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_915 ec59007_1512_1_1439 Bool.true Bool.true (ec59007_1512_1_3137 p r c d i)

private theorem ec59007_1512_1_3171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1621 ec59007_1512_1_1923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1621 ec59007_1512_1_1923 Bool.false Bool.false (ec59007_1512_1_3141 p r c d i)

private theorem ec59007_1512_1_3173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_940 ec59007_1512_1_1336) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2994 p r c d i (ec59007_1512_1_2429 p r c d i)

private theorem ec59007_1512_1_3175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_940 ec59007_1512_1_1336) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3173 p r c d i (ec59007_1512_1_427 p)

private theorem ec59007_1512_1_3180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1614) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1614 Bool.false (nat_lit 6553599) (ec59007_1512_1_3154 p r c d i)

private theorem ec59007_1512_1_3186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1588) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1588 Bool.false (nat_lit 6553599) (ec59007_1512_1_3161 p r c d i)

private theorem ec59007_1512_1_3200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1595) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1595 Bool.false (nat_lit 6553599) (ec59007_1512_1_3175 p r c d i)

private theorem ec59007_1512_1_3207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1597 ec59007_1512_1_1626) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1597 ec59007_1512_1_1626 Bool.false Bool.false (ec59007_1512_1_3186 p r c d i)

private theorem ec59007_1512_1_3241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1178 ec59007_1512_1_1118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2669 p r c d i (ec59007_1512_1_2789 p r c d i)

private theorem ec59007_1512_1_3242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1178 ec59007_1512_1_1118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3241 p r c d i (ec59007_1512_1_390 p)

private theorem ec59007_1512_1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1592) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1592 Bool.false (nat_lit 6553599) (ec59007_1512_1_3242 p r c d i)

private theorem ec59007_1512_1_3291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_2005 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1606 ec59007_1512_1_2005) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1606 ec59007_1512_1_2005 Bool.false Bool.false (ec59007_1512_1_3263 p r c d i)

private theorem ec59007_1512_1_3439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1085 ec59007_1512_1_1071) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2809 p r c d i (ec59007_1512_1_2810 p r c d i)

private theorem ec59007_1512_1_3440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1085 ec59007_1512_1_1071) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3439 p r c d i (ec59007_1512_1_523 p)

private theorem ec59007_1512_1_3454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 4554751999)) ec59007_1512_1_1544) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1544 Bool.false (nat_lit 4554751999) (ec59007_1512_1_3440 p r c d i)

private theorem ec59007_1512_1_3496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_185 d) (ec59007_1512_1_493 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_967 ec59007_1512_1_1123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2967 p r c d i (ec59007_1512_1_2741 p r c d i)

private theorem ec59007_1512_1_3514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_967 ec59007_1512_1_1123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3496 p r c d i (ec59007_1512_1_2357 p d hd)

private theorem ec59007_1512_1_3533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1522 Bool.false (nat_lit 6553599) (ec59007_1512_1_3514 p r c d hd i)

private theorem ec59007_1512_1_3553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1653 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1528 ec59007_1512_1_1653) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1528 ec59007_1512_1_1653 Bool.false Bool.true (ec59007_1512_1_3533 p r c d hd i)

private theorem ec59007_1512_1_3554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1036 ec59007_1512_1_1004) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2883 p r c d i (ec59007_1512_1_2889 p r c d i)

private theorem ec59007_1512_1_3555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1036 ec59007_1512_1_1004) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3554 p r c d i (ec59007_1512_1_525 p)

private theorem ec59007_1512_1_3577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 2985002270759321599)) ec59007_1512_1_1509) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1509 Bool.false (nat_lit 2985002270759321599) (ec59007_1512_1_3555 p r c d i)

private theorem ec59007_1512_1_3591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1516 ec59007_1512_1_1555) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1516 ec59007_1512_1_1555 Bool.false Bool.false (ec59007_1512_1_3577 p r c d i)

private theorem ec59007_1512_1_3659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_943 ec59007_1512_1_926) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3020 p r c d i (ec59007_1512_1_2989 p r c d i)

private theorem ec59007_1512_1_3660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_943 ec59007_1512_1_926) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3659 p r c d i (ec59007_1512_1_534 p)

private theorem ec59007_1512_1_3665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1461) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1461 Bool.false (nat_lit 6553599) (ec59007_1512_1_3660 p r c d i)

private theorem ec59007_1512_1_3675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1475 ec59007_1512_1_1604) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1475 ec59007_1512_1_1604 Bool.false Bool.false (ec59007_1512_1_3665 p r c d i)

private theorem ec59007_1512_1_3702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_931 ec59007_1512_1_884) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3077 p r c d i (ec59007_1512_1_3097 p r c d i)

private theorem ec59007_1512_1_3703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_931 ec59007_1512_1_884) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3702 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_1512_1_3709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1606 ec59007_1512_1_2005) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3291 p r c d i (ec59007_1512_1_2845 p r c d i)

private theorem ec59007_1512_1_3713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1422) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1422 Bool.true (nat_lit 65535) (ec59007_1512_1_3703 p r c d i)

private theorem ec59007_1512_1_3723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_2083 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_2071 ec59007_1512_1_2083) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_2071 ec59007_1512_1_2083 Bool.false Bool.false (ec59007_1512_1_3709 p r c d i)

private theorem ec59007_1512_1_3762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1597 ec59007_1512_1_1626) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3207 p r c d i (ec59007_1512_1_3180 p r c d i)

private theorem ec59007_1512_1_3769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_1925 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1958 ec59007_1512_1_1925) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1958 ec59007_1512_1_1925 Bool.false Bool.false (ec59007_1512_1_3762 p r c d i)

private theorem ec59007_1512_1_3881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1475 ec59007_1512_1_1604) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3675 p r c d i (ec59007_1512_1_3200 p r c d i)

private theorem ec59007_1512_1_3888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_915 ec59007_1512_1_1439) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3162 p r c d i (ec59007_1512_1_3713 p r c d i)

private theorem ec59007_1512_1_3889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1516 ec59007_1512_1_1555) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3591 p r c d i (ec59007_1512_1_3454 p r c d i)

private theorem ec59007_1512_1_3971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1621 ec59007_1512_1_1923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3171 p r c d i (ec59007_1512_1_3889 p r c d i)

private theorem ec59007_1512_1_3990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1528 ec59007_1512_1_1653) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3553 p r c d hd i (ec59007_1512_1_3888 p r c d i)

private theorem ec59007_1512_1_3991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_2033 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1948 ec59007_1512_1_2033) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1948 ec59007_1512_1_2033 Bool.true Bool.false (ec59007_1512_1_3990 p r c d hd i)

private theorem ec59007_1512_1_3995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1958 ec59007_1512_1_1925) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3769 p r c d i (ec59007_1512_1_3881 p r c d i)

private theorem ec59007_1512_1_4016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_2071 ec59007_1512_1_2083) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3723 p r c d i (ec59007_1512_1_3995 p r c d i)

private theorem ec59007_1512_1_4038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1948 ec59007_1512_1_2033) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3991 p r c d hd i (ec59007_1512_1_3971 p r c d i)

private theorem ec59007_1512_1_4039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_2183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_2116 ec59007_1512_1_2183) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_2116 ec59007_1512_1_2183 Bool.true Bool.false (ec59007_1512_1_4038 p r c d hd i)

private theorem ec59007_1512_1_4063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_2116 ec59007_1512_1_2183) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4039 p r c d hd i (ec59007_1512_1_4016 p r c d i)

private theorem ec59007_1512_1_4065_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_2360 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_2351 ec59007_1512_1_2360 Bool.true Bool.true (ec59007_1512_1_4063 p r c d hd i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4065_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4065_q842_oai
