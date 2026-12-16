-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4055_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:04.262794+00:00
-- url     : https://prove2.me/submissions/937d8c63-824b-4d06-85d4-1741821805ce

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

private theorem ec59007_1512_1_2199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) ec59007_1512_1_133 ec59007_1512_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2206 p d i ec59007_1512_1_133 ec59007_1512_1_840

private theorem ec59007_1512_1_2227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) ec59007_1512_1_1323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_163 p))) (Nat.mul n ec59007_1512_1_1323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2207 p d i (ec59007_1512_1_163 p) ec59007_1512_1_1323

private theorem ec59007_1512_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_144 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_459 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec59007_1512_1_144 d) (ec59007_1512_1_459 p) hd (Real.log_natCast_nonneg d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 16) ec59007_1512_1_98 (ec59007_1512_1_647 p) (Nat.add ec59007_1512_1_394 ec59007_1512_1_458) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_493 p) (nat_lit 0) (ec59007_1512_1_128 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_719 p)) (ec59007_1512_1_718 p (nat_lit 1) (ec59007_1512_1_493 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_1512_1_1370 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_719 p) ec59007_1512_1_394 ec59007_1512_1_458 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_719 p) ec59007_1512_1_310 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_719 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_51 p) (nat_lit 0) ec59007_1512_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_719 p)) (ec59007_1512_1_716 p ec59007_1512_1_18 (ec59007_1512_1_51 p) (ec59007_1512_1_555 p) (ec59007_1512_1_723 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_495 p) (ec59007_1512_1_51 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 4004) ec59007_1512_1_81 (ec59007_1512_1_640 p) (Nat.add ec59007_1512_1_392 ec59007_1512_1_466) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_495 p) (nat_lit 0) (ec59007_1512_1_117 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_727 p)) (ec59007_1512_1_722 p (nat_lit 1) (ec59007_1512_1_495 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec59007_1512_1_1372 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_727 p) ec59007_1512_1_392 ec59007_1512_1_466 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_727 p) ec59007_1512_1_298 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_727 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) (nat_lit 0) ec59007_1512_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_727 p)) (ec59007_1512_1_724 p ec59007_1512_1_45 (ec59007_1512_1_59 p) (ec59007_1512_1_561 p) (ec59007_1512_1_717 p)) (ec59007_1512_1_1760 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_727 p) (ec59007_1512_1_143 p) (ec59007_1512_1_495 p) ec59007_1512_1_334 ec59007_1512_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_727 p) (ec59007_1512_1_59 p) ec59007_1512_1_237 (nat_lit 1000) (ec59007_1512_1_722 p ec59007_1512_1_45 (ec59007_1512_1_59 p) (ec59007_1512_1_561 p) (ec59007_1512_1_717 p))) (ec59007_1512_1_724 p (nat_lit 1) (ec59007_1512_1_495 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec59007_1512_1_1372 p)) (ec59007_1512_1_389 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) (ec59007_1512_1_575 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_719 p) (ec59007_1512_1_140 p) (ec59007_1512_1_493 p) ec59007_1512_1_289 ec59007_1512_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_719 p) (ec59007_1512_1_51 p) ec59007_1512_1_265 (nat_lit 3) (ec59007_1512_1_718 p ec59007_1512_1_18 (ec59007_1512_1_51 p) (ec59007_1512_1_555 p) (ec59007_1512_1_723 p))) (ec59007_1512_1_716 p (nat_lit 1) (ec59007_1512_1_493 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_1512_1_1370 p)) (ec59007_1512_1_391 p))))

private theorem ec59007_1512_1_2372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_797 (ec59007_1512_1_2186 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_797 (ec59007_1512_1_163 p) (ec59007_1512_1_2186 p d i) (ec59007_1512_1_2199 p d i)

private theorem ec59007_1512_1_2373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_797) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_797 (ec59007_1512_1_163 p) (ec59007_1512_1_2186 p d i) (ec59007_1512_1_2199 p d i)

private theorem ec59007_1512_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_776 (ec59007_1512_1_2175 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_776 (ec59007_1512_1_531 p) (ec59007_1512_1_2175 p d i) (ec59007_1512_1_2372 p d i)

private theorem ec59007_1512_1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_767 (ec59007_1512_1_2171 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_767 (ec59007_1512_1_155 p) (ec59007_1512_1_2171 p d i) (ec59007_1512_1_2387 p d i)

private theorem ec59007_1512_1_2416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_155 p))) (Nat.mul (nat_lit 300) ec59007_1512_1_1288) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2207 p d i (ec59007_1512_1_155 p) ec59007_1512_1_1288 (nat_lit 300) (ec59007_1512_1_2203 p d i ec59007_1512_1_767 (ec59007_1512_1_155 p) (ec59007_1512_1_2171 p d i) (ec59007_1512_1_2387 p d i))

private theorem ec59007_1512_1_2417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_155 p)) (Nat.mul (nat_lit 3) ec59007_1512_1_1282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2206 p d i (ec59007_1512_1_155 p) ec59007_1512_1_1282 (nat_lit 3) (ec59007_1512_1_2202 p d i ec59007_1512_1_767 (ec59007_1512_1_155 p) (ec59007_1512_1_2171 p d i) (ec59007_1512_1_2387 p d i))

private theorem ec59007_1512_1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_761 (ec59007_1512_1_2161 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_761 (ec59007_1512_1_529 p) (ec59007_1512_1_2161 p d i) (ec59007_1512_1_2390 p d i)

private theorem ec59007_1512_1_2426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_761 (ec59007_1512_1_529 p) (ec59007_1512_1_2161 p d i) (ec59007_1512_1_2390 p d i)

private theorem ec59007_1512_1_2430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_529 p) ec59007_1512_1_1261 → @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1301 ec59007_1512_1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_220 p) (ec59007_1512_1_529 p) ec59007_1512_1_1301 ec59007_1512_1_1261 (ec59007_1512_1_2416 p d i)

private theorem ec59007_1512_1_2454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1344 ec59007_1512_1_1314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_263 p) (ec59007_1512_1_531 p) ec59007_1512_1_1344 ec59007_1512_1_1314 (ec59007_1512_1_2227 p d i (nat_lit 10000) (ec59007_1512_1_2373 p d i)) (ec59007_1512_1_2202 p d i ec59007_1512_1_776 (ec59007_1512_1_531 p) (ec59007_1512_1_2175 p d i) (ec59007_1512_1_2372 p d i))

private theorem ec59007_1512_1_2456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1344 ec59007_1512_1_1314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2454 p d i (ec59007_1512_1_428 p)

private theorem ec59007_1512_1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_753 (ec59007_1512_1_2149 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2149 p d i) (ec59007_1512_1_2425 p d i)

private theorem ec59007_1512_1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 298500227071999)) ec59007_1512_1_1759) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1759 Bool.false (nat_lit 298500227071999) (ec59007_1512_1_2456 p d i)

private theorem ec59007_1512_1_2492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_733 (ec59007_1512_1_490 p) (ec59007_1512_1_2140 p d i) (ec59007_1512_1_2458 p d i)

private theorem ec59007_1512_1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_733 (ec59007_1512_1_2140 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_733 (ec59007_1512_1_490 p) (ec59007_1512_1_2140 p d i) (ec59007_1512_1_2458 p d i)

private theorem ec59007_1512_1_2517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_703) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_703 (ec59007_1512_1_161 p) (ec59007_1512_1_2135 p d i) (ec59007_1512_1_2493 p d i)

private theorem ec59007_1512_1_2518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_703 (ec59007_1512_1_2135 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_703 (ec59007_1512_1_161 p) (ec59007_1512_1_2135 p d i) (ec59007_1512_1_2493 p d i)

private theorem ec59007_1512_1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_686 (ec59007_1512_1_2121 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_686 (ec59007_1512_1_627 p) (ec59007_1512_1_2121 p d i) (ec59007_1512_1_2518 p d i)

private theorem ec59007_1512_1_2580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_669 (ec59007_1512_1_484 p) (ec59007_1512_1_2110 p d i) (ec59007_1512_1_2551 p d i)

private theorem ec59007_1512_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_669 (ec59007_1512_1_2110 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_669 (ec59007_1512_1_484 p) (ec59007_1512_1_2110 p d i) (ec59007_1512_1_2551 p d i)

private theorem ec59007_1512_1_2588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1301 ec59007_1512_1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2430 p d i (ec59007_1512_1_2426 p d i)

private theorem ec59007_1512_1_2589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1301 ec59007_1512_1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2588 p d i (ec59007_1512_1_429 p)

private theorem ec59007_1512_1_2594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_130 p) ec59007_1512_1_1111 → @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1171 ec59007_1512_1_1111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2210 p d i (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) ec59007_1512_1_1171 ec59007_1512_1_1111 (ec59007_1512_1_2580 p d i)

private theorem ec59007_1512_1_2597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_650 (ec59007_1512_1_2098 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_650 (ec59007_1512_1_176 p) (ec59007_1512_1_2098 p d i) (ec59007_1512_1_2582 p d i)

private theorem ec59007_1512_1_2603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1723) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1723 Bool.false (nat_lit 65535) (ec59007_1512_1_2589 p d i)

private theorem ec59007_1512_1_2622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1742 ec59007_1512_1_1773) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1742 ec59007_1512_1_1773 Bool.false Bool.false (ec59007_1512_1_2603 p d i)

private theorem ec59007_1512_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_624 (ec59007_1512_1_2082 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_624 (ec59007_1512_1_946 p) (ec59007_1512_1_2082 p d i) (ec59007_1512_1_2597 p d i)

private theorem ec59007_1512_1_2641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_1076 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_615) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_615 (ec59007_1512_1_1076 p) (ec59007_1512_1_2058 p d i) (ec59007_1512_1_2624 p d i)

private theorem ec59007_1512_1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_615 (ec59007_1512_1_2058 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_615 (ec59007_1512_1_1076 p) (ec59007_1512_1_2058 p d i) (ec59007_1512_1_2624 p d i)

private theorem ec59007_1512_1_2661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_161 p) ec59007_1512_1_1207 → @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1130 ec59007_1512_1_1207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_1076 p) (ec59007_1512_1_161 p) ec59007_1512_1_1130 ec59007_1512_1_1207 (ec59007_1512_1_2641 p d i)

private theorem ec59007_1512_1_2664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_595 (ec59007_1512_1_2037 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_595 (ec59007_1512_1_493 p) (ec59007_1512_1_2037 p d i) (ec59007_1512_1_2642 p d i)

private theorem ec59007_1512_1_2665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_595 (ec59007_1512_1_493 p) (ec59007_1512_1_2037 p d i) (ec59007_1512_1_2642 p d i)

private theorem ec59007_1512_1_2684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_571 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i) (ec59007_1512_1_2664 p d i)

private theorem ec59007_1512_1_2685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_571 (ec59007_1512_1_2015 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_571 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i) (ec59007_1512_1_2664 p d i)

private theorem ec59007_1512_1_2686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_571 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i) (ec59007_1512_1_2664 p d i)

private theorem ec59007_1512_1_2702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 300) ec59007_1512_1_1105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2206 p d i (ec59007_1512_1_59 p) ec59007_1512_1_1105 (nat_lit 300) (ec59007_1512_1_2684 p d i)

private theorem ec59007_1512_1_2703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 995) ec59007_1512_1_1099) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2207 p d i (ec59007_1512_1_59 p) ec59007_1512_1_1099 (nat_lit 995) (ec59007_1512_1_2686 p d i)

private theorem ec59007_1512_1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_501 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_535 (ec59007_1512_1_501 p) (ec59007_1512_1_1992 p d i) (ec59007_1512_1_2685 p d i)

private theorem ec59007_1512_1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_535 (ec59007_1512_1_1992 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_535 (ec59007_1512_1_501 p) (ec59007_1512_1_1992 p d i) (ec59007_1512_1_2685 p d i)

private theorem ec59007_1512_1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_490 p) ec59007_1512_1_1229 → @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1124 ec59007_1512_1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_131 p) (ec59007_1512_1_490 p) ec59007_1512_1_1124 ec59007_1512_1_1229 (ec59007_1512_1_2703 p d i)

private theorem ec59007_1512_1_2729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_543 p) ec59007_1512_1_1046 → @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1090 ec59007_1512_1_1046) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) ec59007_1512_1_1090 ec59007_1512_1_1046 (ec59007_1512_1_2705 p d i)

private theorem ec59007_1512_1_2733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_504 (ec59007_1512_1_1977 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_504 (ec59007_1512_1_99 p i) (ec59007_1512_1_1977 p d) (ec59007_1512_1_2706 p d i)

private theorem ec59007_1512_1_2745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_489 (ec59007_1512_1_1946 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1946 p d) (ec59007_1512_1_2733 p d i)

private theorem ec59007_1512_1_2746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1946 p d) (ec59007_1512_1_2733 p d i)

private theorem ec59007_1512_1_2765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_502 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_465 (ec59007_1512_1_502 p) (ec59007_1512_1_1917 p d) (ec59007_1512_1_2745 p d i)

private theorem ec59007_1512_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_465 (ec59007_1512_1_1917 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_465 (ec59007_1512_1_502 p) (ec59007_1512_1_1917 p d) (ec59007_1512_1_2745 p d i)

private theorem ec59007_1512_1_2784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_547 p) ec59007_1512_1_1002 → @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1028 ec59007_1512_1_1002) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_502 p) (ec59007_1512_1_547 p) ec59007_1512_1_1028 ec59007_1512_1_1002 (ec59007_1512_1_2765 p d i)

private theorem ec59007_1512_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_434 (ec59007_1512_1_1859 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_434 (ec59007_1512_1_547 p) (ec59007_1512_1_1859 p d) (ec59007_1512_1_2767 p d i)

private theorem ec59007_1512_1_2786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_434 (ec59007_1512_1_547 p) (ec59007_1512_1_1859 p d) (ec59007_1512_1_2767 p d i)

private theorem ec59007_1512_1_2797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1742 ec59007_1512_1_1773) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2622 p d i (ec59007_1512_1_2474 p d i)

private theorem ec59007_1512_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_397 (ec59007_1512_1_1648 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_397 (ec59007_1512_1_822 p) (ec59007_1512_1_1648 p d) (ec59007_1512_1_2785 p d i)

private theorem ec59007_1512_1_2824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_351 (ec59007_1512_1_1569 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_351 (ec59007_1512_1_185 d) (ec59007_1512_1_1569 p d) (ec59007_1512_1_2804 p d i)

private theorem ec59007_1512_1_2825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_185 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_351 (ec59007_1512_1_185 d) (ec59007_1512_1_1569 p d) (ec59007_1512_1_2804 p d i)

private theorem ec59007_1512_1_2838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_312 (ec59007_1512_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_312 (ec59007_1512_1_453 p d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2824 p d i)

private theorem ec59007_1512_1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_493 p) ec59007_1512_1_1125 → @LE.le Real Real.instLE (ec59007_1512_1_185 d) (ec59007_1512_1_493 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_960 ec59007_1512_1_1125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_185 d) (ec59007_1512_1_493 p) ec59007_1512_1_960 ec59007_1512_1_1125 (ec59007_1512_1_2825 p d i)

private theorem ec59007_1512_1_2864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2838 p d i)

private theorem ec59007_1512_1_2865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_533 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2838 p d i)

private theorem ec59007_1512_1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_217 (ec59007_1512_1_1270 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2838 p d i)

private theorem ec59007_1512_1_2884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p))) ec59007_1512_1_917 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1512_1_2201 p d i) (ec59007_1512_1_533 p) ec59007_1512_1_917 (ec59007_1512_1_2865 p d i)

private theorem ec59007_1512_1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_159 (ec59007_1512_1_945 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2866 p d i)

private theorem ec59007_1512_1_2887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2866 p d i)

private theorem ec59007_1512_1_2891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_223 p) ec59007_1512_1_1300 → @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_925 ec59007_1512_1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2210 p d i (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) ec59007_1512_1_925 ec59007_1512_1_1300 (ec59007_1512_1_2864 p d i)

private theorem ec59007_1512_1_2899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1130 ec59007_1512_1_1207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2661 p d i (ec59007_1512_1_2517 p d i)

private theorem ec59007_1512_1_2900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1130 ec59007_1512_1_1207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2899 p d i (ec59007_1512_1_1155 p)

private theorem ec59007_1512_1_2909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2886 p d i)

private theorem ec59007_1512_1_2910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_79 (ec59007_1512_1_701 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2886 p d i)

private theorem ec59007_1512_1_2911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_574 p) ec59007_1512_1_898 → @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_917 ec59007_1512_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_540 p) (ec59007_1512_1_574 p) ec59007_1512_1_917 ec59007_1512_1_898 (ec59007_1512_1_2884 p d i)

private theorem ec59007_1512_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1613) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1613 Bool.false (nat_lit 6553599) (ec59007_1512_1_2900 p d i)

private theorem ec59007_1512_1_2929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_7 ec59007_1512_1_294 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294 (ec59007_1512_1_2910 p d i)

private theorem ec59007_1512_1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294 (ec59007_1512_1_2910 p d i)

private theorem ec59007_1512_1_2933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_488)) (Nat.mul (nat_lit 100) ec59007_1512_1_889) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2207 p d i ec59007_1512_1_488 ec59007_1512_1_889 (nat_lit 100) (ec59007_1512_1_2909 p d i)

private theorem ec59007_1512_1_2937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1124 ec59007_1512_1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2720 p d i (ec59007_1512_1_2492 p d i)

private theorem ec59007_1512_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1124 ec59007_1512_1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2937 p d i (ec59007_1512_1_387 p)

private theorem ec59007_1512_1_2948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1922 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1624 ec59007_1512_1_1922) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1624 ec59007_1512_1_1922 Bool.false Bool.false (ec59007_1512_1_2921 p d i)

private theorem ec59007_1512_1_2952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 220254291792556280439161536971628871680)) (ec59007_1512_1_2929 p d i)

private theorem ec59007_1512_1_2955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) ec59007_1512_1_186 ec59007_1512_1_867 → @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_903 ec59007_1512_1_867) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2204 p d i ec59007_1512_1_519 ec59007_1512_1_186 ec59007_1512_1_903 ec59007_1512_1_867 (ec59007_1512_1_2933 p d i)

private theorem ec59007_1512_1_2960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1612) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1612 Bool.false (nat_lit 6553599) (ec59007_1512_1_2938 p d i)

private theorem ec59007_1512_1_2980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1512_1_133) (Nat.mul (nat_lit 70) ec59007_1512_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2220 p d i (nat_lit 70) (ec59007_1512_1_2952 p d i)

private theorem ec59007_1512_1_2997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add (nat_lit 0) ec59007_1512_1_840) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2204 p d i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_840 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_2201 p d i)) (ec59007_1512_1_2952 p d i)

private theorem ec59007_1512_1_2998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add (nat_lit 0) ec59007_1512_1_840) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2997 p d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1512_1_3023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 55063572948139070100830302910990778367)) ec59007_1512_1_875) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_875 Bool.true (nat_lit 55063572948139070100830302910990778367) (ec59007_1512_1_2998 p d i)

private theorem ec59007_1512_1_3045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1345 ec59007_1512_1_862) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_214 p) (ec59007_1512_1_532 p) ec59007_1512_1_1345 ec59007_1512_1_862 (ec59007_1512_1_2227 p d i (nat_lit 6) (ec59007_1512_1_2373 p d i)) (ec59007_1512_1_2930 p d i)

private theorem ec59007_1512_1_3048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1345 ec59007_1512_1_862) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3045 p d i (ec59007_1512_1_426 p)

private theorem ec59007_1512_1_3049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1171 ec59007_1512_1_1111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2594 p d i (ec59007_1512_1_2702 p d i)

private theorem ec59007_1512_1_3050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1419 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_894 ec59007_1512_1_1419) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_894 ec59007_1512_1_1419 Bool.true Bool.true (ec59007_1512_1_3023 p d i)

private theorem ec59007_1512_1_3051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1171 ec59007_1512_1_1111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3049 p d i (ec59007_1512_1_390 p)

private theorem ec59007_1512_1_3062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_925 ec59007_1512_1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2891 p d i (ec59007_1512_1_2417 p d i)

private theorem ec59007_1512_1_3063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_925 ec59007_1512_1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3062 p d i (ec59007_1512_1_427 p)

private theorem ec59007_1512_1_3078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1572) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1572 Bool.false (nat_lit 6553599) (ec59007_1512_1_3048 p d i)

private theorem ec59007_1512_1_3079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1593) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1593 Bool.false (nat_lit 6553599) (ec59007_1512_1_3051 p d i)

private theorem ec59007_1512_1_3086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1575) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1575 Bool.false (nat_lit 6553599) (ec59007_1512_1_3063 p d i)

private theorem ec59007_1512_1_3103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1622 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1578 ec59007_1512_1_1622) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1578 ec59007_1512_1_1622 Bool.false Bool.false (ec59007_1512_1_3078 p d i)

private theorem ec59007_1512_1_3104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1999 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1607 ec59007_1512_1_1999) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1607 ec59007_1512_1_1999 Bool.false Bool.false (ec59007_1512_1_3079 p d i)

private theorem ec59007_1512_1_3254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1090 ec59007_1512_1_1046) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2729 p d i (ec59007_1512_1_2746 p d i)

private theorem ec59007_1512_1_3255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1090 ec59007_1512_1_1046) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3254 p d i (ec59007_1512_1_523 p)

private theorem ec59007_1512_1_3282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 4554751999)) ec59007_1512_1_1534) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1534 Bool.false (nat_lit 4554751999) (ec59007_1512_1_3255 p d i)

private theorem ec59007_1512_1_3300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_185 d) (ec59007_1512_1_493 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_960 ec59007_1512_1_1125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2841 p d i (ec59007_1512_1_2665 p d i)

private theorem ec59007_1512_1_3333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_960 ec59007_1512_1_1125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3300 p d i (ec59007_1512_1_2357 p d hd)

private theorem ec59007_1512_1_3347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1523 Bool.false (nat_lit 6553599) (ec59007_1512_1_3333 p d hd i)

private theorem ec59007_1512_1_3364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1627 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1529 ec59007_1512_1_1627) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1529 ec59007_1512_1_1627 Bool.false Bool.true (ec59007_1512_1_3347 p d hd i)

private theorem ec59007_1512_1_3365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1028 ec59007_1512_1_1002) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2784 p d i (ec59007_1512_1_2786 p d i)

private theorem ec59007_1512_1_3366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1028 ec59007_1512_1_1002) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3365 p d i (ec59007_1512_1_525 p)

private theorem ec59007_1512_1_3391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 2985002270759321599)) ec59007_1512_1_1505) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1505 Bool.false (nat_lit 2985002270759321599) (ec59007_1512_1_3366 p d i)

private theorem ec59007_1512_1_3414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1517 ec59007_1512_1_1545) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1517 ec59007_1512_1_1545 Bool.false Bool.false (ec59007_1512_1_3391 p d i)

private theorem ec59007_1512_1_3573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_917 ec59007_1512_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2911 p d i (ec59007_1512_1_2887 p d i)

private theorem ec59007_1512_1_3574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_917 ec59007_1512_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3573 p d i (ec59007_1512_1_534 p)

private theorem ec59007_1512_1_3589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1434) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1434 Bool.false (nat_lit 6553599) (ec59007_1512_1_3574 p d i)

private theorem ec59007_1512_1_3599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1585 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1453 ec59007_1512_1_1585) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1453 ec59007_1512_1_1585 Bool.false Bool.false (ec59007_1512_1_3589 p d i)

private theorem ec59007_1512_1_3606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1607 ec59007_1512_1_1999) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3104 p d i (ec59007_1512_1_2797 p d i)

private theorem ec59007_1512_1_3617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_2081 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2069 ec59007_1512_1_2081) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_2069 ec59007_1512_1_2081 Bool.false Bool.false (ec59007_1512_1_3606 p d i)

private theorem ec59007_1512_1_3626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_903 ec59007_1512_1_867) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2955 p d i (ec59007_1512_1_2980 p d i)

private theorem ec59007_1512_1_3627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_903 ec59007_1512_1_867) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3626 p d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_1512_1_3633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 131071)) ec59007_1512_1_1404) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1404 Bool.true (nat_lit 131071) (ec59007_1512_1_3627 p d i)

private theorem ec59007_1512_1_3670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1578 ec59007_1512_1_1622) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3103 p d i (ec59007_1512_1_2960 p d i)

private theorem ec59007_1512_1_3681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1914 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1955 ec59007_1512_1_1914) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1955 ec59007_1512_1_1914 Bool.false Bool.false (ec59007_1512_1_3670 p d i)

private theorem ec59007_1512_1_3809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1517 ec59007_1512_1_1545) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3414 p d i (ec59007_1512_1_3282 p d i)

private theorem ec59007_1512_1_3816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1453 ec59007_1512_1_1585) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3599 p d i (ec59007_1512_1_3086 p d i)

private theorem ec59007_1512_1_3831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_894 ec59007_1512_1_1419) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3050 p d i (ec59007_1512_1_3633 p d i)

private theorem ec59007_1512_1_3924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1624 ec59007_1512_1_1922) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2948 p d i (ec59007_1512_1_3809 p d i)

private theorem ec59007_1512_1_3960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1529 ec59007_1512_1_1627) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3364 p d hd i (ec59007_1512_1_3831 p d i)

private theorem ec59007_1512_1_3965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_2032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1940 ec59007_1512_1_2032) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1940 ec59007_1512_1_2032 Bool.true Bool.false (ec59007_1512_1_3960 p d hd i)

private theorem ec59007_1512_1_3987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1955 ec59007_1512_1_1914) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3681 p d i (ec59007_1512_1_3816 p d i)

private theorem ec59007_1512_1_4010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2069 ec59007_1512_1_2081) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3617 p d i (ec59007_1512_1_3987 p d i)

private theorem ec59007_1512_1_4018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1940 ec59007_1512_1_2032) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3965 p d hd i (ec59007_1512_1_3924 p d i)

private theorem ec59007_1512_1_4020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_2179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2115 ec59007_1512_1_2179) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_2115 ec59007_1512_1_2179 Bool.true Bool.false (ec59007_1512_1_4018 p d hd i)

private theorem ec59007_1512_1_4053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2115 ec59007_1512_1_2179) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4020 p d hd i (ec59007_1512_1_4010 p d i)

private theorem ec59007_1512_1_4055_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_2359 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2347 ec59007_1512_1_2359) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (hd : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_2347 ec59007_1512_1_2359 Bool.true Bool.true (ec59007_1512_1_4053 p d hd i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4055_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4055_q842_oai
