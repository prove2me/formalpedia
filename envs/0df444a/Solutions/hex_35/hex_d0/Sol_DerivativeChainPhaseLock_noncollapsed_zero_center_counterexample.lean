-- Prove2me | solution 1 for DerivativeChainPhaseLock.noncollapsed_zero_center_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:53:56.511383+00:00
-- url     : https://prove2.me/submissions/04afc5a1-0e56-43e5-b792-a2fdbd2db764

import Mathlib
import Definitions.hex_f3.hex_20.Def_DerivativeChainAnalytic_MomentErrorBounds
import Definitions.hex_92.hex_06.Def_DerivativeChainContinuation_AppellCoefficients
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate



set_option autoImplicit false
open Polynomial DerivativeChainContinuation
open DerivativeChainPhaseLock

theorem solution :
    let p : Polynomial ℂ := X^4-1;
    let A := p.derivative.roots;
    p.Monic ∧ p.natDegree=4 ∧
      (∀ z : ℂ,p.eval z=0 → ‖z‖=1 ∧ p.derivative.eval z ≠ 0) ∧
      p.eval 0 ≠ 0 ∧ A=Multiset.replicate 3 0 ∧
      (∀ z∈A,‖z-(0:ℂ)‖ ≤ 0) ∧ _root_.DerivativeChainContinuation.appellCoefficients p 1=0 ∧ _root_.DerivativeChainContinuation.appellCoefficients p 3=0 ∧
      |_root_.DerivativeChainPhaseLock.clusterImbalance A 0|=3 ∧ _root_.DerivativeChainPhaseLock.clusterErrorBudget A 0 0 3 0 0=0 ∧
      ¬ |_root_.DerivativeChainPhaseLock.clusterImbalance A 0| ≤ _root_.DerivativeChainPhaseLock.clusterErrorBudget A 0 0 3 0 0 := by
  dsimp only
  let p : Polynomial ℂ := X^4-1
  have hp : p.Monic := by
    simpa only [Polynomial.C_1] using monic_X_pow_sub_C (1:ℂ) (by decide : 4 ≠ 0)
  have hd : p.natDegree=4 := by
    simpa only [Polynomial.C_1] using (natDegree_X_pow_sub_C (n:=4) (r:=(1:ℂ)))
  have hder : p.derivative=C (4:ℂ)*X^3 := by
    norm_num [p,derivative_X_pow,Polynomial.C_ofNat]
  have hroots : p.derivative.roots=Multiset.replicate 3 0 := by
    rw [hder,roots_C_mul _ (by norm_num)]
    simp only [roots_X_pow,Multiset.nsmul_singleton]
  refine ⟨hp,hd,?_,?_,hroots,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hzpow : z^4=1 := by
      apply sub_eq_zero.mp
      simpa only [p,eval_sub,eval_pow,eval_X,eval_one] using hz
    have hn : ‖z‖^4=(1:ℝ)^4 := by rw [← norm_pow,hzpow]; norm_num
    have hnorm : ‖z‖=1 := (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide : 4 ≠ 0)).mp hn
    have hz0 : z ≠ 0 := by intro h; rw [h] at hzpow; norm_num at hzpow
    refine ⟨hnorm,?_⟩
    rw [hder,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz0)
  · norm_num [p]
  · rw [hroots]
    simp
  · norm_num [_root_.DerivativeChainContinuation.appellCoefficients,hd,p,Polynomial.coeff_one]
  · norm_num [_root_.DerivativeChainContinuation.appellCoefficients,hd,p,Polynomial.coeff_one]
  · norm_num [hroots,_root_.DerivativeChainPhaseLock.clusterImbalance]
  · norm_num [hroots,_root_.DerivativeChainPhaseLock.clusterErrorBudget]
  · norm_num [hroots,_root_.DerivativeChainPhaseLock.clusterImbalance,_root_.DerivativeChainPhaseLock.clusterErrorBudget]
