-- Prove2me | solution 1 for DerivativeChainPowerTransport.actual_power_energy_invariant
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T05:56:24.745832+00:00
-- url     : https://prove2.me/submissions/17ae2640-8b0f-4c58-a08e-6ccc1cc09f48

import Mathlib
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_a3.hex_e1.Def_DerivativeChainGini_PairDropPolynomialPower
import Definitions.hex_5a.hex_30.Def_DerivativeChainGini_PairDropSignedEnergy
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section

theorem multiset_sum_coe (s : Multiset ℂ) (f : ℂ → ℝ) :
    (s.map f).sum = ∑ i : s, f (i:ℂ) := by
  symm
  change ((Finset.univ : Finset s).val.map (fun i : s => f (i:ℂ))).sum = _
  rw [Multiset.map_univ]

theorem multisetPair_coe (s t : Multiset ℂ) :
    multisetPair s t = ∑ i : s, ∑ j : t, ‖(i:ℂ)-(j:ℂ)‖ := by
  unfold multisetPair
  simp_rw [multiset_sum_coe]

theorem multisetPair_symm (s t : Multiset ℂ) : multisetPair s t = multisetPair t s := by
  rw [multisetPair_coe, multisetPair_coe, Finset.sum_comm]
  simp_rw [norm_sub_rev]

theorem multisetPair_add_left (s t u : Multiset ℂ) :
    multisetPair (s+t) u = multisetPair s u+multisetPair t u := by
  simp only [multisetPair, Multiset.map_add, Multiset.sum_add]

theorem multisetPair_add_right (s t u : Multiset ℂ) :
    multisetPair s (t+u) = multisetPair s t+multisetPair s u := by
  simp only [multisetPair, Multiset.map_add, Multiset.sum_add, Multiset.sum_map_add]

theorem multisetPair_nsmul_left (s t : Multiset ℂ) (r : ℕ) :
    multisetPair (r • s) t = (r:ℝ)*multisetPair s t := by
  simp only [multisetPair, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

theorem multisetPair_nsmul_right (s t : Multiset ℂ) (r : ℕ) :
    multisetPair s (r • t) = (r:ℝ)*multisetPair s t := by
  rw [multisetPair_symm, multisetPair_nsmul_left, multisetPair_symm t s]

end
end DerivativeChainDivisorAnchor

end

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section

theorem power_derivative (P Q : ℂ[X]) (n r : ℕ) (hD : P.derivative = C (n:ℂ)*Q) :
    (powerSource P r).derivative = C (r*n:ℂ)*powerChild P Q r := by
  simp only [powerSource, powerChild, derivative_pow, hD, map_mul]
  ring

end
end DerivativeChainDivisorAnchor

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem monicDerivative_natDegree (p : Polynomial ℂ) (hn : p.natDegree ≠ 0) :
    (monicDerivative p).natDegree = p.natDegree - 1 := by
  rw [monicDerivative, natDegree_C_mul (inv_ne_zero (by exact_mod_cast hn)),
    natDegree_derivative]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
noncomputable section

theorem actual_normalized_power_derivative (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    monicDerivative (p^M)=p^(M-1)*monicDerivative p := by
  have hdC : (p.natDegree:ℂ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hD : p.derivative=C (p.natDegree:ℂ)*monicDerivative p := by
    rw [monicDerivative,← mul_assoc,← C_mul,mul_inv_cancel₀ hdC,map_one,one_mul]
  have hp := power_derivative p (monicDerivative p) p.natDegree M hD
  change (p^M).derivative=C ((M:ℂ)*p.natDegree)*(p^(M-1)*monicDerivative p) at hp
  rw [monicDerivative,natDegree_pow,hp]
  push_cast
  rw [← mul_assoc,← C_mul,inv_mul_cancel₀ (mul_ne_zero hMC hdC),map_one,one_mul]

theorem actual_power_critical_roots (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    (monicDerivative (p^M)).roots=(M-1) • p.roots+(monicDerivative p).roots := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have hq : monicDerivative p ≠ 0 := by
    intro h
    have hdeg := monicDerivative_natDegree p (by omega)
    rw [h,natDegree_zero] at hdeg
    omega
  rw [actual_normalized_power_derivative p hd M hM,roots_mul (mul_ne_zero (pow_ne_zero _ hp) hq),roots_pow]

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
noncomputable section

theorem power_parent_pair_sum (p : ℂ[X]) (M : ℕ) :
    rootPairSum (p^M) (p^M)=(M:ℝ)^2*rootPairSum p p := by
  change multisetPair (p^M).roots (p^M).roots=_
  rw [roots_pow,multisetPair_nsmul_left,multisetPair_nsmul_right]
  change (M:ℝ)*((M:ℝ)*rootPairSum p p)=_
  ring

theorem power_cross_pair_sum (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    rootPairSum (p^M) (monicDerivative (p^M))=
      (M:ℝ)*(M-1)*rootPairSum p p+(M:ℝ)*rootPairSum p (monicDerivative p) := by
  change multisetPair (p^M).roots (monicDerivative (p^M)).roots=_
  rw [roots_pow,actual_power_critical_roots p hd M hM,multisetPair_nsmul_left,
    multisetPair_add_right,multisetPair_nsmul_right,Nat.cast_sub hM]
  simp only [Nat.cast_one]
  change (M:ℝ)*((M-1)*rootPairSum p p+rootPairSum p (monicDerivative p))=_
  ring

theorem power_critical_pair_sum (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    rootPairSum (monicDerivative (p^M)) (monicDerivative (p^M))=
      (M-1:ℝ)^2*rootPairSum p p+2*(M-1)*rootPairSum p (monicDerivative p)+
        rootPairSum (monicDerivative p) (monicDerivative p) := by
  change multisetPair (monicDerivative (p^M)).roots (monicDerivative (p^M)).roots=_
  rw [actual_power_critical_roots p hd M hM]
  simp only [multisetPair_add_left,multisetPair_add_right,multisetPair_nsmul_left,
    multisetPair_nsmul_right,Nat.cast_sub hM,Nat.cast_one]
  rw [multisetPair_symm (monicDerivative p).roots p.roots]
  change (M-1:ℝ)*((M-1)*rootPairSum p p+
    rootPairSum p (monicDerivative p))+
    ((M-1)*rootPairSum p (monicDerivative p)+rootPairSum (monicDerivative p) (monicDerivative p))=_
  ring

theorem actual_power_energy_invariant (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    divisorEnergy (p^M) (monicDerivative (p^M))=divisorEnergy p (monicDerivative p) := by
  rw [divisorEnergy,power_cross_pair_sum p hd M hM,power_parent_pair_sum,
    power_critical_pair_sum p hd M hM,divisorEnergy]
  ring

end
end DerivativeChainPowerTransport

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
open DerivativeChainPowerTransport

theorem solution (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    divisorEnergy (p^M) (monicDerivative (p^M))=divisorEnergy p (monicDerivative p) := by
  exact DerivativeChainPowerTransport.actual_power_energy_invariant p hd M hM
