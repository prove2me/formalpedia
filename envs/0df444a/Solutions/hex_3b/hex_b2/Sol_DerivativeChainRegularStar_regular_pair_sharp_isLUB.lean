-- Prove2me | solution 1 for DerivativeChainRegularStar.regular_pair_sharp_isLUB
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:52:38.194681+00:00
-- url     : https://prove2.me/submissions/0b85900f-6df6-4676-82d5-2aa244e42c9a

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_74.hex_a5.Def_DerivativeChainAnalytic_RegularStarStatements
import Definitions.hex_bb.hex_4c.Def_DerivativeChainContinuation_EndpointCost
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_fc.hex_68.Def_DerivativeChainGini_DivisorRootTransport
import Definitions.hex_79.hex_60.Def_DerivativeChainGini_GiniBinomialFamily
import Definitions.hex_a3.hex_e1.Def_DerivativeChainGini_PairDropPolynomialPower
import Definitions.hex_5a.hex_30.Def_DerivativeChainGini_PairDropSignedEnergy
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_20.hex_d7.Thm_DerivativeChainContinuation_finiteEndpointCost_lipschitz
import Theorems.hex_43.hex_91.Thm_DerivativeChainPrefixLaws_finite_linear_duality_of_min
import Theorems.hex_84.hex_8a.Thm_DerivativeChainPrefixLaws_nonnegative_linear_fiber_isCompact_of_bound
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainRegularStar
end DerivativeChainRegularStar

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial
namespace DerivativeChainGiniFamily
noncomputable section

theorem base_monic (n : ℕ) : (base n).Monic := by
  simpa [base] using monic_X_pow_sub_C (R := ℂ) 1 (n := n+2) (by omega)

theorem slot_root (n : ℕ) (i : Slots n) : (i : ℂ)^(n+2) = 1 := by
  have hi := (mem_roots (base_monic n).ne_zero).mp (Multiset.coe_mem (x := i))
  simpa [base, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] using hi

theorem slot_norm (n : ℕ) (i : Slots n) : ‖(i : ℂ)‖ = 1 := by
  have hi := congrArg norm (slot_root n i)
  simp only [norm_pow, norm_one] at hi
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) (by omega : n+2 ≠ 0)).mp (by simpa using hi)

end
end DerivativeChainGiniFamily

end

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section
attribute [local instance] Classical.propDecidable

theorem rootSum_coe (P : ℂ[X]) (f : ℂ → ℝ) : rootSum P f = ∑ i : P.roots, f (i:ℂ) := by
  symm
  change ((Finset.univ : Finset P.roots).val.map (fun i : P.roots => f (i:ℂ))).sum = _
  rw [Multiset.map_univ]
  rfl

theorem root_card (P : ℂ[X]) : Fintype.card P.roots = P.natDegree := by
  rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]

theorem product_root_coupling (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    UniformRootCoupling P Q (fun _ _ => (1/(P.natDegree:ℝ))*(1/(Q.natDegree:ℝ))) := by
  have hp : (P.natDegree:ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hq : (Q.natDegree:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  constructor
  · intro i j
    positivity
  constructor
  · intro i
    simp only [Finset.sum_const, Finset.card_univ, root_card, nsmul_eq_mul]
    field_simp
  · intro j
    simp only [Finset.sum_const, Finset.card_univ, root_card, nsmul_eq_mul]
    field_simp

end
end DerivativeChainDivisorAnchor

end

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

theorem power_source_roots (P : ℂ[X]) (r : ℕ) : (powerSource P r).roots = r • P.roots := by
  simp only [powerSource, roots_pow]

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

def rootExpectation (p : ℂ[X]) (f : ℂ → ℝ) : ℝ := rootSum p f/(p.natDegree:ℝ)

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

theorem power_root_sum (p : ℂ[X]) (M : ℕ) (f : ℂ → ℝ) :
    rootSum (p^M) f=(M:ℝ)*rootSum p f := by
  change rootSum (powerSource p M) f=_
  simp only [rootSum,power_source_roots,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]

theorem power_critical_root_sum (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootSum (monicDerivative (p^M)) f=(M-1:ℕ)*rootSum p f+rootSum (monicDerivative p) f := by
  simp only [rootSum,actual_power_critical_roots p hd M hM,Multiset.map_add,
    Multiset.sum_add,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]

theorem power_source_root_law (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootExpectation (p^M) f=rootExpectation p f := by
  unfold rootExpectation
  rw [power_root_sum,natDegree_pow]
  push_cast
  have hdR : (p.natDegree:ℝ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  field_simp

theorem power_critical_root_law (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootExpectation (monicDerivative (p^M)) f=
      ((M:ℝ)*p.natDegree-p.natDegree)/((M:ℝ)*p.natDegree-1)*rootExpectation p f+
      ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1)*rootExpectation (monicDerivative p) f := by
  have hMd : 2 ≤ p.natDegree*M := by nlinarith
  have hdR : (p.natDegree:ℝ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  have hd1R : (p.natDegree:ℝ)-1 ≠ 0 := by
    have h : (2:ℝ) ≤ p.natDegree := by exact_mod_cast hd
    linarith
  have hMd1R : (M:ℝ)*p.natDegree-1 ≠ 0 := by
    have h : (2:ℝ) ≤ p.natDegree*M := by exact_mod_cast hMd
    nlinarith
  unfold rootExpectation
  rw [power_critical_root_sum p hd M hM,monicDerivative_natDegree p (by omega),
    monicDerivative_natDegree (p^M) (by rw [natDegree_pow]; exact Nat.mul_ne_zero (by omega) (by omega)),natDegree_pow]
  rw [Nat.cast_sub (by omega : 1 ≤ p.natDegree),Nat.cast_sub (by nlinarith : 1 ≤ M*p.natDegree),Nat.cast_sub hM]
  push_cast
  field_simp <;> ring

theorem power_critical_root_law_convex (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    let t := ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1);
    rootExpectation (monicDerivative (p^M)) f=
      (1-t)*rootExpectation p f+t*rootExpectation (monicDerivative p) f := by
  dsimp only
  rw [power_critical_root_law p hd M hM]
  have hMd : 2 ≤ p.natDegree*M := by nlinarith
  have hn : (M:ℝ)*p.natDegree-1 ≠ 0 := by
    have h : (2:ℝ) ≤ p.natDegree*M := by exact_mod_cast hMd
    nlinarith
  field_simp <;> ring

theorem power_mixture_coefficient (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    0 < ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1) ∧
      ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1) ≤ 1 := by
  have hdR : (2:ℝ) ≤ p.natDegree := by exact_mod_cast hd
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hden : 0 < (M:ℝ)*p.natDegree-1 := by nlinarith
  constructor
  · exact div_pos (by linarith) hden
  · apply (div_le_one hden).2
    nlinarith

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation

theorem finiteEndpointCost_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (x : ι → ℂ) (v : ℂ) :
    ∃ i, finiteEndpointCost c x v = c i + ‖x i-v‖ := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => c i+‖x i-v‖) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · apply ciInf_le
    exact ⟨c i+‖x i-v‖, by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ j)⟩
  · exact le_ciInf fun j => hi j (Finset.mem_univ j)

theorem finiteEndpointCost_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (x : ι → ℂ) (v : ℂ) (i : ι) :
    finiteEndpointCost c x v ≤ c i+‖x i-v‖ := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => c j+‖x j-v‖) Finset.univ_nonempty
  apply ciInf_le
  exact ⟨c j+‖x j-v‖, by rintro _ ⟨k,rfl⟩; exact hj k (Finset.mem_univ k)⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem nonnegative_linear_min_of_bound {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (c B w0 : ι → ℝ)
    (hw0 : ∀ i,0 ≤ w0 i) (hA0 : A w0=b)
    (hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=b → ∀ i,w i ≤ B i) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ A p=b ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → (∑ i,p i*c i) ≤ ∑ i,q i*c i := by
  obtain ⟨p,hp,hmin⟩ := (nonnegative_linear_fiber_isCompact_of_bound A b B hbound).exists_isMinOn
    ⟨w0,hw0,hA0⟩ (show ContinuousOn (fun w : ι → ℝ => ∑ i,w i*c i)
      {w | (∀ i,0 ≤ w i) ∧ A w=b} by fun_prop)
  exact ⟨p,hp.1,hp.2,fun q hq hAq => hmin ⟨hq,hAq⟩⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainPrefixLaws
namespace DerivativeChainPowerTransport
noncomputable section

def rootMarginalMap (P Q : ℂ[X]) :
    ((P.roots × Q.roots) → ℝ) →ₗ[ℝ] ((P.roots → ℝ) × (Q.roots → ℝ)) where
  toFun p := (fun i => ∑ j,p (i,j),fun j => ∑ i,p (i,j))
  map_add' p q := by ext i <;> simp [Finset.sum_add_distrib]
  map_smul' c p := by ext i <;> simp [Finset.mul_sum]

theorem rootExpectation_coe (p : ℂ[X]) (f : ℂ → ℝ) :
    rootExpectation p f=∑ i : p.roots,(1/(p.natDegree:ℝ))*f i := by
  rw [rootExpectation,rootSum_coe,← Finset.mul_sum]
  ring

theorem root_transport_minimum (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ q : P.roots → Q.roots → ℝ,UniformRootCoupling P Q q ∧
      ∀ v,UniformRootCoupling P Q v → uniformRootTransportCost P Q q ≤ uniformRootTransportCost P Q v := by
  classical
  let b : (P.roots → ℝ) × (Q.roots → ℝ) :=
    (fun _ => 1/(P.natDegree:ℝ),fun _ => 1/(Q.natDegree:ℝ))
  let p0 : P.roots × Q.roots → ℝ := fun _ => (1/(P.natDegree:ℝ))*(1/(Q.natDegree:ℝ))
  have hprod := product_root_coupling P Q hP hQ
  have h0 : ∀ ij,0 ≤ p0 ij := fun ij => hprod.1 ij.1 ij.2
  have hA0 : rootMarginalMap P Q p0=b := by
    apply Prod.ext <;> funext i
    · exact hprod.2.1 i
    · exact hprod.2.2 i
  have hbound : ∀ p : P.roots × Q.roots → ℝ,
      (∀ ij,0 ≤ p ij) → rootMarginalMap P Q p=b → ∀ ij,p ij ≤ 1 := by
    intro p hp hA ij
    have hr : (∑ j,p (ij.1,j))=1/(P.natDegree:ℝ) := congrFun (congrArg Prod.fst hA) ij.1
    have hi := Finset.single_le_sum (fun j _ => hp (ij.1,j)) (Finset.mem_univ ij.2)
    have hb : 1/(P.natDegree:ℝ) ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hP : (0:ℝ) < P.natDegree)).2
      exact_mod_cast hP
    exact hi.trans (hr.trans_le hb)
  obtain ⟨p,hp,hA,hmin⟩ := nonnegative_linear_min_of_bound (rootMarginalMap P Q) b
    (fun ij => ‖(ij.1:ℂ)-(ij.2:ℂ)‖) (fun _ => 1) p0 h0 hA0 hbound
  let q : P.roots → Q.roots → ℝ := fun i j => p (i,j)
  have hq : UniformRootCoupling P Q q := by
    refine ⟨(fun i j => hp (i,j)),?_,?_⟩
    · intro i; exact congrFun (congrArg Prod.fst hA) i
    · intro j; exact congrFun (congrArg Prod.snd hA) j
  refine ⟨q,hq,?_⟩
  intro v hv
  have hvA : rootMarginalMap P Q (fun ij => v ij.1 ij.2)=b := by
    apply Prod.ext <;> funext i
    · exact hv.2.1 i
    · exact hv.2.2 i
  have h := hmin (fun ij => v ij.1 ij.2) (fun ij => hv.1 ij.1 ij.2) hvA
  simpa only [Fintype.sum_prod_type,q,uniformRootTransportCost] using h

theorem root_transport_attained (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ q : P.roots → Q.roots → ℝ,UniformRootCoupling P Q q ∧
      uniformRootTransportCost P Q q=uniformRootW1 P Q := by
  obtain ⟨q,hq,hmin⟩ := root_transport_minimum P Q hP hQ
  refine ⟨q,hq,?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨q,hq,rfl⟩,?_⟩
  rintro t ⟨v,hv,rfl⟩
  exact hmin v hv

theorem root_coupling_test_bound (P Q : ℂ[X]) (q : P.roots → Q.roots → ℝ)
    (hq : UniformRootCoupling P Q q) (f : ℂ → ℝ)
    (hf : ∀ z w,|f z-f w| ≤ ‖z-w‖) :
    rootExpectation P f-rootExpectation Q f ≤ uniformRootTransportCost P Q q := by
  have hp : rootExpectation P f=∑ i,∑ j,q i j*f i := by
    rw [rootExpectation_coe]
    simp only [← Finset.sum_mul,hq.2.1]
  have ht : rootExpectation Q f=∑ i,∑ j,q i j*f j := by
    rw [rootExpectation_coe,Finset.sum_comm]
    simp only [← Finset.sum_mul,hq.2.2]
  rw [hp,ht,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf i j)) (hq.1 i j)

theorem root_W1_test_bound (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree)
    (f : ℂ → ℝ) (hf : ∀ z w,|f z-f w| ≤ ‖z-w‖) :
    rootExpectation P f-rootExpectation Q f ≤ uniformRootW1 P Q := by
  obtain ⟨q,hq,hcost⟩ := root_transport_attained P Q hP hQ
  rw [← hcost]
  exact root_coupling_test_bound P Q q hq f hf

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainPrefixLaws
namespace DerivativeChainPowerTransport
noncomputable section

theorem root_transport_dual_slots (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ (α : P.roots → ℝ) (β : Q.roots → ℝ),
      (∀ i j,α i+β j ≤ ‖(i:ℂ)-(j:ℂ)‖) ∧
      (∑ i,(1/(P.natDegree:ℝ))*α i)+(∑ j,(1/(Q.natDegree:ℝ))*β j)=uniformRootW1 P Q := by
  classical
  obtain ⟨q,hq,hmin⟩ := root_transport_minimum P Q hP hQ
  let b : (P.roots → ℝ) × (Q.roots → ℝ) :=
    (fun _ => 1/(P.natDegree:ℝ),fun _ => 1/(Q.natDegree:ℝ))
  let p : P.roots × Q.roots → ℝ := fun ij => q ij.1 ij.2
  let p0 : P.roots × Q.roots → ℝ := fun _ => (1/(P.natDegree:ℝ))*(1/(Q.natDegree:ℝ))
  let c := costLinearMap (fun ij : P.roots × Q.roots => ‖(ij.1:ℂ)-(ij.2:ℂ)‖)
  have hAp : rootMarginalMap P Q p=b := by
    apply Prod.ext <;> funext i
    · exact hq.2.1 i
    · exact hq.2.2 i
  have hprod := product_root_coupling P Q hP hQ
  have hA0 : rootMarginalMap P Q p0=b := by
    apply Prod.ext <;> funext i
    · exact hprod.2.1 i
    · exact hprod.2.2 i
  have hpos : ∀ ij,0 < p0 ij := by
    intro ij
    dsimp [p0]
    exact mul_pos (div_pos zero_lt_one (by exact_mod_cast hP)) (div_pos zero_lt_one (by exact_mod_cast hQ))
  have hpmin : ∀ v : P.roots × Q.roots → ℝ,(∀ ij,0 ≤ v ij) → rootMarginalMap P Q v=b → c p ≤ c v := by
    intro v hv hAv
    have hvc : UniformRootCoupling P Q (fun i j => v (i,j)) := by
      refine ⟨(fun i j => hv (i,j)),?_,?_⟩
      · intro i; exact congrFun (congrArg Prod.fst hAv) i
      · intro j; exact congrFun (congrArg Prod.snd hAv) j
    simpa only [c,costLinearMap,LinearMap.coe_mk,AddHom.coe_mk,p,Fintype.sum_prod_type,uniformRootTransportCost] using hmin _ hvc
  obtain ⟨y,hyb,hy⟩ := finite_linear_duality_of_min (rootMarginalMap P Q) c b p p0
    (fun ij => hq.1 ij.1 ij.2) hAp hA0 hpos hpmin
  let α : P.roots → ℝ := fun i => y (Pi.single i 1,0)
  let β : Q.roots → ℝ := fun j => y (0,Pi.single j 1)
  have hunit (i : P.roots) (j : Q.roots) :
      rootMarginalMap P Q (Pi.single (i,j) 1)=(Pi.single i 1,Pi.single j 1) := by
    apply Prod.ext
    · funext k
      by_cases h : i=k
      · subst k
        simp only [rootMarginalMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq,
          true_and,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      · simp [rootMarginalMap,Pi.single_apply,Prod.mk.injEq,h,eq_comm]
    · funext k
      by_cases h : j=k
      · subst k
        simp only [rootMarginalMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq,
          and_true,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      · simp [rootMarginalMap,Pi.single_apply,Prod.mk.injEq,h,eq_comm]
  have hineq (i : P.roots) (j : Q.roots) : α i+β j ≤ ‖(i:ℂ)-(j:ℂ)‖ := by
    have h := hy (Pi.single (i,j) 1) (by intro ij; simp [Pi.single_apply]; split_ifs <;> norm_num)
    rw [hunit] at h
    have he : ((Pi.single i (1:ℝ) : P.roots → ℝ),(Pi.single j (1:ℝ) : Q.roots → ℝ))=
        ((Pi.single i 1,0) : (P.roots → ℝ) × (Q.roots → ℝ))+
        ((0,Pi.single j 1) : (P.roots → ℝ) × (Q.roots → ℝ)) := by simp
    rw [he,map_add] at h
    simpa only [α,β,c,costLinearMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  have hbrepr : b=(∑ i : P.roots,(1/(P.natDegree:ℝ)) • ((Pi.single i 1,0) : (P.roots → ℝ) × (Q.roots → ℝ)))+
      ∑ j : Q.roots,(1/(Q.natDegree:ℝ)) • ((0,Pi.single j 1) : (P.roots → ℝ) × (Q.roots → ℝ)) := by
    apply Prod.ext <;> funext k <;> simp [b,Finset.sum_apply,Pi.single_apply,eq_comm,Prod.fst_sum,Prod.snd_sum]
  have hcost : c p=uniformRootTransportCost P Q q := by
    simp only [c,costLinearMap,LinearMap.coe_mk,AddHom.coe_mk,p,Fintype.sum_prod_type,uniformRootTransportCost]
  have hW : uniformRootTransportCost P Q q=uniformRootW1 P Q := by
    symm
    apply IsLeast.csInf_eq
    exact ⟨⟨q,hq,rfl⟩,fun t ht => by obtain ⟨v,hv,rfl⟩ := ht; exact hmin v hv⟩
  refine ⟨α,β,hineq,?_⟩
  calc
    _ = y b := by
      rw [hbrepr,map_add,map_sum,map_sum]
      simp only [map_smul,smul_eq_mul,α,β]
    _ = c p := hyb
    _ = uniformRootW1 P Q := hcost.trans hW

theorem root_W1_lipschitz_dual (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ f : ℂ → ℝ,(∀ z w,|f z-f w| ≤ ‖z-w‖) ∧
      rootExpectation P f-rootExpectation Q f=uniformRootW1 P Q := by
  classical
  letI : Nonempty Q.roots := Fintype.card_pos_iff.mp (by rw [root_card]; exact hQ)
  obtain ⟨α,β,hineq,hobj⟩ := root_transport_dual_slots P Q hP hQ
  let f : ℂ → ℝ := finiteEndpointCost (fun j : Q.roots => -β j) (fun j => (j:ℂ))
  have hf : ∀ z w,|f z-f w| ≤ ‖z-w‖ := finiteEndpointCost_lipschitz _ _
  have hα (i : P.roots) : α i ≤ f i := by
    obtain ⟨j,hj⟩ := finiteEndpointCost_attained (fun j : Q.roots => -β j) (fun j => (j:ℂ)) (i:ℂ)
    change f i= -β j+‖(j:ℂ)-(i:ℂ)‖ at hj
    rw [hj,norm_sub_rev (j:ℂ) (i:ℂ)]
    linarith [hineq i j]
  have hβ (j : Q.roots) : f j ≤ -β j := by
    have h := finiteEndpointCost_le (fun j : Q.roots => -β j) (fun j => (j:ℂ)) (j:ℂ) j
    simpa only [sub_self,norm_zero,add_zero] using h
  have hleft : (∑ i,(1/(P.natDegree:ℝ))*α i) ≤ rootExpectation P f := by
    rw [rootExpectation_coe]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hα i) (by positivity))
  have hright : rootExpectation Q f ≤ -(∑ j,(1/(Q.natDegree:ℝ))*β j) := by
    rw [rootExpectation_coe,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hβ j) (by positivity : 0 ≤ 1/(Q.natDegree:ℝ))
  refine ⟨f,hf,le_antisymm (root_W1_test_bound P Q hP hQ f hf) ?_⟩
  linarith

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

theorem power_root_law_difference (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootExpectation (p^M) f-rootExpectation (monicDerivative (p^M)) f=
      (((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1))*
        (rootExpectation p f-rootExpectation (monicDerivative p) f) := by
  rw [power_source_root_law p hd M hM,power_critical_root_law_convex p hd M hM]
  ring

theorem actual_polynomial_power_W1 (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    uniformRootW1 (p^M) (monicDerivative (p^M))=
      (((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1))*uniformRootW1 p (monicDerivative p) := by
  have hp : 0 < p.natDegree := by omega
  have hq : 0 < (monicDerivative p).natDegree := by rw [monicDerivative_natDegree p (by omega)]; omega
  have hMd : 2 ≤ M*p.natDegree := by nlinarith
  have hpM : 0 < (p^M).natDegree := by rw [natDegree_pow]; positivity
  have hqM : 0 < (monicDerivative (p^M)).natDegree := by
    rw [monicDerivative_natDegree (p^M) (by omega),natDegree_pow]
    omega
  have ht := (power_mixture_coefficient p hd M hM).1.le
  obtain ⟨f,hf,hbase⟩ := root_W1_lipschitz_dual p (monicDerivative p) hp hq
  obtain ⟨g,hg,hpow⟩ := root_W1_lipschitz_dual (p^M) (monicDerivative (p^M)) hpM hqM
  apply le_antisymm
  · rw [← hpow,power_root_law_difference p hd M hM]
    exact mul_le_mul_of_nonneg_left (root_W1_test_bound p (monicDerivative p) hp hq g hg) ht
  · rw [← hbase,← power_root_law_difference p hd M hM]
    exact root_W1_test_bound (p^M) (monicDerivative (p^M)) hpM hqM f hf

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

theorem actual_power_pair_drop (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    pairDrop (p^M) (monicDerivative (p^M))=
      (M:ℝ)*p.natDegree*rootAnchor p (monicDerivative p)+divisorEnergy p (monicDerivative p) := by
  rw [pairDrop,power_parent_pair_sum,power_critical_pair_sum p hd M hM,rootAnchor,divisorEnergy]
  have hdR : (p.natDegree:ℝ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  field_simp <;> ring

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
noncomputable section

instance star_degree_neZero (n : ℕ) : NeZero (n+2) := ⟨by omega⟩
def halfAngle (n : ℕ) : ℝ := Real.pi/(2*(n+2:ℝ))
def starUnityRoot (n : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(n+2))
def polygonPoint (n : ℕ) (i : ZMod (n+2)) : ℂ := starUnityRoot n ^ i.val

theorem starUnityRoot_primitive (n : ℕ) : IsPrimitiveRoot (starUnityRoot n) (n+2) := by
  simpa only [starUnityRoot,Nat.cast_add,Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp (n+2) (by omega)

theorem starUnityRoot_norm (n : ℕ) : ‖starUnityRoot n‖=1 :=
  (starUnityRoot_primitive n).norm'_eq_one (by omega)

theorem polygonPoint_norm (n : ℕ) (i : ZMod (n+2)) : ‖polygonPoint n i‖=1 := by
  simp only [polygonPoint,norm_pow,starUnityRoot_norm,one_pow]

theorem polygonPoint_add (n : ℕ) (i j : ZMod (n+2)) :
    polygonPoint n (i+j)=polygonPoint n i*polygonPoint n j := by
  rw [polygonPoint,ZMod.val_add,← pow_eq_pow_mod (i.val+j.val) (starUnityRoot_primitive n).pow_eq_one,pow_add]
  rfl

theorem regular_root_multiset (n : ℕ) :
    (base n).roots=(Multiset.range (n+2)).map (fun j => starUnityRoot n^j) := by
  have h := (starUnityRoot_primitive n).nthRoots_eq (α:=(1:ℂ)) (a:=(1:ℂ)) (by simp : (1:ℂ)^(n+2)=1)
  simpa only [nthRoots,base,C_1,mul_one] using h

theorem sum_zmod_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : ZMod (n+2),f i.val)=∑ j∈Finset.range (n+2),f j := by
  change (∑ i : Fin (n+2),f i.val)=_
  exact Fin.sum_univ_eq_sum_range f (n+2)

theorem regular_root_sum (n : ℕ) (f : ℂ → ℝ) :
    rootSum (base n) f=∑ i : ZMod (n+2),f (polygonPoint n i) := by
  unfold rootSum
  rw [regular_root_multiset,Multiset.map_map]
  simp only [polygonPoint]
  rw [sum_zmod_range n (fun j => f (starUnityRoot n^j))]
  rfl

theorem polygon_row_sum (n : ℕ) (i : ZMod (n+2)) :
    (∑ j : ZMod (n+2),‖polygonPoint n i-polygonPoint n j‖)=
      ∑ j : ZMod (n+2),‖1-polygonPoint n j‖ := by
  calc
    _ = ∑ j : ZMod (n+2),‖polygonPoint n i-polygonPoint n (i+j)‖ :=
      ((Equiv.addLeft i).bijective.sum_comp (fun j => ‖polygonPoint n i-polygonPoint n j‖)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [polygonPoint_add,show polygonPoint n i-polygonPoint n i*polygonPoint n j=polygonPoint n i*(1-polygonPoint n j) by ring,
        norm_mul,polygonPoint_norm,one_mul]

theorem polygon_pair_row_sum (n : ℕ) : rootPairSum (base n) (base n)=
    (n+2:ℝ)*(∑ j : ZMod (n+2),‖1-polygonPoint n j‖) := by
  unfold rootPairSum
  simp_rw [regular_root_sum,polygon_row_sum]
  simp

theorem regular_chord (n j : ℕ) (hj : j<n+2) :
    ‖1-starUnityRoot n^j‖=2*Real.sin (Real.pi*j/(n+2)) := by
  have he : starUnityRoot n^j=Complex.exp (Complex.I*((2*Real.pi*j/(n+2:ℝ):ℝ):ℂ)) := by
    rw [starUnityRoot,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*Real.pi*(j:ℝ)/(n+2))/2=Real.pi*j/(n+2) by ring]
  rw [Real.norm_eq_abs,abs_of_nonneg]
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · apply (div_le_iff₀ (by positivity : (0:ℝ)<n+2)).2
    have hjR : (j:ℝ) ≤ n+2 := by exact_mod_cast (Nat.le_of_lt hj)
    nlinarith [Real.pi_pos]

theorem halfAngle_pos (n : ℕ) : 0<halfAngle n := by unfold halfAngle; positivity

theorem halfAngle_lt_pi (n : ℕ) : halfAngle n<Real.pi := by
  unfold halfAngle
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*(n+2))).2
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [Real.pi_pos]

theorem sin_halfAngle_pos (n : ℕ) : 0<Real.sin (halfAngle n) :=
  Real.sin_pos_of_pos_of_lt_pi (halfAngle_pos n) (halfAngle_lt_pi n)

theorem regular_sine_sum (n : ℕ) :
    (∑ j∈Finset.range (n+2),Real.sin (Real.pi*j/(n+2)))=
      Real.cos (halfAngle n)/Real.sin (halfAngle n) := by
  have h := Real.sin_mul_sum_sin (n+2) (Real.pi/(n+2)) 0
  have hd : (n+2:ℝ) ≠ 0 := by positivity
  have h0 : (Real.pi/(n+2:ℝ))/2=halfAngle n := by unfold halfAngle; field_simp <;> ring
  have h1 : (n+2:ℝ)*(Real.pi/(n+2))/2=Real.pi/2 := by field_simp <;> ring
  have h2 : ((n+2:ℝ)-1)*(Real.pi/(n+2))/2=Real.pi/2-halfAngle n := by unfold halfAngle; field_simp <;> ring
  push_cast at h
  simp only [h0,h1,h2,Real.sin_pi_div_two,one_mul,add_zero,Real.sin_pi_div_two_sub] at h
  have he (i : ℕ) : Real.pi/(n+2:ℝ)*i=Real.pi*i/(n+2) := by ring
  simp only [he] at h
  exact (eq_div_iff (sin_halfAngle_pos n).ne').mpr (by simpa only [mul_comm] using h)

theorem regular_polygon_pair_sum (n : ℕ) : rootPairSum (base n) (base n)=
    2*(n+2:ℝ)*Real.cos (halfAngle n)/Real.sin (halfAngle n) := by
  rw [polygon_pair_row_sum]
  change (n+2:ℝ)*(∑ j : ZMod (n+2),‖1-starUnityRoot n^j.val‖)=_
  rw [sum_zmod_range n (fun j => ‖1-starUnityRoot n^j‖)]
  have hc : (∑ j∈Finset.range (n+2),‖1-starUnityRoot n^j‖)=
      2*(∑ j∈Finset.range (n+2),Real.sin (Real.pi*j/(n+2))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact regular_chord n j (Finset.mem_range.mp hj)
  rw [hc,regular_sine_sum]
  ring

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily DerivativeChainPowerTransport
namespace DerivativeChainRegularStar
noncomputable section

theorem base_normalized_derivative (n : ℕ) : monicDerivative (base n)=X^(n+1) := by
  have hd : (n+2:ℂ) ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
  rw [monicDerivative,base_degree]
  have he : (base n).derivative=C (n+2:ℂ)*X^(n+1) := by
    simp [base,Polynomial.C_ofNat]
    ring
  rw [he]
  push_cast
  rw [← mul_assoc,← C_mul,inv_mul_cancel₀ hd,map_one,one_mul]

theorem base_critical_root_sum (n : ℕ) (f : ℂ → ℝ) :
    rootSum (monicDerivative (base n)) f=(n+1:ℝ)*f 0 := by
  simp only [rootSum,base_normalized_derivative,roots_X_pow,Multiset.map_nsmul,
    Multiset.sum_nsmul,Multiset.map_singleton,Multiset.sum_singleton,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem base_critical_root_zero (n : ℕ) (j : (monicDerivative (base n)).roots) : (j:ℂ)=0 := by
  have hj : (X^(n+1) : ℂ[X]).eval (j:ℂ)=0 := by
    apply (mem_roots (pow_ne_zero (n+1) (X_ne_zero : (X:ℂ[X]) ≠ 0))).mp
    simpa only [base_normalized_derivative] using Multiset.coe_mem (x:=j)
  simp only [eval_pow,eval_X] at hj
  exact eq_zero_of_pow_eq_zero hj

theorem base_W1_one (n : ℕ) : uniformRootW1 (base n) (monicDerivative (base n))=1 := by
  have hp : 0<(base n).natDegree := by rw [base_degree]; omega
  have hq : 0<(monicDerivative (base n)).natDegree := by rw [base_normalized_derivative,natDegree_X_pow]; omega
  obtain ⟨q,hqv,hcost⟩ := root_transport_attained (base n) (monicDerivative (base n)) hp hq
  rw [← hcost]
  simp only [uniformRootTransportCost,base_critical_root_zero,sub_zero,slot_norm,mul_one,hqv.2.1,
    Finset.sum_const,Finset.card_univ,root_card,base_degree,nsmul_eq_mul]
  push_cast
  have hd : (n+2:ℝ) ≠ 0 := by positivity
  field_simp

theorem base_cross_pair_sum (n : ℕ) : rootPairSum (base n) (monicDerivative (base n))=(n+2:ℝ)*(n+1) := by
  unfold rootPairSum
  simp_rw [base_critical_root_sum,sub_zero]
  rw [rootSum_coe]
  simp only [slot_norm,mul_one,Finset.sum_const,Finset.card_univ,root_card,base_degree,nsmul_eq_mul]
  push_cast
  ring

theorem base_critical_pair_sum (n : ℕ) : rootPairSum (monicDerivative (base n)) (monicDerivative (base n))=0 := by
  unfold rootPairSum
  simp_rw [base_critical_root_sum]
  simp

def starAnchor (n : ℕ) : ℝ := rootAnchor (base n) (monicDerivative (base n))
def starEnergy (n : ℕ) : ℝ := divisorEnergy (base n) (monicDerivative (base n))
theorem starAnchor_formula (n : ℕ) : starAnchor n=2*Real.cos (halfAngle n)/Real.sin (halfAngle n)-(n+1) := by
  rw [starAnchor,rootAnchor,regular_polygon_pair_sum,base_cross_pair_sum,base_degree]
  have hd : (n+2:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem starEnergy_formula (n : ℕ) : starEnergy n=
    (n+2:ℝ)*(n+1)-(n+2)*Real.cos (halfAngle n)/Real.sin (halfAngle n) := by
  rw [starEnergy,divisorEnergy,base_cross_pair_sum,regular_polygon_pair_sum,base_critical_pair_sum]
  ring

theorem starEnergy_nonneg (n : ℕ) : 0 ≤ starEnergy n := by
  have hc : Real.cos (halfAngle n)/Real.sin (halfAngle n) ≤ n+1 := by
    rw [← regular_sine_sum]
    calc
      _ = ∑ j∈Finset.range (n+1),Real.sin (Real.pi*(j+1)/(n+2)) := by
        rw [Finset.sum_range_succ']
        simp
      _ ≤ ∑ j∈Finset.range (n+1),(1:ℝ) := Finset.sum_le_sum (fun j _ => Real.sin_le_one _)
      _ = n+1 := by simp
  rw [starEnergy_formula]
  have hd : (0:ℝ) ≤ n+2 := by positivity
  have h := mul_le_mul_of_nonneg_left hc hd
  apply sub_nonneg.mpr
  simpa only [mul_div_assoc] using h

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
noncomputable section

theorem halfAngle_le_pi_quarter (n : ℕ) : halfAngle n ≤ Real.pi/4 := by
  unfold halfAngle
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(n+2))).2
  have hp := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) Real.pi_pos.le
  nlinarith

theorem regular_cot_lower (n : ℕ) :
    2*(n+1:ℝ)/Real.pi ≤ Real.cos (halfAngle n)/Real.sin (halfAngle n) := by
  have hx := halfAngle_pos n
  have hs := sin_halfAngle_pos n
  have hq := halfAngle_le_pi_quarter n
  have hcos : 0 ≤ Real.cos (halfAngle n) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h1 := div_le_div_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=halfAngle n)) hx.le
  have h2 := div_le_div_of_nonneg_left hcos hs (Real.sin_le hx.le)
  have he : (1-(halfAngle n)^2/2)/halfAngle n=1/halfAngle n-halfAngle n/2 := by
    field_simp [hx.ne']
  rw [he] at h1
  have hc := h1.trans h2
  have hp2 : Real.pi^2 < 16 := by
    have H := mul_pos (sub_pos.mpr Real.pi_lt_four) (by linarith [Real.pi_pos] : 0<4+Real.pi)
    nlinarith
  have hsmall : halfAngle n/2 ≤ 2/Real.pi := by
    unfold halfAngle
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2*(n+2)*2) Real.pi_pos).2
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hinv : 1/halfAngle n=2*(n+2:ℝ)/Real.pi := by
    unfold halfAngle
    field_simp [Real.pi_ne_zero]
  have hb : 2*(n+1:ℝ)/Real.pi=1/halfAngle n-2/Real.pi := by rw [hinv]; ring
  rw [hb]
  linarith

theorem starAnchor_scaled_lower (n : ℕ) : (4/Real.pi-1)*(n+1:ℝ) ≤ starAnchor n := by
  have H := mul_le_mul_of_nonneg_left (regular_cot_lower n) (by norm_num : (0:ℝ) ≤ 2)
  rw [starAnchor_formula]
  have H' := sub_le_sub_right H (n+1:ℝ)
  have hl : 2*(2*(n+1:ℝ)/Real.pi)-(n+1)=(4/Real.pi-1)*(n+1) := by ring
  have hr : 2*(Real.cos (halfAngle n)/Real.sin (halfAngle n))-(n+1)=
      2*Real.cos (halfAngle n)/Real.sin (halfAngle n)-(n+1) := by ring
  rw [hl,hr] at H'
  exact H' 

theorem starAnchor_pos (n : ℕ) : 0<starAnchor n := by
  have hc : 0<4/Real.pi-1 := sub_pos.mpr ((one_lt_div Real.pi_pos).2 Real.pi_lt_four)
  have hp := mul_pos hc (by positivity : (0:ℝ)<n+1)
  exact hp.trans_le (starAnchor_scaled_lower n)

theorem base_anchor_ratio (n : ℕ) : anchorTransportRatio (base n)=(n+1:ℝ)/starAnchor n := by
  change (((base n).natDegree:ℝ)-1)*uniformRootW1 (base n) (monicDerivative (base n))/starAnchor n=_
  rw [base_degree,base_W1_one]
  push_cast
  ring

theorem base_anchor_ratio_le_sharp (n : ℕ) : anchorTransportRatio (base n) ≤ starSharpConstant := by
  rw [base_anchor_ratio,starSharpConstant]
  apply (div_le_div_iff₀ (starAnchor_pos n) (sub_pos.mpr Real.pi_lt_four)).2
  have H := mul_le_mul_of_nonneg_left (starAnchor_scaled_lower n) Real.pi_pos.le
  have he : Real.pi*((4/Real.pi-1)*(n+1:ℝ))=(n+1)*(4-Real.pi) := by
    field_simp [Real.pi_ne_zero]
  rwa [he] at H

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily DerivativeChainPowerTransport
namespace DerivativeChainRegularStar
noncomputable section

theorem regular_power_degree (n M : ℕ) : (base n^M).natDegree=M*(n+2) := by
  rw [natDegree_pow,base_degree]

theorem regular_power_W1 (n M : ℕ) (hM : 1 ≤ M) :
    uniformRootW1 (base n^M) (monicDerivative (base n^M))=(n+1:ℝ)/((M:ℝ)*(n+2)-1) := by
  rw [actual_polynomial_power_W1 (base n) (by rw [base_degree]; omega) M hM,base_degree,base_W1_one]
  push_cast
  ring

theorem regular_power_pair_drop (n M : ℕ) (hM : 1 ≤ M) :
    pairDrop (base n^M) (monicDerivative (base n^M))=(M:ℝ)*(n+2)*starAnchor n+starEnergy n := by
  simpa only [base_degree,Nat.cast_add,Nat.cast_ofNat,starAnchor,starEnergy] using
    actual_power_pair_drop (base n) (by rw [base_degree]; omega) M hM

theorem regular_power_degree_minus_one_pos (n M : ℕ) (hM : 1 ≤ M) :
    0<(M:ℝ)*(n+2)-1 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem regular_power_pair_denominator_pos (n M : ℕ) (hM : 1 ≤ M) :
    0<(M:ℝ)*(n+2)*starAnchor n+starEnergy n := by
  have hm : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hm (by positivity)) (starAnchor_pos n)) (starEnergy_nonneg n)

theorem regular_power_pair_ratio (n M : ℕ) (hM : 1 ≤ M) :
    pairTransportRatio (base n^M)=
      (M:ℝ)*(n+2)*(n+1)/((M:ℝ)*(n+2)*starAnchor n+starEnergy n) := by
  rw [pairTransportRatio,regular_power_degree,regular_power_W1 n M hM,regular_power_pair_drop n M hM]
  push_cast
  have hN := (regular_power_degree_minus_one_pos n M hM).ne'
  have hD := (regular_power_pair_denominator_pos n M hM).ne'
  field_simp <;> ring

theorem regular_power_pair_ratio_normalized (n M : ℕ) (hM : 1 ≤ M) :
    pairTransportRatio (base n^M)=(n+1:ℝ)/(starAnchor n+starEnergy n/((M:ℝ)*(n+2))) := by
  rw [regular_power_pair_ratio n M hM]
  have hN : (M:ℝ)*(n+2) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : M ≠ 0)) (by positivity)
  have hD := (regular_power_pair_denominator_pos n M hM).ne'
  have hden : 0<starAnchor n+starEnergy n/((M:ℝ)*(n+2)) :=
    add_pos_of_pos_of_nonneg (starAnchor_pos n) (div_nonneg (starEnergy_nonneg n) (by positivity))
  field_simp [hN,hD,hden.ne'] <;> ring

theorem regular_power_pair_le_anchor (n M : ℕ) (hM : 1 ≤ M) :
    pairTransportRatio (base n^M) ≤ anchorTransportRatio (base n) := by
  rw [regular_power_pair_ratio_normalized n M hM,base_anchor_ratio]
  have hE : 0 ≤ starEnergy n/((M:ℝ)*(n+2)) := div_nonneg (starEnergy_nonneg n) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (starAnchor_pos n) (by linarith)

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators Topology
open Filter Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
noncomputable section

theorem inverse_degree_tendsto : Tendsto (fun n : ℕ => (n+2:ℝ)⁻¹) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (n+2:ℝ)) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 2)
  exact tendsto_inv_atTop_zero.comp hd

theorem halfAngle_tendsto : Tendsto halfAngle atTop (𝓝 0) := by
  have H := inverse_degree_tendsto.const_mul (Real.pi/2)
  simpa only [mul_zero] using H.congr (fun n => by
    have hd : (n+2:ℝ) ≠ 0 := by positivity
    unfold halfAngle
    field_simp <;> ring)

theorem base_anchor_ratio_friendly (n : ℕ) :
    anchorTransportRatio (base n)=
      (((1-(n+2:ℝ)⁻¹)*(Real.pi/2)*Real.sinc (halfAngle n))/
        (2*Real.cos (halfAngle n)-(1-(n+2:ℝ)⁻¹)*(Real.pi/2)*Real.sinc (halfAngle n))) := by
  have hx := (halfAngle_pos n).ne'
  have hs := (sin_halfAngle_pos n).ne'
  have hA := (starAnchor_pos n).ne'
  have hd : (n+2:ℝ) ≠ 0 := by positivity
  have hy : (1-(n+2:ℝ)⁻¹)*(Real.pi/2)*Real.sinc (halfAngle n)=
      (n+1)*Real.sin (halfAngle n) := by
    rw [Real.sinc_of_ne_zero hx]
    unfold halfAngle
    field_simp [Real.pi_ne_zero] <;> ring
  have hden : 2*Real.cos (halfAngle n)-(n+1)*Real.sin (halfAngle n)=
      starAnchor n*Real.sin (halfAngle n) := by
    rw [starAnchor_formula]
    field_simp <;> ring
  rw [base_anchor_ratio,hy,hden]
  field_simp <;> ring

theorem base_anchor_ratio_tendsto :
    Tendsto (fun n : ℕ => anchorTransportRatio (base n)) atTop (𝓝 starSharpConstant) := by
  have hcos : Tendsto (fun n => Real.cos (halfAngle n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.cos_zero] using Real.continuous_cos.continuousAt.tendsto.comp halfAngle_tendsto
  have hsinc : Tendsto (fun n => Real.sinc (halfAngle n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.sinc_zero] using Real.continuous_sinc.continuousAt.tendsto.comp halfAngle_tendsto
  have hprefix : Tendsto (fun n : ℕ => 1-(n+2:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub inverse_degree_tendsto
  have hy : Tendsto (fun n : ℕ => (1-(n+2:ℝ)⁻¹)*(Real.pi/2)*Real.sinc (halfAngle n)) atTop (𝓝 (Real.pi/2)) := by
    simpa only [one_mul,mul_one] using (hprefix.mul_const (Real.pi/2)).mul hsinc
  have hden : Tendsto (fun n : ℕ => 2*Real.cos (halfAngle n)-
      (1-(n+2:ℝ)⁻¹)*(Real.pi/2)*Real.sinc (halfAngle n)) atTop (𝓝 (2-Real.pi/2)) := by
    simpa only [mul_one] using (hcos.const_mul 2).sub hy
  have hn : 2-Real.pi/2 ≠ 0 := by linarith [Real.pi_lt_four]
  have H := hy.div hden hn
  have hc : (Real.pi/2)/(2-Real.pi/2)=starSharpConstant := by
    unfold starSharpConstant
    field_simp <;> ring
  rw [hc] at H
  exact H.congr (fun n => (base_anchor_ratio_friendly n).symm)

theorem regular_power_pair_ratio_tendsto (n : ℕ) :
    Tendsto (fun t : ℕ => pairTransportRatio (base n^(t+1))) atTop (𝓝 (anchorTransportRatio (base n))) := by
  have hd : Tendsto (fun t : ℕ => (t+1:ℝ)) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun t : ℕ => (t+1:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hd
  have he : Tendsto (fun t : ℕ => starEnergy n/((t+1:ℝ)*(n+2))) atTop (𝓝 0) := by
    have H := hi.const_mul (starEnergy n/(n+2))
    simpa only [mul_zero] using H.congr (fun t => by
      have ht : (t+1:ℝ) ≠ 0 := by positivity
      have hn : (n+2:ℝ) ≠ 0 := by positivity
      field_simp <;> ring)
  have H := (tendsto_const_nhds (x:=(n+1:ℝ))).div
    ((tendsto_const_nhds (x:=starAnchor n)).add he) (by simpa using (starAnchor_pos n).ne')
  simp only [add_zero,← base_anchor_ratio] at H
  have H' : Tendsto (fun t : ℕ => (n+1:ℝ)/(starAnchor n+starEnergy n/((t+1:ℝ)*(n+2))))
      atTop (𝓝 (anchorTransportRatio (base n))) := by
    have hfun : (fun t : ℕ => (n+1:ℝ)/(starAnchor n+starEnergy n/((t+1:ℝ)*(n+2))))=
        ((fun _ : ℕ => (n+1:ℝ))/(fun t : ℕ => starAnchor n+starEnergy n/((t+1:ℝ)*(n+2)))) := by
      funext t
      rfl
    rw [hfun]
    exact H
  apply H'.congr
  intro t
  simpa only [Nat.cast_add,Nat.cast_one] using
    (regular_power_pair_ratio_normalized n (t+1) (by omega)).symm

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators Topology
open Filter Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
noncomputable section

theorem regular_pair_sharp_isLUB : IsLUB regularPairValues starSharpConstant := by
  constructor
  · rintro v ⟨n,M,hM,rfl⟩
    exact (regular_power_pair_le_anchor n M hM).trans (base_anchor_ratio_le_sharp n)
  · intro c hc
    have H (n : ℕ) : anchorTransportRatio (base n) ≤ c := by
      apply le_of_tendsto (regular_power_pair_ratio_tendsto n)
      exact Eventually.of_forall (fun t : ℕ => hc ⟨n,t+1,by omega,rfl⟩)
    exact le_of_tendsto base_anchor_ratio_tendsto (Eventually.of_forall H)

end
end DerivativeChainRegularStar

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators Topology
open Filter Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
open DerivativeChainRegularStar

theorem solution  :
    IsLUB regularPairValues starSharpConstant := by
  exact DerivativeChainRegularStar.regular_pair_sharp_isLUB 
