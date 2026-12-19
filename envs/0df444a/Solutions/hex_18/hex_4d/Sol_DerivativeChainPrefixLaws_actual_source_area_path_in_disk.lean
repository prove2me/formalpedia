-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_area_path_in_disk
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:44:02.82644+00:00
-- url     : https://prove2.me/submissions/a00711c7-b7ec-44c6-9860-a02540a6064c

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_41.hex_e6.Thm_DerivativeChainContinuation_complex_tower_factor
import Theorems.hex_e6.hex_83.Thm_DerivativeChainContinuation_finite_weighted_variance
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_b6.hex_0b.Thm_DerivativeChainPrefixLaws_uniform_labelled_histories
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
import Theorems.hex_99.hex_3e.Thm_DerivativeChainPrefixLaws_uniform_tower_conditional_area
import Theorems.hex_8f.hex_98.Thm_DerivativeChainPrivate_exists_nonpos_of_probability_mean_zero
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
namespace DerivativeChainContinuation
open scoped BigOperators





theorem finite_weighted_exists_le_mean {ι : Type} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) :
    ∃ i, f i ≤ ∑ j, w j*f j := by
  have he : (∑ i, w i*(f i-∑ j, w j*f j))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_self]
  obtain ⟨i,hi⟩ := DerivativeChainPrivate.exists_nonpos_of_probability_mean_zero w _ hw hs he
  exact ⟨i,by linarith⟩

end DerivativeChainContinuation



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section



theorem uniform_row_centroid (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    complexCentroid (r h)=r 0 0 := by
  induction h with
  | zero => simp [complexCentroid]
  | succ h ih =>
    rw [uniform_step_centroid r h (hstep h (by omega)),ih (by omega)]













end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section









theorem centeredMomentMatrix_posSemidef {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (z : ι → ℂ) (u : ℂ) :
    (centeredMomentMatrix w z u).PosSemidef := by
  unfold centeredMomentMatrix
  apply Matrix.posSemidef_sum
  intro i _
  have hv : (vecMulVec (planarVector (z i-u)) (planarVector (z i-u))).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (planarVector (z i-u))
  exact hv.smul (hw i)











end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section





theorem actual_source_conditional_area (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*
        matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) ≤
      matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  obtain ⟨r,htop,hsteps⟩ := uniform_polynomial_tower n a
  obtain ⟨K,hK,harea⟩ := uniform_tower_conditional_area r n hsteps
  have hu : r 0 0=complexCentroid a := by
    simpa only [htop] using (uniform_row_centroid r n hsteps n le_rfl).symm
  exact ⟨r,K,htop,hsteps,hK,by simpa only [hu,htop] using harea⟩

end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem matrixArea_le_trace_half (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef) :
    matrixArea A ≤ (A 0 0+A 1 1)/2 := by
  have hA10 : A 1 0=A 0 1 := by simpa using hA.isHermitian.apply 0 1
  have hd : A.det ≤ ((A 0 0+A 1 1)/2)^2 := by
    rw [Matrix.det_fin_two,hA10]
    nlinarith [sq_nonneg (A 0 0-A 1 1),sq_nonneg (A 0 1)]
  have hs : (matrixArea A)^2 ≤ ((A 0 0+A 1 1)/2)^2 := by
    rw [matrixArea,Real.sq_sqrt hA.det_nonneg]
    exact hd
  exact le_of_sq_le_sq hs (div_nonneg (add_nonneg hA.diag_nonneg hA.diag_nonneg) (by norm_num))

theorem centeredMomentMatrix_trace {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    centeredMomentMatrix w z u 0 0+centeredMomentMatrix w z u 1 1=
      ∑ i,w i*‖z i-u‖^2 := by
  simp only [centeredMomentMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  change (∑ i,w i*((z i-u).re*(z i-u).re))+(∑ i,w i*((z i-u).im*(z i-u).im))=_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem finite_variance_disk {ι : Type} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (u o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hm : ∑ i,(w i:ℂ)*z i=u)
    (hz : ∀ i,‖z i-o‖ ≤ R) :
    (∑ i,w i*‖z i-u‖^2) ≤ R^2-‖u-o‖^2 := by
  have hv := finite_weighted_variance w z u o hs hm
  have hb : (∑ i,w i*‖z i-o‖^2) ≤ R^2 := by
    calc
      _ ≤ ∑ i,w i*R^2 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hR).2 (hz i)) (hw i))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  linarith

theorem centeredMomentMatrix_disk_area {ι : Type} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (u o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hm : ∑ i,(w i:ℂ)*z i=u)
    (hz : ∀ i,‖z i-o‖ ≤ R) :
    matrixArea (centeredMomentMatrix w z u) ≤ (R^2-‖u-o‖^2)/2 := by
  have H := matrixArea_le_trace_half (centeredMomentMatrix w z u)
    (centeredMomentMatrix_posSemidef w hw z u)
  rw [centeredMomentMatrix_trace] at H
  have hv := finite_variance_disk w z hw hs u o R hR hm hz
  linarith

theorem source_covariance_disk_area (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) ≤
      (R^2-‖complexCentroid a-o‖^2)/2 := by
  let w : Fin (n+1) → ℝ := fun _ => (n+1:ℝ)⁻¹
  have hs : ∑ i,w i=1 := by simp [w,show (n:ℝ)+1 ≠ 0 by positivity]
  have hm : (∑ i,(w i:ℂ)*a i)=complexCentroid a := by
    simp only [w,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
      ← Finset.mul_sum,complexCentroid,div_eq_mul_inv]
    ring
  exact centeredMomentMatrix_disk_area w a (fun _ => by dsimp [w]; positivity) hs
    (complexCentroid a) o R hR hm ha



end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section



theorem uniform_slot_history_isChain (n : ℕ) (a : Fin (n+1) → ℂ)
    (r : ComplexRootRows) (htop : r n=a) (hstep : ∀ k<n,UniformPolynomialStep r k)
    (slots : (k : ℕ) → Fin (k+1)) :
    IsChain a (fun i : Fin (n+1) => r i.val (slots i.val)) := by
  have hp : complexRowProduct r n=fromRoots a := by simp only [complexRowProduct,htop,fromRoots]
  intro i
  obtain ⟨c,hc,he⟩ := complex_tower_factor r n hstep i.val (by omega)
  rw [hp] at he
  have hr : (complexRowProduct r i.val).eval (r i.val (slots i.val))=0 := by
    simp only [complexRowProduct,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (slots i.val)) (sub_self _)
  change ((derivative^[n+1-(i.val+1)]) (fromRoots a)).eval (r i.val (slots i.val))=0
  rw [show n+1-(i.val+1)=n-i.val by omega,he,eval_mul,hr,mul_zero]

end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_path_test_witness (n : ℕ)
    (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
    (hK : ∀ k<n,∀ i j,0 ≤ K k i j) (hKs : ∀ k<n,∀ i,∑ j,K k i j=1)
    (hKcol : ∀ k<n,∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)
    (g : (k : ℕ) → Fin (k+1) → ℝ) :
    ∃ slots : (k : ℕ) → Fin (k+1),
      (∑ k ∈ Finset.range n,g k (slots k)) ≤ ∑ k ∈ Finset.range n,∑ j,(k+1:ℝ)⁻¹*g k j := by
  obtain ⟨κ,inst,hdata⟩ := uniform_labelled_histories n K hK hKs hKcol
  letI : Fintype κ := inst
  obtain ⟨w,slots,hw,hs,hmarg,hjoint⟩ := hdata
  let c : κ → ℝ := fun i => ∑ k ∈ Finset.range n,g k (slots i k)
  have hm : (∑ i,w i*c i)=∑ k ∈ Finset.range n,∑ j,(k+1:ℝ)⁻¹*g k j := by
    simp only [c,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    exact hmarg k (Nat.le_of_lt (Finset.mem_range.mp hk)) (g k)
  obtain ⟨i,hi⟩ := finite_weighted_exists_le_mean w c hw hs
  exact ⟨slots i,by simpa only [c,hm] using hi⟩

theorem actual_source_area_path (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (slots : (k : ℕ) → Fin (k+1)),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      IsChain a (fun i : Fin (n+1) => r i.val (slots i.val)) ∧
      (∑ k ∈ Finset.range n,matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) (slots k))) ≤
      matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  obtain ⟨r,K,htop,hsteps,hK,harea⟩ := actual_source_conditional_area n a
  obtain ⟨slots,hs⟩ := uniform_path_test_witness n K (fun k hk => (hK k hk).1)
    (fun k hk => (hK k hk).2.1) (fun k hk => (hK k hk).2.2.2)
    (fun k i => matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i))
  exact ⟨r,K,slots,htop,hsteps,hK,uniform_slot_history_isChain n a r htop hsteps slots,hs.trans harea⟩


end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate
open DerivativeChainPrefixLaws






theorem solution (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ (r : _root_.DerivativeChainContinuation.ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (slots : (k : ℕ) → Fin (k+1)),
      r n=a ∧ (∀ k<n,_root_.DerivativeChainContinuation.UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      _root_.DerivativeChainPrivate.IsChain a (fun i : Fin (n+1) => r i.val (slots i.val)) ∧
      (∑ k ∈ Finset.range n,_root_.DerivativeChainPrefixLaws.matrixArea (_root_.DerivativeChainPrefixLaws.conditionalCovariance (K k) (r k) (r (k+1)) (slots k))) ≤
      (R^2-‖_root_.DerivativeChainContinuation.complexCentroid a-o‖^2)/2 := by
  obtain ⟨r,K,slots,htop,hsteps,hK,hactual,harea⟩ := _root_.DerivativeChainPrefixLaws.actual_source_area_path n a
  exact ⟨r,K,slots,htop,hsteps,hK,hactual,harea.trans (_root_.DerivativeChainPrefixLaws.source_covariance_disk_area n a o R hR ha)⟩
