-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_principal_line_budget
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:32:22.155843+00:00
-- url     : https://prove2.me/submissions/6f78628c-9de0-4531-a633-92e9fd6eb20a

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_ce.hex_03.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_moments
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
import Theorems.hex_99.hex_3e.Thm_DerivativeChainPrefixLaws_uniform_tower_conditional_area
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

section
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

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section

theorem centeredMomentMatrix_complex_moments {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    centeredMomentMatrix w z u =
      !![((∑ i,w i*‖z i-u‖^2)+(∑ i,(w i:ℂ)*(z i-u)^2).re)/2,
          (∑ i,(w i:ℂ)*(z i-u)^2).im/2;
         (∑ i,(w i:ℂ)*(z i-u)^2).im/2,
          ((∑ i,w i*‖z i-u‖^2)-(∑ i,(w i:ℂ)*(z i-u)^2).re)/2] := by
  let A := ∑ i,w i*(z i-u).re^2
  let B := ∑ i,w i*(z i-u).re*(z i-u).im
  let C := ∑ i,w i*(z i-u).im^2
  have hV : (∑ i,w i*‖z i-u‖^2)=A+C := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have hR : (∑ i,(w i:ℂ)*(z i-u)^2).re=A-C := by
    simp only [Complex.re_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    ring
  have hI : (∑ i,(w i:ℂ)*(z i-u)^2).im=2*B := by
    simp only [Complex.im_sum,B,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,zero_add]
    ring
  have hM : centeredMomentMatrix w z u=!![A,B;B,C] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centeredMomentMatrix,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
        planarVector,A,B,C,pow_two,mul_assoc,mul_comm]
  rw [hM,hV,hR,hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem planar_rank_one_frame (d : ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,U.transpose*U=1 ∧ U*U.transpose=1 ∧
      U.transpose*vecMulVec (planarVector d) (planarVector d)*U=diagonal ![‖d‖^2,0] := by
  by_cases hd : d=0
  · subst d
    refine ⟨1,by simp,by simp,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planarVector,Matrix.vecMulVec_apply,Matrix.diagonal_apply]
  let ρ := ‖d‖
  have hρ : ρ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hnorm : ρ^2=d.re^2+d.im^2 := by
    dsimp [ρ]
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![d.re/ρ,-d.im/ρ;d.im/ρ,d.re/ρ]
  have hL : U.transpose*U=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hρ] <;> nlinarith [hnorm]
  have hR : U*U.transpose=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hρ] <;> nlinarith [hnorm]
  have hv : U.transpose*ᵥplanarVector d=![ρ,0] := by
    ext i
    fin_cases i <;> simp [U,Matrix.mulVec,Fin.sum_univ_two,planarVector] <;>
      field_simp [hρ] <;> nlinarith [hnorm]
  have hright : (planarVector d) ᵥ* U=U.transpose*ᵥplanarVector d := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose U.transpose (planarVector d)
  refine ⟨U,hL,hR,?_⟩
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hright,hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply,Matrix.diagonal_apply,ρ,pow_two]

end
end DerivativeChainPrefixLaws

end

section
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

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem conjugated_centered_moment_entry {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (U : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2) :
    (U.transpose*centeredMomentMatrix w z u*U) q q=
      ∑ i,w i*(∑ p : Fin 2,U p q*planarVector (z i-u) p)^2 := by
  simp only [centeredMomentMatrix,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hr : (planarVector (z i-u)) ᵥ* U=U.transpose*ᵥplanarVector (z i-u) := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose U.transpose (planarVector (z i-u))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hr]
  simp only [Matrix.vecMulVec_apply,Matrix.mulVec,Matrix.transpose_apply,dotProduct,pow_two]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section


theorem finite_holomorphic_moment_norm_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    ‖∑ i,(w i:ℂ)*(z i-u)^2‖ ≤ ∑ i,w i*‖z i-u‖^2 := by
  calc
    _ ≤ ∑ i,‖(w i:ℂ)*(z i-u)^2‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]

theorem momentTransverseVariance_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    0 ≤ momentTransverseVariance w z u :=
  div_nonneg (sub_nonneg.mpr (finite_holomorphic_moment_norm_le w z u hw)) (by norm_num)

theorem momentTransverseVariance_le_area {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    momentTransverseVariance w z u ≤ matrixArea (centeredMomentMatrix w z u) := by
  have H := finite_holomorphic_moment_norm_le w z u hw
  have hp := mul_nonneg (norm_nonneg (∑ i,(w i:ℂ)*(z i-u)^2)) (sub_nonneg.mpr H)
  unfold momentTransverseVariance matrixArea
  rw [centeredMomentMatrix_det_moments]
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem finite_covariance_principal_frame {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,U.transpose*U=1 ∧ U*U.transpose=1 ∧
      U.transpose*centeredMomentMatrix w z u*U=
        diagonal ![‖∑ i,(w i:ℂ)*(z i-u)^2‖+momentTransverseVariance w z u,momentTransverseVariance w z u] ∧
      0 ≤ momentTransverseVariance w z u ∧
      momentTransverseVariance w z u ≤ matrixArea (centeredMomentMatrix w z u) ∧
      ∀ v : Fin 2 → ℝ,v ⬝ᵥ v=1 →
        momentTransverseVariance w z u ≤ v ⬝ᵥ (centeredMomentMatrix w z u*ᵥv) := by
  let H : ℂ := ∑ i,(w i:ℂ)*(z i-u)^2
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq H zero_lt_two
  have hnorm : ‖d‖^2=‖H‖ := by rw [← norm_pow,hd]
  have hcoord : d.re^2+d.im^2=‖H‖ := by
    have HH := hnorm
    rw [Complex.sq_norm,Complex.normSq_apply] at HH
    nlinarith
  have hre := congrArg Complex.re hd
  have him := congrArg Complex.im hd
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at hre him
  simp only [H,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hre him
  dsimp only [H] at hcoord
  have hM : centeredMomentMatrix w z u=vecMulVec (planarVector d) (planarVector d)+
      momentTransverseVariance w z u • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [centeredMomentMatrix_complex_moments]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,planarVector,momentTransverseVariance] <;>
      nlinarith [hre,him,hcoord]
  obtain ⟨U,hL,hR,hframe⟩ := planar_rank_one_frame d
  refine ⟨U,hL,hR,?_,momentTransverseVariance_nonneg w z u hw,
    momentTransverseVariance_le_area w z u hw,?_⟩
  · rw [hM]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hframe,Matrix.mul_one,hL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,H,← hnorm]
  · intro v hv
    have hpos : (centeredMomentMatrix w z u-momentTransverseVariance w z u •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
      rw [hM,add_sub_cancel_right]
      simpa using Matrix.posSemidef_vecMulVec_self_star (planarVector d)
    have HH := hpos.dotProduct_mulVec_nonneg v
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,hv,mul_one] at HH
    exact sub_nonneg.mp HH

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_source_principal_line_budget (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (U : UniformTransitionNode n → Matrix (Fin 2) (Fin 2) ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ s : UniformTransitionNode n,(U s).transpose*U s=1 ∧ U s*(U s).transpose=1 ∧
        (∑ j,K s.1.val s.2 j*(∑ p : Fin 2,U s p 1*
          planarVector (r (s.1.val+1) j-r s.1.val s.2) p)^2)=
          momentTransverseVariance (K s.1.val s.2) (r (s.1.val+1)) (r s.1.val s.2) ∧
        (∀ v : Fin 2 → ℝ,v ⬝ᵥ v=1 →
          momentTransverseVariance (K s.1.val s.2) (r (s.1.val+1)) (r s.1.val s.2) ≤
            v ⬝ᵥ (conditionalCovariance (K s.1.val) (r s.1.val) (r (s.1.val+1)) s.2*ᵥv))) ∧
      (∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
        momentTransverseVariance (K k.val i) (r (k.val+1)) (r k.val i)) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  obtain ⟨r,K,htop,hstep,hK,harea⟩ := actual_source_conditional_area n a
  have hex (s : UniformTransitionNode n) := finite_covariance_principal_frame (K s.1.val s.2)
    (r (s.1.val+1)) (r s.1.val s.2) ((hK s.1.val s.1.isLt).1 s.2)
  choose U hL hR hframe hβ hbound hmin using hex
  refine ⟨r,K,U,htop,hstep,hK,?_,?_⟩
  · intro s
    refine ⟨hL s,hR s,?_,hmin s⟩
    have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) (hframe s)
    rw [conjugated_centered_moment_entry] at H
    norm_num at H
    simpa only [Fin.sum_univ_two] using H
  · calc
      _ ≤ ∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
          matrixArea (conditionalCovariance (K k.val) (r k.val) (r (k.val+1)) i) := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hbound ⟨k,i⟩) (by positivity)
      _ = ∑ k ∈ Finset.range n,∑ i : Fin (k+1),(k+1:ℝ)⁻¹*
          matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i) :=
        Fin.sum_univ_eq_sum_range (fun k => ∑ i : Fin (k+1),(k+1:ℝ)⁻¹*
          matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) n
      _ ≤ _ := harea

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (U : UniformTransitionNode n → Matrix (Fin 2) (Fin 2) ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ s : UniformTransitionNode n,(U s).transpose*U s=1 ∧ U s*(U s).transpose=1 ∧
        (∑ j,K s.1.val s.2 j*(∑ p : Fin 2,U s p 1*
          planarVector (r (s.1.val+1) j-r s.1.val s.2) p)^2)=
          momentTransverseVariance (K s.1.val s.2) (r (s.1.val+1)) (r s.1.val s.2) ∧
        (∀ v : Fin 2 → ℝ,v ⬝ᵥ v=1 →
          momentTransverseVariance (K s.1.val s.2) (r (s.1.val+1)) (r s.1.val s.2) ≤
            v ⬝ᵥ (conditionalCovariance (K s.1.val) (r s.1.val) (r (s.1.val+1)) s.2*ᵥv))) ∧
      (∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
        momentTransverseVariance (K k.val i) (r (k.val+1)) (r k.val i)) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  exact DerivativeChainPrefixLaws.actual_source_principal_line_budget n a
