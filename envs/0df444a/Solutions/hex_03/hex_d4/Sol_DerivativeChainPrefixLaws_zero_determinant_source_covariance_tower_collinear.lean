-- Prove2me | solution 1 for DerivativeChainPrefixLaws.zero_determinant_source_covariance_tower_collinear
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:57:33.686726+00:00
-- url     : https://prove2.me/submissions/23c67390-a267-4264-a513-91579c652d25

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_ce.hex_03.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_moments
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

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
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem complex_affine_weighted_sum {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (o c : ℂ) :
    (∑ i,(w i:ℂ)*(o+c*(x i:ℂ)))=((∑ i,w i : ℝ):ℂ)*o+c*((∑ i,w i*x i : ℝ):ℂ) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_step_affine_real (r : ComplexRootRows) (k : ℕ) (hstep : UniformPolynomialStep r k)
    (o c : ℂ) (x : Fin (k+2) → ℝ) (hx : ∀ i,r (k+1) i=o+c*(x i:ℂ)) :
    ∃ y : Fin (k+1) → ℝ,∀ i,r k i=o+c*(y i:ℂ) := by
  obtain ⟨hder,K,hK,hKs,hKm,hcol⟩ := hstep
  refine ⟨fun i => ∑ j,K i j*x j,?_⟩
  intro i
  calc
    r k i = ∑ j,(K i j:ℂ)*r (k+1) j := (hKm i).symm
    _ = ∑ j,(K i j:ℂ)*(o+c*(x j:ℂ)) := by simp only [hx]
    _ = o+c*((∑ j,K i j*x j : ℝ):ℂ) := by
      rw [complex_affine_weighted_sum,hKs i]
      simp

theorem uniform_tower_collinear (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (hline : OnComplexLine (r n))
    (m : ℕ) (hm : m ≤ n) : OnComplexLine (r m) := by
  obtain ⟨o,c,hc,x,hx⟩ := hline
  have H : ∃ y : Fin (m+1) → ℝ,∀ i,r m i=o+c*(y i:ℂ) :=
    Nat.decreasingInduction
      (motive := fun k _ => ∃ y : Fin (k+1) → ℝ,∀ i,r k i=o+c*(y i:ℂ))
      (fun k hk hparent => by
        obtain ⟨y,hy⟩ := hparent
        exact uniform_step_affine_real r k (hstep k hk) o c y hy) ⟨x,hx⟩ hm
  obtain ⟨y,hy⟩ := H
  exact ⟨o,c,hc,y,hy⟩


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

theorem positive_weight_zero_determinant_line {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hW : ∀ i,0 < w i)
    (hdet : (centeredMomentMatrix w z u).det=0) :
    ∃ c : ℂ,c ≠ 0 ∧ ∃ x : ι → ℝ,∀ i,z i=u+c*(x i:ℂ) := by
  obtain ⟨U,hL,hR,hframe,hβ,hbound,hmin⟩ := finite_covariance_principal_frame w z u (fun i => (hW i).le)
  have harea : matrixArea (centeredMomentMatrix w z u)=0 := by
    rw [matrixArea,hdet,Real.sqrt_zero]
  have hzero : momentTransverseVariance w z u=0 := by rw [harea] at hbound; exact le_antisymm hbound hβ
  have hsum : (∑ i,w i*(U 0 1*(z i-u).re+U 1 1*(z i-u).im)^2)=0 := by
    have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hframe
    rw [conjugated_centered_moment_entry] at H
    simpa [hzero,Fin.sum_univ_two,planarVector] using H
  have hproj (i : ι) : U 0 1*(z i-u).re+U 1 1*(z i-u).im=0 := by
    have H : w i*(U 0 1*(z i-u).re+U 1 1*(z i-u).im)^2 ≤
        ∑ j,w j*(U 0 1*(z j-u).re+U 1 1*(z j-u).im)^2 := Finset.single_le_sum (s := (Finset.univ : Finset (ι)))
      (fun j _ => mul_nonneg (hW j).le (sq_nonneg (U 0 1*(z j-u).re+U 1 1*(z j-u).im))) (Finset.mem_univ i)
    rw [hsum] at H
    have hwpos : 0 < w i := hW i
    have hsquare : (U 0 1*(z i-u).re+U 1 1*(z i-u).im)^2 ≤ 0 :=
      (mul_le_mul_iff_of_pos_left hwpos).mp (by simpa only [mul_zero] using H)
    nlinarith [sq_nonneg (U 0 1*(z i-u).re+U 1 1*(z i-u).im)]
  simp only [Complex.sub_re,Complex.sub_im] at hproj
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hR
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hR
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hR
  have hcol := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hL
  norm_num [Matrix.mul_apply,Fin.sum_univ_two] at h00 h11 h01 hcol
  let c : ℂ := ⟨U 0 0,U 1 0⟩
  have hc : c ≠ 0 := by
    intro H
    have hr : U 0 0=0 := by simpa [c] using congrArg Complex.re H
    have hi : U 1 0=0 := by simpa [c] using congrArg Complex.im H
    rw [hr,hi] at hcol
    norm_num at hcol
  let x : ι → ℝ := fun i => U 0 0*(z i-u).re+U 1 0*(z i-u).im
  refine ⟨c,hc,x,?_⟩
  intro i
  have he : z i-u=c*(x i:ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      change (z i-u).re=U 0 0*x i
      dsimp [x]
      linear_combination -((z i).re-u.re)*h00-((z i).im-u.im)*h01+U 0 1*(hproj i)
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
      change (z i-u).im=U 1 0*x i
      dsimp [x]
      linear_combination -((z i).re-u.re)*h01-((z i).im-u.im)*h11+U 1 1*(hproj i)
  linear_combination he


theorem zero_determinant_source_covariance_collinear (n : ℕ) (a : Fin (n+1) → ℂ)
    (hdet : (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0) :
    OnComplexLine a := by
  obtain ⟨c,hc,x,hx⟩ := positive_weight_zero_determinant_line
    (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a) (fun _ => by positivity) hdet
  exact ⟨complexCentroid a,c,hc,x,hx⟩

theorem zero_determinant_source_covariance_tower_collinear (n : ℕ) (a : Fin (n+1) → ℂ)
    (hdet : (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧ ∀ k≤n,OnComplexLine (r k) := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  have hline : OnComplexLine (r n) := by rw [htop]; exact zero_determinant_source_covariance_collinear n a hdet
  exact ⟨r,htop,hstep,fun k hk => uniform_tower_collinear r n hstep hline k hk⟩

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ)
    (hdet : (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧ ∀ k≤n,OnComplexLine (r k) := by
  exact DerivativeChainPrefixLaws.zero_determinant_source_covariance_tower_collinear n a hdet
