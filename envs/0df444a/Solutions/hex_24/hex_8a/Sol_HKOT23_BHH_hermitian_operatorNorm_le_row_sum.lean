-- Prove2me | solution 1 for HKOT23.BHH.hermitian_operatorNorm_le_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:50.884095+00:00
-- url     : https://prove2.me/submissions/b18a0712-d0cf-48b3-aefc-0595d1fabe60

import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

theorem hermitian_norm_eq_eigenvalue_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : ‖A‖=‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  simp only [Function.comp_def,RCLike.ofReal_eq_complex_ofReal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm hA.eigenvalues i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm (fun i => (hA.eigenvalues i:ℂ)) i



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (eps : ℝ) (heps : 0 ≤ eps)
    (hrow : ∀ i : I, (∑ j : I,‖A i j‖) ≤ eps) : ‖A‖ ≤ eps := by
  classical
  rw [HKOT23.BHH.hermitian_norm_eq_eigenvalue_norm A hA]
  apply (pi_norm_le_iff_of_nonneg heps).mpr
  intro q
  let v := hA.eigenvectorBasis q
  have hvnorm : ‖v‖=1 := hA.eigenvectorBasis.norm_eq_one q
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hvnorm
    norm_num at hvnorm
  have hex : ∃ j : I,v.ofLp j ≠ 0 := by
    by_contra! hn
    apply hv
    ext j
    exact hn j
  obtain ⟨j,hj⟩ := hex
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : I => ‖v.ofLp i‖) Finset.univ_nonempty
  have hvi : 0 < ‖v.ofLp i‖ := (norm_pos_iff.mpr hj).trans_le (hmax j (Finset.mem_univ j))
  have heig := congrFun (hA.mulVec_eigenvectorBasis q) i
  change (A.mulVec v.ofLp) i=(hA.eigenvalues q:ℂ)*v.ofLp i at heig
  have hb : ‖(hA.eigenvalues q:ℂ)*v.ofLp i‖ ≤ eps*‖v.ofLp i‖ := by
    calc
      _ = ‖∑ j : I,A i j*v.ofLp j‖ := by rw [← heig]; rfl
      _ ≤ ∑ j : I,‖A i j*v.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : I,‖A i j‖*‖v.ofLp j‖ := by simp only [norm_mul]
      _ ≤ ∑ j : I,‖A i j‖*‖v.ofLp i‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : I,‖A i j‖)*‖v.ofLp i‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)
  rw [norm_mul,Complex.norm_real] at hb
  exact (mul_le_mul_iff_left₀ hvi).mp (by simpa only [mul_comm] using hb)
