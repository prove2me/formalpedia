-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_eigenvalue_positive_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:52:06.486071+00:00
-- url     : https://prove2.me/submissions/2a580e19-34c4-48b1-9e03-fd984690fa6a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ad.hex_40.Thm_PolyaBridge_InverseOperator_inverse_eigen_of_operator_eigen
public import Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
public import Theorems.hex_e9.hex_28.Thm_DirichletBridge_complexDirichletResolventZero_strictPositive
public import Theorems.hex_3d.hex_a2.Thm_DirichletBridge_complexDirichletResolventZero_hasEigenvalue_real
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_59.hex_5d.Thm_PolyaBridge_ComplexInverseOperator_inverse_eigen_of_operator_eigen
public import Theorems.hex_59.hex_a9.Thm_DirichletBridge_complexDirichletOperator_inverse_apply
attribute [local simp] PolyaBridge.ComplexInverseOperator.domainVector_coe
attribute [local simp] PolyaBridge.ComplexInverseOperator.apply_vector

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℂ)
    (u : (complexDirichletOperator Ω hbdd).domain)
    (hu0 : (u : ComplexDomainL2 Ω) ≠ 0)
    (hu : complexDirichletOperator Ω hbdd u = lam • (u : ComplexDomainL2 Ω)) :
    (lam.re : ℂ) = lam ∧ 0 < lam.re := by
  have hlam : lam ≠ 0 := by
    intro hzero
    have hAu : complexDirichletOperator Ω hbdd u = 0 := by simpa [hzero] using hu
    apply hu0
    rw [← complexDirichletOperator_inverse_apply Ω hopen hbdd u, hAu, map_zero]
  have hKu : complexDirichletResolventZero Ω hbdd (u : ComplexDomainL2 Ω) =
      lam⁻¹ • (u : ComplexDomainL2 Ω) :=
    PolyaBridge.ComplexInverseOperator.inverse_eigen_of_operator_eigen _
      (complexDirichletResolventZero_injective Ω hopen hbdd) lam hlam u hu
  have hKeigen : Module.End.HasEigenvalue
      (complexDirichletResolventZero Ω hbdd).toLinearMap lam⁻¹ := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨?_, hu0⟩
    exact Module.End.mem_eigenspace_iff.mpr hKu
  have hInvReal := complexDirichletResolventZero_hasEigenvalue_real Ω hbdd lam⁻¹ hKeigen
  have hReal : (lam.re : ℂ) = lam := by
    apply Complex.conj_eq_iff_re.mp
    have h := congrArg (fun z : ℂ => z⁻¹) (Complex.conj_eq_iff_re.mpr hInvReal)
    simpa only [map_inv₀, inv_inv] using h
  have hPos := complexDirichletResolventZero_strictPositive Ω hopen hbdd
    (u : ComplexDomainL2 Ω) hu0
  rw [hKu, ← hInvReal] at hPos
  simp only [inner_smul_left, inner_self_eq_norm_sq_to_K] at hPos
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] at hPos
  change 0 < (((lam⁻¹).re : ℂ) * (‖(u : ComplexDomainL2 Ω)‖ : ℂ) ^ 2).re at hPos
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hPos
  have hInvPos : 0 < (lam⁻¹).re :=
    (mul_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hu0))).mp hPos
  have hInvRe : (lam⁻¹).re = lam.re⁻¹ := by
    calc
      (lam⁻¹).re = ((lam.re : ℂ)⁻¹).re :=
        congrArg (fun z : ℂ => (z⁻¹).re) hReal.symm
      _ = lam.re⁻¹ := by simp only [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hInvRe] at hInvPos
  exact ⟨hReal, inv_pos.mp hInvPos⟩
end DirichletBridge
