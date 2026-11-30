-- Prove2me | solution 1 for DirichletBridge.complex_operator_eigenspace_eq_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:25.70171+00:00
-- url     : https://prove2.me/submissions/456c5dad-a506-4dd0-b013-96a1c38ce3ac

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e9.hex_2c.Thm_PolyaBridge_InverseOperator_eigenvector_apply
public import Theorems.hex_ad.hex_40.Thm_PolyaBridge_InverseOperator_inverse_eigen_of_operator_eigen
public import Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_79.hex_e1.Thm_PolyaBridge_ComplexInverseOperator_eigenvector_apply
public import Theorems.hex_59.hex_5d.Thm_PolyaBridge_ComplexInverseOperator_inverse_eigen_of_operator_eigen
public import Theorems.hex_1a.hex_18.Thm_PolyaBridge_mem_partialEigenspace_iff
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
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℂ) (hlam : lam ≠ 0) :
    PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) lam =
      Module.End.eigenspace (complexDirichletResolventZero Ω hbdd).toLinearMap lam⁻¹ := by
  ext x
  rw [PolyaBridge.mem_partialEigenspace_iff, Module.End.mem_eigenspace_iff]
  change (∃ hx : x ∈ (complexDirichletOperator Ω hbdd).domain,
    complexDirichletOperator Ω hbdd ⟨x, hx⟩ = lam • x) ↔
    complexDirichletResolventZero Ω hbdd x = lam⁻¹ • x
  constructor
  · rintro ⟨hx, hAx⟩
    exact PolyaBridge.ComplexInverseOperator.inverse_eigen_of_operator_eigen
      (complexDirichletResolventZero Ω hbdd)
      (complexDirichletResolventZero_injective Ω hopen hbdd) lam hlam ⟨x, hx⟩ hAx
  · intro hKx
    have hdom := PolyaBridge.ComplexInverseOperator.eigenvector_mem_domain
      (complexDirichletResolventZero Ω hbdd) lam⁻¹ (inv_ne_zero hlam) x hKx
    refine ⟨hdom, ?_⟩
    simpa only [inv_inv, complexDirichletOperator,
      PolyaBridge.CoerciveForm.associatedOperator] using PolyaBridge.ComplexInverseOperator.eigenvector_apply
      (complexDirichletResolventZero Ω hbdd)
      (complexDirichletResolventZero_injective Ω hopen hbdd) lam⁻¹ (inv_ne_zero hlam) x hKx
end DirichletBridge
