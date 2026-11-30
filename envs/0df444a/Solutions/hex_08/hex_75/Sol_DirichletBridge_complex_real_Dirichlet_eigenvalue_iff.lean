-- Prove2me | solution 1 for DirichletBridge.complex_real_Dirichlet_eigenvalue_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:14.246353+00:00
-- url     : https://prove2.me/submissions/0e9e2f17-1975-4747-a62f-c03c321320a9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_eb.hex_92.Thm_DirichletBridge_complexDirichletResolventZero_eigenspace_iff
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_73.hex_1c.Thm_DirichletBridge_real_operator_eigenspace_eq_inverse
public import Theorems.hex_0d.hex_90.Thm_DirichletBridge_complex_operator_eigenspace_eq_inverse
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
    (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : lam ≠ 0) :
    (∃ x : ComplexDomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) (lam : ℂ)) ↔
    (∃ x : DomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam) := by
  rw [real_operator_eigenspace_eq_inverse Ω hopen hbdd lam hlam,
    complex_operator_eigenspace_eq_inverse Ω hopen hbdd (lam : ℂ)
      (Complex.ofReal_ne_zero.mpr hlam), ← Complex.ofReal_inv]
  constructor
  · rintro ⟨x, hx, hKx⟩
    obtain ⟨hr, hi⟩ :=
      (complexDirichletResolventZero_eigenspace_iff Ω hbdd lam⁻¹ x).mp hKx
    by_cases hre : reL2 Ω x = 0
    · have him : imL2 Ω x ≠ 0 := by
        intro him
        apply hx
        apply reL2_imL2_ext Ω
        · simpa only [map_zero] using hre
        · simpa only [map_zero] using him
      exact ⟨imL2 Ω x, him, hi⟩
    · exact ⟨reL2 Ω x, hre, hr⟩
  · rintro ⟨x, hx, hKx⟩
    refine ⟨ofRealL2 Ω x, ?_, ?_⟩
    · intro hzero
      apply hx
      have hr := congrArg (reL2 Ω) hzero
      simpa only [reL2_ofRealL2, map_zero] using hr
    · apply (complexDirichletResolventZero_eigenspace_iff Ω hbdd lam⁻¹ _).mpr
      simp only [reL2_ofRealL2, imL2_ofRealL2]
      exact ⟨hKx, by simp⟩
end DirichletBridge
