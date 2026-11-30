-- Prove2me | solution 1 for DirichletBridge.real_Dirichlet_eigenvalue_iff_indexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:13.678318+00:00
-- url     : https://prove2.me/submissions/dbcac2c0-7e4a-4eaf-a2fc-12e75f4d8f02

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_63.hex_b9.Thm_DirichletBridge_dirichletResolventZero_strictPositive
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_a3.hex_2f.Thm_DirichletBridge_domainL2_infinite
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse
public import Theorems.hex_fc.hex_0e.Thm_PolyaBridge_SpectralDiscrete_eigenvalue_iff_indexed
public import Theorems.hex_73.hex_1c.Thm_DirichletBridge_real_operator_eigenspace_eq_inverse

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
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    (∃ x : DomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam) ↔
      ∃ j : ℕ, 1 ≤ j ∧ spectralDirichletEigenvalue Ω hbdd j = lam := by
  rw [real_operator_eigenspace_eq_inverse Ω hopen hbdd lam hlam.ne']
  have h := PolyaBridge.SpectralDiscrete.eigenvalue_iff_indexed
    (dirichletResolventZero_compact Ω hopen hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
    (dirichletResolventZero_strictPositive Ω hopen hbdd)
    (domainL2_infinite Ω hopen hne) (inv_pos.mpr hlam)
  constructor
  · rintro ⟨x, hx, hKx⟩
    obtain ⟨j, hj, hμ⟩ := h.mp ⟨x, hx, Module.End.mem_eigenspace_iff.mp hKx⟩
    refine ⟨j, by omega, ?_⟩
    rw [spectralDirichletEigenvalue_eq_inverse Ω hbdd (by omega), hμ, inv_inv]
  · rintro ⟨j, hj, hEig⟩
    have hμ := congrArg (fun x : ℝ => x⁻¹) hEig
    rw [spectralDirichletEigenvalue_eq_inverse Ω hbdd hj] at hμ
    change (PolyaBridge.CompactSpectral.spectralEigenvalue
      (dirichletResolventZero Ω hbdd) j)⁻¹⁻¹ = lam⁻¹ at hμ
    rw [inv_inv] at hμ
    obtain ⟨x, hx, hKx⟩ := h.mpr ⟨j, by omega, hμ⟩
    exact ⟨x, hx, Module.End.mem_eigenspace_iff.mpr hKx⟩
end DirichletBridge
