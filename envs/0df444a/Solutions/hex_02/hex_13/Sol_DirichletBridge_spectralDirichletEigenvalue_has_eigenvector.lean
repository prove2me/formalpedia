-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_has_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:23.136223+00:00
-- url     : https://prove2.me/submissions/de12ddc0-0956-48c6-8181-a609b12228c2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
public import Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos
public import Theorems.hex_a0.hex_d0.Thm_PolyaBridge_CompactSpectral_exists_eigenvector_at_spectralEigenvalue
public import Theorems.hex_e9.hex_2c.Thm_PolyaBridge_InverseOperator_eigenvector_apply
public import Theorems.hex_63.hex_b9.Thm_DirichletBridge_dirichletResolventZero_strictPositive
public import Theorems.hex_d1.hex_a5.Thm_DirichletBridge_dirichletResolventZero_injective
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_a3.hex_2f.Thm_DirichletBridge_domainL2_infinite
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    ∃ u : (dirichletOperator Ω hbdd).domain,
      ‖(u : DomainL2 Ω)‖ = 1 ∧
      dirichletOperator Ω hbdd u = spectralDirichletEigenvalue Ω hbdd j • (u : DomainL2 Ω) := by
  let K := dirichletResolventZero Ω hbdd
  let μ := PolyaBridge.CompactSpectral.spectralEigenvalue K j
  have hμ : 0 < μ := PolyaBridge.CompactSpectral.spectralEigenvalue_pos
    (dirichletResolventZero_compact Ω hopen hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
    (dirichletResolventZero_strictPositive Ω hopen hbdd)
    (domainL2_infinite Ω hopen hne) (by omega)
  obtain ⟨x, hxnorm, hx⟩ := PolyaBridge.CompactSpectral.exists_eigenvector_at_spectralEigenvalue
    (dirichletResolventZero_compact Ω hopen hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
    (dirichletResolventZero_strictPositive Ω hopen hbdd)
    (domainL2_infinite Ω hopen hne) (by omega : 0 < j)
  have hdom : x ∈ (dirichletOperator Ω hbdd).domain :=
    PolyaBridge.InverseOperator.eigenvector_mem_domain K μ hμ.ne' x hx
  refine ⟨⟨x, hdom⟩, hxnorm, ?_⟩
  rw [spectralDirichletEigenvalue_eq_inverse Ω hbdd hj]
  exact PolyaBridge.InverseOperator.eigenvector_apply K
    (dirichletResolventZero_injective Ω hopen hbdd) μ hμ.ne' x hx
end DirichletBridge
