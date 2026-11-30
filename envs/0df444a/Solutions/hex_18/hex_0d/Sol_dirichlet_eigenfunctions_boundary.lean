-- Prove2me | solution 1 for dirichlet_eigenfunctions_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:45.753474+00:00
-- url     : https://prove2.me/submissions/407fc8bd-37ca-47c7-b14c-beaa9139aa8d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_01.hex_52.Thm_dirichlet_eigenfunctions_boundary_proof

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2)) :
    ∃ (V : Set ℂ) (φ : Fin J.card → ℂ → ℂ), IsOpen V ∧ F '' sphere 0 rs ⊆ V ∧
      (∀ i, ContDiffOn ℝ 1 (φ i) V) ∧
      (∀ i, IsHelmholtzOn k (φ i) (F '' ball 0 rs)) ∧
      (∀ i, ∀ z ∈ F '' sphere 0 rs, φ i z = 0) ∧
      ∀ c : Fin J.card → ℂ, c ≠ 0 → ∃ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, c i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) ≠ 0 :=
  dirichlet_eigenfunctions_boundary_proof F U hU hDU hF hinj hk hrs J hJ
