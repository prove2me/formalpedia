-- Prove2me | solution 1 for IsHelmholtzOn.continuousOn_fderiv_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:48:45.257134+00:00
-- url     : https://prove2.me/submissions/502297a8-9c5e-4948-86e5-ef487d0396bb

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8e.hex_ff.Thm_IsHelmholtzOn_contDiffOn_fderiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
namespace IsHelmholtzOn
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) (ball 0 R) :=
  hψ.contDiffOn_fderiv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
end IsHelmholtzOn
