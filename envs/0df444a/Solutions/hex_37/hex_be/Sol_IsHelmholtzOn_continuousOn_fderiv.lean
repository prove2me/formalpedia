-- Prove2me | solution 1 for IsHelmholtzOn.continuousOn_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:47:15.987068+00:00
-- url     : https://prove2.me/submissions/6d9f24e4-40fa-4b1e-8051-3d37dafe4b7e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8e.hex_ff.Thm_IsHelmholtzOn_contDiffOn_fderiv
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
namespace IsHelmholtzOn
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContinuousOn (fderiv ℝ ψ) (ball 0 R) := hψ.contDiffOn_fderiv.continuousOn
end IsHelmholtzOn
