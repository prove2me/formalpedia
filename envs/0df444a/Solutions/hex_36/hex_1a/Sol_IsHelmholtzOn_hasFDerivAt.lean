-- Prove2me | solution 1 for IsHelmholtzOn.hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:33:00.065999+00:00
-- url     : https://prove2.me/submissions/137e6b2e-3588-4657-8b5d-5bcd249e134e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
namespace IsHelmholtzOn
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
  ((hψ.1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
end IsHelmholtzOn
