-- Prove2me | solution 1 for IsHelmholtzOn.continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:32:32.702313+00:00
-- url     : https://prove2.me/submissions/f79bb019-f192-46b0-b281-9b9eb306b677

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
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContinuousOn ψ (ball 0 R) := hψ.1.continuousOn
end IsHelmholtzOn
