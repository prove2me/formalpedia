-- Prove2me | solution 1 for DirichletBridge.finrank_complexified_compact_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:01.911435+00:00
-- url     : https://prove2.me/submissions/28dec58a-f351-4de0-af3d-981327df3c6f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_9a.Thm_DirichletBridge_finrank_complexified_eigenspace
public import Theorems.hex_b5.hex_1d.Thm_DirichletBridge_compact_eigenspace_finite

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (hT : IsCompactOperator T)
    (μ : ℝ) (hμ : μ ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
  letI := compact_eigenspace_finite T hT μ hμ
  exact finrank_complexified_eigenspace Ω T μ
end DirichletBridge
