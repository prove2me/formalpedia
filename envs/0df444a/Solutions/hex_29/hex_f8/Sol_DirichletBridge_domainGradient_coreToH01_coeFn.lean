-- Prove2me | solution 1 for DirichletBridge.domainGradient_coreToH01_coeFn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:33.921969+00:00
-- url     : https://prove2.me/submissions/44c9bf05-32e9-46af-99fa-7ea1bb8b22b2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (i : Fin 2) (u : SmoothCore Ω) :
    domainGradient Ω i (coreToH01 Ω u) =ᵐ[volume.restrict Ω]
      fun z => fderiv ℝ (u : ℂ → ℝ) z (direction i) := by
  simp only [domainGradient, ContinuousLinearMap.comp_apply, gradient_coreToH01]
  exact (restrictL2_coeFn Ω (coreDeriv Ω (direction i) u)).trans
    (ae_restrict_of_ae (core_deriv_memLp Ω u (direction i)).coeFn_toLp)
end DirichletBridge
