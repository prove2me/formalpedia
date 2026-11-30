-- Prove2me | solution 1 for BddSupp.contDiff_logPot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:05.625764+00:00
-- url     : https://prove2.me/submissions/284df928-d17b-4059-bc30-174c8e4bfba0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a3.hex_d9.Thm_BddSupp_hasFDerivAt_logPot
public import Theorems.hex_cb.hex_88.Thm_BddSupp_continuous_gradPot
public import Theorems.hex_e6.hex_f7.Thm_BddSupp_fderiv_logPot

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) : ContDiff ℝ 1 (logPot f) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun w => (hf.hasFDerivAt_logPot w).differentiableAt,
    by rw [hf.fderiv_logPot]; exact hf.continuous_gradPot⟩
end BddSupp
