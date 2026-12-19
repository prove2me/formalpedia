-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.isUnit_of_eq_mul_of_ptRad_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:10:29.602403+00:00
-- url     : https://prove2.me/submissions/0edc52e5-96d7-4870-ac2f-b4927d5168cf

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {P Q : (𝓣).Pt} {B : (𝓣).int} (h : P.1 = Q.1 * B)
    (hr : (𝓣).ptRad P.1 = (𝓣).ptRad Q.1) : IsUnit B := by
  rw [(𝓣).isUnit_int_iff]
  have h0 : (𝓣).red (P.1 : WC p) = (𝓣).red (Q.1 : WC p) * (𝓣).red (B : WC p) := by
    rw [h, Subring.coe_mul, map_mul]
  have hP : ‖(𝓣).red (P.1 : WC p)‖ = (𝓣).ptRad P.1 := by rw [← coeff_zero]; rfl
  have hQ : ‖(𝓣).red (Q.1 : WC p)‖ = (𝓣).ptRad Q.1 := by rw [← coeff_zero]; rfl
  have hQ0 : 0 < (𝓣).ptRad Q.1 := (𝓣).ptRad_pos' Q.2
  have := congrArg norm h0
  rw [norm_mul, hP, hQ, hr] at this
  have h1 : (𝓣).ptRad Q.1 * 1 = (𝓣).ptRad Q.1 * ‖(𝓣).red (B : WC p)‖ := by rw [mul_one]; exact this
  exact (mul_left_cancel₀ hQ0.ne' h1).symm
end GroundTheory.PAdicHodge.WAFrac
