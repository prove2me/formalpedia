-- Prove2me | Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
-- name    : GroundTheory_PAdicHodge_WAFracFrobAnn
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:37.686036+00:00
-- url     : https://prove2.me/theorems/e0d95622-88f9-5c0e-83eb-6e3f96b819b6
-- title:
--   WAFrac Frob Ann
-- statement:
--   Definitions and structural lemmas for WAFrac Frob Ann, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
abbrev inRad : Set.Ioc (0 : ℝ) ρ1 := (𝔽).radPow ρ1
abbrev circ : Set.Ioo (0 : ℝ) 1 := (𝔽).powRadius ρ1
theorem coe_circ : ((circ p ρ1 : Set.Ioo (0 : ℝ) 1) : ℝ) = (ρ1 : ℝ) ^ p := by
  show (ρ1 : ℝ) ^ p ^ (𝔽).a = _; rw [frob_a, pow_one]
theorem coe_inRad : ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ) = (ρ1 : ℝ) ^ p := coe_circ p ρ1
theorem coe_topRad_circ : ((topRad (circ p ρ1) : Set.Ioc (0 : ℝ) (circ p ρ1)) : ℝ) = (ρ1 : ℝ) ^ p :=
  coe_circ p ρ1
theorem inRad_le_circ : ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ) ≤ (topRad (circ p ρ1) : ℝ) := by
  rw [coe_inRad, coe_topRad_circ]
theorem powRad_inRad_le :
    ((((𝔽).powRad (inRad p ρ1)) : Set.Ioc (0 : ℝ) (circ p ρ1)) : ℝ) ≤ (topRad (circ p ρ1) : ℝ) := by
  rw [TeichLift.TeichFrob.coe_powRad, frob_a, pow_one, coe_inRad, coe_topRad_circ, ← pow_mul]
  exact pow_le_pow_of_le_one ρ1.2.1.le ρ1.2.2.le (Nat.le_mul_of_pos_left p hp.out.pos)
theorem circ_le : ((circ p ρ1 : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ1 := (𝔽).powRadius_le_self ρ1
def resCirc : (𝓣).Ann ρ1 (inRad p ρ1) →+* (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1)) :=
  (𝓣).annRes (circ_le p ρ1) (inRad_le_circ p ρ1)
def frobCirc : (𝓣).Ann ρ1 (inRad p ρ1) →+* (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1)) :=
  ((𝓣).annRes (le_refl ((circ p ρ1 : Set.Ioo (0 : ℝ) 1) : ℝ)) (powRad_inRad_le p ρ1)).comp (𝔽).annFrob
abbrev circRad : AnnRad (circ p ρ1) (topRad (circ p ρ1)) := annIn (circ p ρ1) (topRad (circ p ρ1))
variable {p}
section Step3
variable (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
include hσ in
theorem inv_p_le_circ : (p : ℝ)⁻¹ ≤ ((topRad (circ p ρ1) : Set.Ioc (0 : ℝ) (circ p ρ1)) : ℝ) := by
  rw [coe_topRad_circ]; rw [coe_inRad] at hσ; exact hσ
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
end Step3
end WAFrac
end GroundTheory.PAdicHodge


