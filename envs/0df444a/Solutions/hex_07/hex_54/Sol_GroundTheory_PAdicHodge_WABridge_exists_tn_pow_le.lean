-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_tn_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:40:15.734946+00:00
-- url     : https://prove2.me/submissions/bf181f5f-f92e-43bd-adc5-0a79c482bc55

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_5d.hex_94.Thm_GroundTheory_PAdicHodge_WABridge_tn_nonneg
import Theorems.hex_d4.hex_3e.Thm_GroundTheory_PAdicHodge_WABridge_coe_powRadius
import Theorems.hex_d3.hex_88.Thm_GroundTheory_PAdicHodge_WABridge_extNorm_awayToExt
import Theorems.hex_7a.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_exists_extNorm_sum_le
import Theorems.hex_b7.hex_51.Thm_GroundTheory_PAdicHodge_WABridge_extFrob_rep
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_25.hex_fe.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_extFrob
import Theorems.hex_80.hex_f6.Thm_GroundTheory_PAdicHodge_WAEval_awayToExt_natCast
import Theorems.hex_65.hex_d5.Thm_GroundTheory_PAdicHodge_WittTilt_gn_algebraMap_le_one
import Theorems.hex_10.hex_3c.Thm_GroundTheory_PAdicHodge_WittTilt_gn_natCast_p
import Theorems.hex_ad.hex_24.Thm_GroundTheory_PAdicHodge_WittTilt_gn_nonneg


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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
  {y : Fin m → (teichLift ℂ_[p] p).RobbaTilde}
  (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
    ∑ j, (p : (teichLift ℂ_[p] p).RobbaTilde) * ainfTilde p (C i j) * y j)
  (ha : ∀ i, y i ∈ allRad p)
include hy
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (i : Fin m) (r : Set.Ioo (0 : ℝ) 1) :
    ∃ j, tn (ha i) r ^ p ≤ (r : ℝ) ^ p * tn (ha j) ((frob ℂ_[p] p).powRadius r) := by
  set r' := (frob ℂ_[p] p).powRadius r
  have h1 : tn (ha i) r ^ p = (𝓣).extNorm r' (topRad r') ((frob ℂ_[p] p).extFrob r (rep (ha i) r)) := by
    have := (frob ℂ_[p] p).extNorm_extFrob r (topRad r) (rep (ha i) r)
    rw [frob_a, pow_one] at this
    rw [tn, ← this]
    rfl
  obtain ⟨j, -, hj⟩ := exists_extNorm_sum_le (topRad r') (s := Finset.univ) ⟨i, Finset.mem_univ i⟩
    (fun j => (p : (𝓣).RobbaExt r') * awayToExt p r' (algebraMap _ 𝔸 (C i j)) * rep (ha j) r')
  refine ⟨j, ?_⟩
  rw [h1, extFrob_rep C hy ha i r]
  refine hj.trans ?_
  rw [(𝓣).extNorm_mul, (𝓣).extNorm_mul, ← awayToExt_natCast, extNorm_awayToExt, extNorm_awayToExt,
    map_natCast, gn_natCast_p (K := ℂ_[p]) (topRad r').2.1]
  have hr' : ((topRad r' : Set.Ioc (0 : ℝ) r') : ℝ) = (r : ℝ) ^ p := coe_powRadius r
  have hC1 := gn_algebraMap_le_one (K := ℂ_[p]) (p := p) (topRad r').2.1 (rad_lt_one r' (topRad r')).le (C i j)
  have hg0 := gn_nonneg (K := ℂ_[p]) (p := p) (topRad r').2.1 (algebraMap _ 𝔸 (C i j))
  rw [hr'] at hC1 hg0 ⊢
  have hnn := tn_nonneg (ha j) r'
  calc (r : ℝ) ^ p * gn ℂ_[p] p ((r : ℝ) ^ p) (algebraMap _ 𝔸 (C i j)) *
        (𝓣).extNorm r' (topRad r') (rep (ha j) r')
      ≤ (r : ℝ) ^ p * 1 * tn (ha j) r' := by
        have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ p := pow_nonneg r.2.1.le _
        gcongr
        exact le_rfl
    _ = (r : ℝ) ^ p * tn (ha j) r' := by ring
end GroundTheory.PAdicHodge.WABridge
