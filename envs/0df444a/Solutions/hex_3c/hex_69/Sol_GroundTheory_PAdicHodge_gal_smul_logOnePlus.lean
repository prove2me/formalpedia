-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_logOnePlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:47.522785+00:00
-- url     : https://prove2.me/submissions/c528559b-5f02-4a8e-a47e-b378bb1cccdf

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Theorems.hex_dd.hex_8b.Thm_GroundTheory_PAdicHodge_gal_smul_bdR_def
import Theorems.hex_46.hex_cd.Thm_GroundTheory_PAdicHodge_gal_smul_mem_maximalIdeal
import Theorems.hex_18.hex_15.Thm_GroundTheory_PAdicHodge_map_seriesEval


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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) {z : 𝔹} (hz : z ∈ 𝔪) :
    σ • logOnePlus 𝔪 z hz = logOnePlus 𝔪 (σ • z) (gal_smul_mem_maximalIdeal σ hz) := by
  rw [gal_smul_bdR_def, logOnePlus, logOnePlus]
  exact map_seriesEval (galBdRHom σ)
    (Ideal.map_le_iff_le_comap.2 fun x hx => by
      have h := gal_smul_mem_maximalIdeal σ hx
      rw [gal_smul_bdR_def] at h
      exact h) _ _ _
end GroundTheory.PAdicHodge
