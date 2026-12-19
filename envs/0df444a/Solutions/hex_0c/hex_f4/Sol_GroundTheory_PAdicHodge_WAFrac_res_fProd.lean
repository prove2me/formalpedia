-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.res_fProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:27.657902+00:00
-- url     : https://prove2.me/submissions/1da2e0fd-a35a-4bf8-8a3b-d37d64cb4dc6

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_ac.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_map_prod
import Theorems.hex_00.hex_2b.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_eq_g_zero_mul
import Theorems.hex_57.hex_db.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_ptSeq_succ__2e102b48aecb
import Theorems.hex_8a.hex_8b.Thm_GroundTheory_PAdicHodge_WAFrac_fInf_g
import Theorems.hex_42.hex_5c.Thm_GroundTheory_PAdicHodge_WAFrac_res_normPtExt
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res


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
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    (𝓣).res ((frob ℂ_[p] p).powRadius_le_self ρ0) (fInf P0 ρ0).prod =
      (𝓣).normPtExt P0.2 ((frob ℂ_[p] p).powRadius ρ0) *
        (fInf (frobPt P0) ((frob ℂ_[p] p).powRadius ρ0)).prod := by
  set ρ1 := (frob ℂ_[p] p).powRadius ρ0
  have h1 : (𝓣).res ((frob ℂ_[p] p).powRadius_le_self ρ0) (fInf P0 ρ0).prod = (fInf P0 ρ1).prod :=
    InfProd.map_prod _ _ _ ((𝓣).continuous_res _) fun n => by
      rw [fInf_g, fInf_g, res_normPtExt]
  have h2 : ((fInf P0 ρ1).shift 1).prod = (fInf (frobPt P0) ρ1).prod :=
    InfProd.map_prod _ _ (RingHom.id _) continuous_id fun n => by
      show (fInf P0 ρ1).g (1 + n) = _
      rw [fInf_g, fInf_g, add_comm, ptSeq_succ']
  rw [h1, (fInf P0 ρ1).prod_eq_g_zero_mul, h2, fInf_g, ptSeq_zero]
end GroundTheory.PAdicHodge.WAFrac
