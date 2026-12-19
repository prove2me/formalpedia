-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_WAFrac_annMap__Ann_71b6723afb2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:10:01.630761+00:00
-- url     : https://prove2.me/submissions/c03dd6ca-d8ee-4797-9fd2-0885aa08929c

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_69.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annMap_coeAnn
import Theorems.hex_d7.hex_e7.Thm_GroundTheory_PAdicHodge_WittTilt_toB_algebraMap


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
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : Gal(PadicAlgCl p/K)) (P : (𝓣).Pt) :
    (galIso σ).annMap ((𝓣).ξAnn (ρ0 := ρ0) (σ0 := σ0) P.1) = (𝓣).ξAnn (galPt σ P).1 := by
  rw [TeichLift.ξAnn, TeichLift.TeichIso.annMap_coeAnn, TeichLift.ξAnn]
  congr 1
  apply Subtype.ext
  show (galIso σ).toB (algebraMap (WC p) (𝓣).B P.1) = algebraMap (WC p) (𝓣).B ((galIso σ).ψ P.1)
  rw [TeichLift.TeichIso.toB_algebraMap]
end GroundTheory.PAdicHodge.WAFrac
