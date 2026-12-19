-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.isDenPt_galPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:20:41.209517+00:00
-- url     : https://prove2.me/submissions/c819a160-b27a-4802-8d4d-86bc31e20836

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_PAdicHodge_WAFrac_smul_mem_denSet
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_92.hex_64.Thm_GroundTheory_PAdicHodge_WAFrac_annMap_bcrisToAnn
import Theorems.hex_2e.hex_b0.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_annMap__Ann_71b6723afb2b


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
include hrel
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (hb : b ≠ 0) {P : (𝓣).Pt} (hP : IsDenPt a b P) (σ : Gal(PadicAlgCl p/K)) :
    IsDenPt a b (galPt σ P) := by
  intro β hβ
  have h1 := hP _ (smul_mem_denSet hε hζ hrel hb σ⁻¹ hβ)
  have h2 := map_dvd (galIso σ).annMap h1
  rw [annMap_ξAnn, annMap_bcrisToAnn] at h2
  have e : galPlus σ (σ⁻¹ • β) = β := smul_inv_smul σ β
  rwa [e] at h2
end GroundTheory.PAdicHodge.WAFrac
