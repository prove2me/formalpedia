-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.galIso_tildeMap_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:12:06.332807+00:00
-- url     : https://prove2.me/submissions/84e750c4-396b-4770-a673-b7aeb2e94dd3

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_6d.hex_7d.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_mul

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (σ τ : Gal(PadicAlgCl p/K)) (x : (teichLift ℂ_[p] p).RobbaTilde) :
    (galIso (σ * τ)).tildeMap x = (galIso σ).tildeMap ((galIso τ).tildeMap x) := by
  rw [galIso_mul, TeichLift.TeichIso.tildeMap_comp]
end GroundTheory.PAdicHodge.WittTilt
