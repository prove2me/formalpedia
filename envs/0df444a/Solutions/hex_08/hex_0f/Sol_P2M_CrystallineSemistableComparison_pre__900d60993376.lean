-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_pre__900d60993376
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:01:16.12988+00:00
-- url     : https://prove2.me/submissions/cdb4ffc9-aaf2-4e07-a892-4feb283aac95

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_c6.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullTId
import Definitions.hex_a8.hex_fc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
import Theorems.hex_0b.hex_da.Thm_CrystallineSemistableComparison_cP_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {R : Per l K} {G : Model l K → Prop} {D : Dat R} (hF : R.Facts) (hL : D.Laws G) (E : EMap G D)
  (β : BMap G D) (κ : PMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution : PrepairingEtaleValue := by
  intro l _ K R G D hF hE hL E β κ
  exact ⟨preP hF hL E β κ hE, fun G' S ht hq hS M hM hM' n => cP_span hF hL E β κ hM G' S ht hq hS hM' n,
    fun M hM a n v φ => cP_toV hF hL E β κ hM a n v φ⟩
end CrystallineSemistableComparison
