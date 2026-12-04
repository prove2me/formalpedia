-- Prove2me | solution 1 for CrystallineSemistableComparison.SH.red_galBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:12:50.700507+00:00
-- url     : https://prove2.me/submissions/db13d925-0c08-44ac-92ec-d0481edd9187

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
open CrystallineSemistableComparison.SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
namespace CrystallineSemistableComparison.SH
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (n : ℕ) (r : (base l).Acr (n + 1)) :
    (base l).red n.le_succ (galBase σ (n + 1) r) = galBase σ n ((base l).red n.le_succ r) :=
  ((pdOk_twId σ _).red_acr n.le_succ _).trans (congrArg (twAcr σ _ n) ((pdOk_hom (baseTw σ)).red_acr n.le_succ r))
end CrystallineSemistableComparison.SH
