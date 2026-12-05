-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.EtP.isFirstChern_of_etale_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:43.901579+00:00
-- url     : https://prove2.me/submissions/b421cf00-da5f-4fbb-af1c-c8b45a94d256

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_51.hex_a0.Thm_CrystallineSemistableComparison_E_isFirstChern_of_cocycle
import Theorems.hex_6c.hex_af.Thm_CrystallineSemistableComparison_E_tCo_cls
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
namespace EtP
theorem _root_.solution {e : E.EtFam l K} (h : EtP e) (M : Model l K) (D : LineData M.X) (r : Roots l) (v : M.T 2) (hv : IsEtaleFirstChernUntwisted r D v) :
    E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D (e.tMul M v) :=
  isFirstChern_of_cocycle fun C _ G Λ n => (h.c1 M D r v hv C G Λ n).elim fun z a => a.elim fun hz b =>
    Exists.intro (tCo G n 2 z) (And.intro b.1 (tCo_cls M G n e v z hz b.2.symm))
end EtP
end CrystallineSemistableComparison.HT
