-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_GlueP__b_cup_17fbe9bd4c94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:02:39.539314+00:00
-- url     : https://prove2.me/submissions/3a80829d-c5b7-43ec-9a8b-490107241818

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_df.hex_8a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneExAlt
import Theorems.hex_4d.hex_f8.Thm_CrystallineSemistableComparison_GlueBL_lim_cup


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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueP'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.GlueP'
theorem _root_.solution (hC : B.Compat l) (M : Model l K) {i j : ℕ} (x : (M.HA true).N i) (y : (M.HA true).N j)
    (z : (M.HA true).N (i + j)) (hz : (M.HA true).cup x y z) :
    M.MA.cup ((GlueB'.βS hC (B.schFn M.p) (okToOC l K) true i).lim x) ((GlueB'.βS hC (B.schFn M.p) (okToOC l K) true j).lim y)
      ((GlueB'.βS hC (B.schFn M.p) (okToOC l K) true (i + j)).lim z) :=
  GlueBL.lim_cup (fun j => GlueB'.βS hC (B.schFn M.p) (okToOC l K) true j)
    (fun n i j x y => hC.cup (B.schFn M.p) (okToOC l K) true n rfl x y) x y z hz
end CrystallineSemistableComparison.GlueP'
