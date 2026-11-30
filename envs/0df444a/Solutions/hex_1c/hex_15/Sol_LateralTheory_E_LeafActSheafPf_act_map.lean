-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.act_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:16:22.144078+00:00
-- url     : https://prove2.me/submissions/9ce84d95-26d0-4880-93a7-1d076851f33b

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_74.hex_98.Thm_LateralTheory_E_LeafActSheafPf_map_res
import Theorems.hex_00.hex_f4.Thm_P2M_LateralTheory_E_LeafActSheafPf_map_smul__89ddbc600877
import Theorems.hex_0f.hex_82.Thm_LateralTheory_E_LeafActSheafPf_good_unique
import Theorems.hex_12.hex_8e.Thm_LateralTheory_E_LeafActSheafPf_act_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}
namespace LateralTheory.E.LeafActSheafPf
theorem _root_.solution {F G : Shv (ZMod q)} (φ : F ⟶ G) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b : Sec F U) :
    Sec.map φ (act F a b) = act G a (Sec.map φ b) := by
  refine good_unique G a _ _ _ (fun V g x hx => ?_) (act_good G a _)
  rw [map_res, act_good F a b V g x hx, map_smul', map_res]
end LateralTheory.E.LeafActSheafPf
