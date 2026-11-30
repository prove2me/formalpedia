-- Prove2me | solution 1 for LateralTheory.E.longPfSes.ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:14:00.423465+00:00
-- url     : https://prove2.me/submissions/144f5ef1-6037-4b43-9b71-f2f84b451ace

import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Definitions.hex_3b.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_longPfSes
import Theorems.hex_db.hex_0d.Thm_LateralTheory_E_longPfSes_nat1
import Theorems.hex_26.hex_d1.Thm_LateralTheory_E_longPfSes_nat2
import Theorems.hex_01.hex_24.Thm_LateralTheory_E_longPfSes_sesK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.longPfSes
open LateralTheory.E.CxDescPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.longPfSes
theorem _root_.solution : LateralTheory.E.longPf.Ses := fun _ _ N =>
  ⟨fun K => ι K N, fun K => pp K N, fun K => ιp K N, fun K => sesK K N, fun g => ⟨nat1 g N, nat2 g N⟩⟩
end LateralTheory.E.longPfSes
