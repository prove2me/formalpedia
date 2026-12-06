-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:40:09.979823+00:00
-- url     : https://prove2.me/submissions/3e6cf790-1376-46a2-a907-a01b4e6f2ea4

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_57.hex_63.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh.GaloisCommutant
theorem _root_.solution (g : GQ l) (x : Per6.BdR l) : Per6.σD g x = Per6.toBot g • x := by
  rw [σD_eq, gal_smul_bDeRham_def]
end PositivityTheory.LocInh.GaloisCommutant
