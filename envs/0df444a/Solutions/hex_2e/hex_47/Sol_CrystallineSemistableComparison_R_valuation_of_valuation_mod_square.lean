-- Prove2me | solution 1 for CrystallineSemistableComparison.R.valuation_of_valuation_mod_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:17:00.00266+00:00
-- url     : https://prove2.me/submissions/36b7981c-0704-4d23-9228-a5584e1e76de

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_4d.hex_f5.Thm_CrystallineSemistableComparison_R_mk_mem_jacobson
import Theorems.hex_f6.hex_06.Thm_CrystallineSemistableComparison_R_mem_jacobson_of_complete
import Theorems.hex_e4.hex_ba.Thm_CrystallineSemistableComparison_RL_dich_of_mod
import Theorems.hex_b6.hex_42.Thm_CrystallineSemistableComparison_RL_val_of_dich
import Theorems.hex_9d.hex_58.Thm_CrystallineSemistableComparison_RL_valuation_square_of_valuation_mod
import Theorems.hex_01.hex_42.Thm_GlobalTheory_CompanionTheory_DichMod_dich_of_mod
import Theorems.hex_3f.hex_ae.Thm_GlobalTheory_CompanionTheory_Idem_val_of_dich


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
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
namespace CrystallineSemistableComparison.R
theorem _root_.solution (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S] (h : Val0 (S ⧸ Ideal.span {ϖ ^ 2})) : Val ϖ :=
  RL.val_of_dich ϖ fun m hm =>
    RL.dich_of_mod _ (mk_mem_jacobson (mem_jacobson_of_complete ϖ) _) (RL.valuation_square_of_valuation_mod ϖ h m hm.isPrime)
end CrystallineSemistableComparison.R
