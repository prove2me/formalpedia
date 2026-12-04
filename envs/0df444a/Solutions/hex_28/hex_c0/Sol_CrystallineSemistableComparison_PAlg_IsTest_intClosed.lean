-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.IsTest.intClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:20:39.735175+00:00
-- url     : https://prove2.me/submissions/32242631-b0aa-4207-b446-11fe832da1e0

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_07.hex_fc.Thm_CrystallineSemistableComparison_PAlg_l_mem_nzd_U
import Theorems.hex_b4.hex_52.Thm_CrystallineSemistableComparison_PAlg_IsTest_val_aic
import Theorems.hex_5e.hex_f4.Thm_CrystallineSemistableComparison_RL_int_closed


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
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}
namespace CrystallineSemistableComparison.PAlg
namespace IsTest
theorem _root_.solution (h : A.IsTest) (x : A.Ug) (hx : IsIntegral A.U x) : ∃ y, algebraMap A.U A.Ug y = x :=
  RL.int_closed _ A.l_mem_nzd_U h.val_aic.1 x hx
end IsTest
end CrystallineSemistableComparison.PAlg
