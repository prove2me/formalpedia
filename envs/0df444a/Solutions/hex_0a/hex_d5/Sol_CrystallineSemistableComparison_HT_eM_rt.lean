-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.eM_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T17:48:14.448933+00:00
-- url     : https://prove2.me/submissions/791484f2-055b-4cec-802b-0b83de816dd3

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_ce.hex_b4.Thm_CrystallineSemistableComparison_HT_nz
import Theorems.hex_d2.hex_6c.Thm_CrystallineSemistableComparison_E_Main_etRoot
import Theorems.hex_5f.hex_ae.Thm_CrystallineSemistableComparison_E_Main_lcNat
import Theorems.hex_bc.hex_62.Thm_CrystallineSemistableComparison_E_Main_lcSpec
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_2e.hex_97.Thm_CrystallineSemistableComparison_E_morCup
import Theorems.hex_e7.hex_f5.Thm_GlobalTheory_CompanionTheory_FRootCls_eM_root
import Theorems.hex_7c.hex_27.Thm_GlobalTheory_CompanionTheory_LcNatProof_lcNat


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
theorem _root_.solution (H : RIn l) (r : Roots l) (M : Model l K) (n : ℕ) (i : ℤ) :
    eM lcNat H r M n i 0 (rootClass i (r.zetaX M n)) = CH.oneH (AcrEl M.P n) :=
  haveI := nz (l := l) n
  GlobalTheory.CompanionTheory.FRootCls.eM_root lcSpec morCup etRoot etIn.gen lcNat H r M n i
end CrystallineSemistableComparison.HT
