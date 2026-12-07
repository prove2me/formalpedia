-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B__B_bfebaffccc69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:39.498276+00:00
-- url     : https://prove2.me/submissions/e4381c9c-8756-4ac7-b395-58590b9e7656

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_34.hex_cd.Thm_PositivityTheory_LocInh_GaloisCommutant_comm_self
import Theorems.hex_78.hex_b2.Thm_PositivityTheory_LocInh_GaloisCommutant_phi_galCris
import Theorems.hex_46.hex_63.Thm_P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927
import Theorems.hex_69.hex_57.Thm_P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a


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
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) (b : Per6.Bcris l) : Per6.φB l (Per6.σB g b) = Per6.σB g (Per6.φB l b) :=
  comm_self (cB_isFrac l) _ _ (fun x =>
    (((congrArg (Per6.φB l) (σB_cB g x)).trans (φB_cB _)).trans
      (congrArg (Per6.cB l) (phi_galCris g x))).trans
      ((congrArg (Per6.σB g) (φB_cB x)).trans (σB_cB g _)).symm) b
end PositivityTheory.LocInh
