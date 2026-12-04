-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_inHHC_holds_of__461a19238c31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:32:10.153252+00:00
-- url     : https://prove2.me/submissions/5014038e-a2e0-476d-9a97-ab9797b45ac6

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_bc.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHClosed
import Theorems.hex_33.hex_46.Thm_Formalism_L2_SG_Pf_inHHC_holds_of
import Theorems.hex_9b.hex_91.Thm_Formalism_L2_SG_Pf_fundBridge_holds
import Theorems.hex_21.hex_15.Thm_Formalism_L2_SG_Pf_idempotent_fixes_invariant_L2
import Theorems.hex_3c.hex_6e.Thm_Formalism_L2_SG_Pf_pserMeas_holds
import Theorems.hex_f3.hex_e6.Thm_Formalism_L2_SG_Pf_regular_fixes_invariant_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hS : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), KsetSplit X u)
    (hN : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), UnipotentConjugateInLevel X u)
    (hL : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), RatLevi X u)
    (hP : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), PsiProd X u)
    (hRph : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter), PserRph X u hK) :
    Formalism.L2.SG.Full.InHHC :=
  inHHC_holds_of hS hN hL hP (fun _ X => fundBridge_holds X) (fun _ X u hK => pserMeas_holds X u hK) hRph
    (fun _ X => regular_fixes_invariant_L2 X) (fun _ X => idempotent_fixes_invariant_L2 X)
end Formalism.L2.SG.Pf
