-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.natCard_codeWordStages_finiteGroup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:15:59.687481+00:00
-- url     : https://prove2.me/submissions/5e7ecb6c-50e9-4a40-934a-d920a2bccb3d

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_64.hex_96.Thm_Formalism_L2_SG_Pf_AllRowsKpp_prod_sigma_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
variable {X}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution : Fintype.card (G0g D.nd) =
    Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 0))) ^ D.R.f * Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 1))) ^ D.R.f := by
  classical
  rw [← prod_sigma_const (fun k => Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k)))), Fintype.card_pi]
  refine Finset.prod_congr rfl fun kv _ => ?_
  rw [Nat.card_eq_fintype_card]
end Formalism.L2.SG.Pf.AllRowsKpp
