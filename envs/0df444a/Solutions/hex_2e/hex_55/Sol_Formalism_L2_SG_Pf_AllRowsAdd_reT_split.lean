-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsAdd.reT_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:26:06.362877+00:00
-- url     : https://prove2.me/submissions/93e04f15-bd28-4f9e-8790-c1cdc4883bc9

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_51.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRMul
import Definitions.hex_60.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsAdd
import Theorems.hex_47.hex_cb.Thm_Formalism_L2_SG_Pf_AllRowsAdd_eT_split
import Theorems.hex_99.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsAdd_hS_X
import Theorems.hex_86.hex_38.Thm_Formalism_L2_SG_Pf_AllRowsAdd_isRConvF_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsAdd
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
variable (X : HidaSetting D)
open Classical
namespace Formalism.L2.SG.Pf.AllRowsAdd
theorem _root_.solution (S : Set (Tup2 D)) : ReT X S = ∑ t ∈ (labT (D := D)).filter (· ∈ S), ReT X {t} := by
  have h := isRConvF_sum X ((labT (D := D)).filter (· ∈ S)) (fun t => eT X {t}) (fun t => ReT X {t})
    (fun t => reT_spec X (etInt_holds X) {t})
  rw [← eT_split (hS_X X) S] at h
  exact isRConvF_unique X (reT_spec X (etInt_holds X) S) h
end Formalism.L2.SG.Pf.AllRowsAdd
