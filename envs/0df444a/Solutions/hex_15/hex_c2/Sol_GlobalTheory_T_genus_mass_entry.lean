-- Prove2me | solution 1 for GlobalTheory.T.genus_mass_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:53:39.818435+00:00
-- url     : https://prove2.me/submissions/2a6928c0-8b55-4f18-aaf1-753bf47ed568

import Mathlib
import Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GenusMassEntry
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_54.hex_11.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_APerTw
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GenusMassEntryStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_d8.hex_f8.Thm_GlobalTheory_Fc_row_hTu_cTmin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ D, MassRatioUnderVolume D) → (∀ D, Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.GenusMassAt D 2) → ∀ (Q : V4.Slot) (Lk : LkT Bundle), Row Q Lk fun 𝒜 _ => R1.H_hTu (fun _ y => Formalism.MainNotions.StandardLattice.HarishChandraReduction.cTmin y) 𝒜 := by
  first | exact @GlobalTheory.Fc.row_hTu_cTmin | exact GlobalTheory.Fc.row_hTu_cTmin | (intros; apply GlobalTheory.Fc.row_hTu_cTmin <;> assumption)
end _root_.GlobalTheory.T
