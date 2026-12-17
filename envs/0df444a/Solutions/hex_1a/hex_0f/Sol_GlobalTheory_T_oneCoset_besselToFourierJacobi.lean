-- Prove2me | solution 1 for GlobalTheory.T.oneCoset_besselToFourierJacobi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:35.517895+00:00
-- url     : https://prove2.me/submissions/b0784daa-cc48-40a1-8028-84219316a0a7

import Mathlib
import Definitions.hex_08.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneCosetBesselToFourierJacobi
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneCosetBesselToFourierJacobiStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ea.hex_08.Thm_GlobalTheory_FinPl_oneCosetBF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.OneCosetBF D := by
  first | exact @GlobalTheory.FinPl.oneCosetBF | exact GlobalTheory.FinPl.oneCosetBF | (intros; apply GlobalTheory.FinPl.oneCosetBF <;> assumption)
end _root_.GlobalTheory.T
