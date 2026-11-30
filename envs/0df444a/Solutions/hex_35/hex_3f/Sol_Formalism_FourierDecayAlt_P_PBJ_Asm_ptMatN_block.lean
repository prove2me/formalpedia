-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Asm.ptMatN_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:39:06.014355+00:00
-- url     : https://prove2.me/submissions/003bb38b-6da9-47de-8dba-b702d1b40883

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Theorems.hex_45.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_append
import Theorems.hex_c1.hex_52.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_long
import Theorems.hex_bc.hex_91.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_one
import Theorems.hex_c6.hex_00.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptBlock_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm
namespace Formalism.FourierDecayAlt.P.PBJ.Asm
theorem _root_.solution (m : ℕ) (t c : ℂ) :
    D.ptMatN [(m + 1, t), (1, c)] (m + 1 + 1) = G.ptBlock (m + 1) t c := by
  have h := ptMatN_append [(m + 1, t)] [(1, c)]
  have e1 : D.ptMatN [(m + 1, t)] (D.ptSize [(m + 1, t)]) = G.ptLong (m + 1) t := ptMatN_long (m + 1) t
  have e2 : D.ptMatN [(1, c)] (D.ptSize [(1, c)]) = Matrix.of fun _ _ => c := ptMatN_one c
  rw [e1, e2] at h
  rw [ptBlock_eq]; exact h
end Formalism.FourierDecayAlt.P.PBJ.Asm
