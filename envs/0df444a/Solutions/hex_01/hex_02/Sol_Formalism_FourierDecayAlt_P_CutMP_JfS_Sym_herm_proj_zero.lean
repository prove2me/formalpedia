-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_proj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:12.107573+00:00
-- url     : https://prove2.me/submissions/f688e1da-2831-44da-97b7-95374acf3708

import Definitions.hex_40.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroOfTrace
import Definitions.hex_8c.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSelfNeZero
import Theorems.hex_8e.hex_b2.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_left
import Theorems.hex_b1.hex_0b.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_sub_left
import Theorems.hex_68.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_smul_left
import Theorems.hex_bd.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_sub_left
import Theorems.hex_67.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_left
import Theorems.hex_e6.hex_1a.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_smul_left
import Theorems.hex_0c.hex_1c.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_smul_left
import Theorems.hex_4f.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_smul_left
import Theorems.hex_28.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_sub_left
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_f4.hex_f9.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_left
import Theorems.hex_14.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_sub_left
import Theorems.hex_8d.hex_6b.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_left
import Theorems.hex_13.hex_f1.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_sub_left
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_c8.hex_fe.Thm_PI_PolynomialProperness_CoreW_herm_smul_left
import Theorems.hex_64.hex_b6.Thm_PI_PolynomialProperness_CoreW_herm_sub_left
import Theorems.hex_6b.hex_2c.Thm_PI_StabSplit_UnipW_herm_sub_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
theorem _root_.solution (x z : Fin (2 * r + k + 1) → ℂ) (hc : herm (Hpk k r) z z ≠ 0) :
    herm (Hpk k r) (x - (herm (Hpk k r) x z / herm (Hpk k r) z z) • z) z = 0 := by
  rw [herm_sub_left, herm_smul_left]
  field_simp
  ring
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
