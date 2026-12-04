-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.xuv_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:11:13.721297+00:00
-- url     : https://prove2.me/submissions/515b4d07-71d6-4496-80aa-dbc191348c67

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
import Theorems.hex_05.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_vmv_mulVec
import Theorems.hex_78.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_star_hpk_dot
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_1d.hex_e0.Thm_PI_PolynomialProperness_TauN_vmv_mulVec
import Theorems.hex_0a.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_star_hpk_dot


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
theorem _root_.solution (u v y : Fin (2 * r + k + 1) → ℂ) :
    Xuv k r u v *ᵥ y = herm (Hpk k r) y v • u - herm (Hpk k r) y u • v := by
  unfold Xuv
  rw [Matrix.sub_mulVec, vmv_mulVec, vmv_mulVec, star_hpk_dot, star_hpk_dot]
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
