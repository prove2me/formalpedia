-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq__bc1d9bac5803
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:30.100064+00:00
-- url     : https://prove2.me/submissions/206ba007-2c49-425d-b127-83aace65df1d

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_36.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq
import Theorems.hex_94.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_minor_matrix_permuted_rows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (J : Fin (r + k) → Fin (2 * r + k + 1)) :
    beJ k r z g J = (((sigF_inv k r).toPerm.sign : ℤ) : ℂ) * (Mr k r (C0' k r z g) (fun l => bvec (J l))).det := by
  rw [beJ_eq, minor_matrix_permuted_rows, Matrix.det_permute]
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
