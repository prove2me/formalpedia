-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_EH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:08.449522+00:00
-- url     : https://prove2.me/submissions/de810808-6754-4354-8520-941003bee8c3

import Definitions.hex_f7.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtRightDerivativeCurve
import Definitions.hex_f6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGOfSf
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_8c.hex_85.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_add
import Theorems.hex_43.hex_08.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_congr
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_csmul
import Theorems.hex_f4.hex_c4.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_rdV
import Theorems.hex_03.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx3_hpart_lie
import Theorems.hex_72.hex_d2.Thm_Formalism_FourierDecayAlt_P_Qx3_lieLev_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
theorem _root_.solution (a b : Fin (mdim k ρ (Fin.last ρ))) :
    ParOK k ρ (E := E) (EH k ρ (posL k ρ (Fin.last ρ) a) (posL k ρ (Fin.last ρ) b)) :=
  parOK_congr (parOK_add (parOK_rdV (Formalism.FourierDecayAlt.P.Qx3.lieLev_of (Formalism.FourierDecayAlt.P.Qx3.hpart_lie (Fin.last ρ) a b).1))
    (parOK_csmul Complex.I
      (parOK_rdV (Formalism.FourierDecayAlt.P.Qx3.lieLev_of (Formalism.FourierDecayAlt.P.Qx3.hpart_lie (Fin.last ρ) a b).2)))) (fun f g => rfl)
end Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
