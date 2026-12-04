-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.lvL_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:00.539864+00:00
-- url     : https://prove2.me/submissions/d11cdb08-a4c4-44e5-9f80-aac00c5764e7

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Theorems.hex_cb.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_zeta_mem_self_adjoint_levels
import Theorems.hex_a8.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_zb
import Theorems.hex_01.hex_ef.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_gg
import Theorems.hex_27.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_ggi
import Theorems.hex_b1.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_nab
import Theorems.hex_54.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_nabs
import Theorems.hex_3d.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_Dr
import Theorems.hex_5d.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_Drb
import Theorems.hex_ae.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_Tprod
import Theorems.hex_3c.hex_9b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_Tvprod
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
variable {P}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution {X : A P (DQ P)} (hX : X ∈ hatSet P L) : X ∈ MSl P := by
  have hl0 : ∀ Y, L.l0 Y ∈ MSl P := fun Y => by
    unfold LevelData.l0
    exact sub_mem (neg_mem (lvL_nab hL)) (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (lvL_zb hL) (lvL_ggi hL)))
  have hm0 : ∀ Y, L.m0 Y ∈ MSl P := fun Y => by
    unfold LevelData.m0
    exact sub_mem (neg_mem (lvL_nabs hL)) (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (zeta_mem_self_adjoint_levels hL) (lvL_ggi hL)))
  rcases hX with ((⟨Y, rfl⟩ | ⟨Y, rfl⟩) | ⟨Y, rfl⟩) | ⟨Y, rfl⟩
  · exact mul_mem (lvL_Dr hL) (lvL_Tprod hL Y 0 0)
  · exact mul_mem (mul_mem (lvL_Drb hL) (lvL_gg hL))
      (add_mem (mul_mem (hl0 Y) (lvL_Tprod hL Y 0 0)) (lvL_Tprod hL Y 1 0))
  · exact mul_mem (lvL_Drb hL) (lvL_Tvprod hL Y 0 0)
  · exact mul_mem (mul_mem (lvL_Dr hL) (lvL_gg hL))
      (add_mem (mul_mem (hm0 Y) (lvL_Tvprod hL Y 0 0)) (lvL_Tvprod hL Y 1 0))
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
