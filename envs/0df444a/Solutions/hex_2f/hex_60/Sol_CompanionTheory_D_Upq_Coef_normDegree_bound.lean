-- Prove2me | solution 1 for CompanionTheory.D.Upq.Coef.normDegree_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:26:41.039479+00:00
-- url     : https://prove2.me/submissions/6c56b040-0d4f-44f2-aad3-37b5d38a942d

import Mathlib
import Definitions.hex_5f.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSquareTransferIdentityHolds
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_1f.hex_56.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_BetaInfinityCoefficient
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_42.hex_16.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_FromDS
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_d9.hex_47.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_NormDeg
import Theorems.hex_0a.hex_37.Thm_CompanionTheory_D_Upq_Coef_capelli_coefficient_continuity
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_9e.hex_f3.Thm_CompanionTheory_LimBd_SchurHpk_threeDimData_schurH
import Theorems.hex_64.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_beta_infinity_absolute_bound
import Theorems.hex_38.hex_32.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_normDegG_of_leaves
import Theorems.hex_7c.hex_52.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_norm_square_transfer_identity_holds
import Theorems.hex_89.hex_1c.Thm_Formalism_FourierDecayAlt_P_b_any_of_xi
import Theorems.hex_88.hex_6d.Thm_MainStatements_BetaInf_betaInfinity_coefficient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
namespace CompanionTheory.D.Upq.Coef
theorem _root_.solution {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
    [FiniteDimensional ℂ Wq] [CompleteSpace Wp] [CompleteSpace Wq] (p : KB.Pl P Wp Wq) :
    NormDegG p :=
  normDegG_of_leaves norm_square_transfer_identity_holds capelli_coefficient_continuity beta_infinity_absolute_bound MainStatements.BetaInf.betaInfinity_coefficient
    Formalism.FourierDecayAlt.P.b_any_of_xi CompanionTheory.LimBd.SchurHpk.threeDimData_schurH
    CompanionTheory.D.gk.admitted.k_finite_smooth p
end CompanionTheory.D.Upq.Coef
