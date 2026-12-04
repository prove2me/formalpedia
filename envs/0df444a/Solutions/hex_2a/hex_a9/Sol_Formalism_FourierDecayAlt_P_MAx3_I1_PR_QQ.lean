-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.PR_QQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:12:51.370938+00:00
-- url     : https://prove2.me/submissions/9d68ca62-68ab-48c5-8677-9d1f3f250634

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_76.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_mono
import Theorems.hex_ac.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_add
import Theorems.hex_06.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_mul
import Theorems.hex_3d.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_mul_const
import Theorems.hex_f4.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_const_mul
import Theorems.hex_6d.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_xA
import Theorems.hex_58.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_wA
import Theorems.hex_b9.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_lowering
import Theorems.hex_15.hex_62.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_raising_constant
import Theorems.hex_64.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_lower_sum
import Theorems.hex_ed.hex_b3.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_upper_sum
import Theorems.hex_87.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_quartic_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd Matrix
noncomputable section
variable (P : M.Par) (D : DAlg P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution (hk : 1 ≤ P.k) (a b : Fin 2) : PR (fun s : ℝ => QQr P D (s : ℂ) a b) (P.k + 1) := by
  have hx := PR_xA P D; have hl := polynomial_rate_lowering P D; have hm := polynomial_rate_raising_constant P D
  have h21 := polynomial_rate_lower_sum P D; have h12 := polynomial_rate_upper_sum P D; have h4 := polynomial_rate_quartic_sum P D; have hw := PR_wA P D
  fin_cases a <;> fin_cases b
  ·
    show PR (fun s : ℝ => t11 P D (s : ℂ)) (P.k + 1)
    unfold t11
    refine PR_add (PR_add (PR_add (PR_add ?_ ?_) ?_) ?_) ?_
    · exact PR_const_mul _ hw
    · exact PR_mono (PR_mul (PR_mul (PR_const_mul _ hx) hm) hl) (by omega)
    · exact PR_mono (PR_mul (PR_mul_const (PR_const_mul _ hm) _) h21) (by omega)
    · exact PR_mono (PR_mul h12 hl) (by omega)
    · exact PR_mono (PR_const_mul _ h4) (by omega)
  · show PR (fun s : ℝ => t12 P D (s : ℂ)) (P.k + 1)
    unfold t12
    exact PR_add (PR_mono (PR_mul (PR_const_mul _ hx) hm) (by omega)) (PR_mono h12 (by omega))
  · show PR (fun s : ℝ => t21 P D (s : ℂ)) (P.k + 1)
    unfold t21
    exact PR_add (PR_mono (PR_mul (PR_const_mul _ hx) hl) (by omega)) (PR_mono h21 (by omega))
  · show PR (fun s : ℝ => t22 P D (s : ℂ)) (P.k + 1)
    unfold t22
    exact PR_mono (PR_const_mul _ hx) (by omega)
end Formalism.FourierDecayAlt.P.MAx3.I1
