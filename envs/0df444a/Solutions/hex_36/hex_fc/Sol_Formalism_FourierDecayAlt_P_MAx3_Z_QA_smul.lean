-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.QA_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:15:30.925224+00:00
-- url     : https://prove2.me/submissions/b6873ab6-5ef3-428e-b038-5ee4b107c5e9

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
import Theorems.hex_d7.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_smul_mat
import Theorems.hex_06.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_smul_left
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_smul_right
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
open ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution {a w : A P (DQ P)} (c : ℂ) (h : QA L j a w) : QA L j a (c • w) := by
  obtain ⟨i1, k1, e1⟩ := h
  refine ⟨fun π => ?_, fun π => ?_, ?_⟩
  · rw [F.actA_smul_mat]; exact ((i1 π).const_mul (conj c)).congr (Filter.Eventually.of_forall fun q => by
      show _ = evQ P (actA P a j π) q * conj (c * evQ P (actA P w j π) q)
      rw [map_mul]; ring)
  · rw [star_smul, smul_mul_assoc, F.actA_smul_mat]
    exact ((k1 π).const_mul (star c)).congr (Filter.Eventually.of_forall fun q => by
      show _ = (star c * evQ P (actA P (star w * a) j π) q) * _
      ring)
  · rw [F.actA_smul_mat, ipA_smul_right, e1, star_smul, smul_mul_assoc, F.actA_smul_mat, ipA_smul_left]
    rfl
end Formalism.FourierDecayAlt.P.MAx3.Z
