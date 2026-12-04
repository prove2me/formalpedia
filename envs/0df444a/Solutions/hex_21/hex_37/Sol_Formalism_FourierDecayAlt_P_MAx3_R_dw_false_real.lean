-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.dw_false_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:08.69924+00:00
-- url     : https://prove2.me/submissions/1744c794-99e8-41b4-8b15-b47059eee1f2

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
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cs_real
import Theorems.hex_47.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xs_real
import Theorems.hex_42.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qw_real
import Theorems.hex_10.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_real
import Theorems.hex_9e.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_R_coordinate_real
import Theorems.hex_63.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qC_real
import Theorems.hex_f3.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_false
import Theorems.hex_6d.hex_9e.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ofReal_add_one
import Theorems.hex_59.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_R_cs_real
import Theorems.hex_60.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_coordinate_real
import Theorems.hex_e0.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_qC_real
import Theorems.hex_85.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx8_coordinate_real
import Theorems.hex_35.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx8_qC_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (l : ℕ) (w : List ℝ) (Y : ℝ) (q : Qp P.r P.TT) (i : Iota P w.length) :
    dwW P l (Y :: w) q (false, i) = Wq P q ^ (w.length + 1) *
      (csR (sx P l (ixOf P w.length i).2) (qp P) (tl w) (ixOf P (w.length + 1) (false, i)).1 *
        (qwR (qp P) (tl w) Y / xsR (sx P l (ixOf P w.length i).2) (tl w) (ixOf P (w.length + 1) (false, i)).1 (Y + 1))) := by
  rw [dw_false, cs_real _ _ _ _ (coordinate_real P l _) (qC_real P) _ (tl_real w), ofReal_add_one, qw_real _ _ (tl_real w),
    xs_real _ _ (tl_real w), coordinate_real, qC_real]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.R
