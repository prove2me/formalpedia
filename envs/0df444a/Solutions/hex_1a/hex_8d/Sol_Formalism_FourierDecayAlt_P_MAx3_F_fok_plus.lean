-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.fok_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:23:30.634622+00:00
-- url     : https://prove2.me/submissions/e6147c47-b4a1-4170-a59f-bba384a243a5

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
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_39.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_F_zi_mem
import Theorems.hex_25.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_F_zb_mem
import Theorems.hex_49.hex_db.Thm_Formalism_FourierDecayAlt_P_MAx3_F_zbi_mem
import Theorems.hex_e8.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_F_gg_mem
import Theorems.hex_ff.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ggi_mem
import Theorems.hex_ef.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_io_memCA
import Theorems.hex_ac.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ins_memCA
import Theorems.hex_2a.hex_40.Thm_Formalism_FourierDecayAlt_P_MAx3_F_matrix_two_mem_closure
import Theorems.hex_71.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mat_mul_memCA
import Theorems.hex_aa.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_F_smul_memCA
import Theorems.hex_0e.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx3_F_l_memCA
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_72.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_matrix_two_mem_sub
import Theorems.hex_67.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_mem_matSub
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_scalar_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
variable {P : M.Par} {D : DAlg P.r} {L : LevelData (A P D) P.r} {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {f : FrameData S (A P D)} (h : FOK (L := L) f) (a : S) (Ya : ℂ) : FOK (L := L) (f.plus L a Ya) where
  F := mul_mem (ins_memCA a _ (mat_mul_memCA
    (matrix_two_mem_closure (io_memCA (zi_mem P D L)) (zero_mem _) (zero_mem _) (io_memCA (zbi_mem P D L)))
    (matrix_two_mem_closure (one_mem _) (zero_mem _) (mul_mem (io_memCA (gg_mem P D L)) (l_memCA h Ya)) (io_memCA (gg_mem P D L)))))
    h.F
  Fi := mul_mem h.Fi (ins_memCA a _ (mat_mul_memCA
    (matrix_two_mem_closure (one_mem _) (zero_mem _) (neg_mem (l_memCA h Ya)) (io_memCA (ggi_mem P D L)))
    (matrix_two_mem_closure (io_memCA (z_mem P D L)) (zero_mem _) (zero_mem _) (io_memCA (zb_mem P D L)))))
  x Y := mul_mem (h.x Y) (ins_memCA a _ (matrix_two_mem_closure (smul_memCA _ (one_mem _)) (zero_mem _) (zero_mem _) (one_mem _)))
  xi Y := mul_mem (h.xi Y) (ins_memCA a _ (matrix_two_mem_closure (smul_memCA _ (one_mem _)) (zero_mem _) (zero_mem _) (one_mem _)))
  c := mul_mem h.c (ins_memCA a _ (matrix_two_mem_closure (smul_memCA _ (h.xi _)) (zero_mem _) (zero_mem _) (h.x _)))
  ci := mul_mem h.ci (ins_memCA a _ (matrix_two_mem_closure (smul_memCA _ (h.x _)) (zero_mem _) (zero_mem _) (h.xi _)))
  ee Y := by
    refine ins_memCA a _ (matrix_two_mem_closure ?_ (neg_mem (smul_memCA _ (one_mem _))) (zero_mem _)
      (mul_mem (mul_mem (h.xi _) (h.ee Y)) (h.x _)))
    unfold FrameData.DD tz
    exact add_mem (sub_mem (h.ee Y) (smul_memCA _ (sub_mem (h.ee Y) (h.ee Ya))))
      (io_memCA (Subalgebra.smul_mem _ (zbi_mem P D L) _))
end Formalism.FourierDecayAlt.P.MAx3.F
