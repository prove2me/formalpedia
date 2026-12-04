-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Q.star_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:23:35.694412+00:00
-- url     : https://prove2.me/submissions/6927ce0d-5b67-42a5-b8e1-0a13fd6f0a8c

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
import Theorems.hex_68.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memF
import Theorems.hex_ad.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDr
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_53.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memF
import Theorems.hex_a8.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDr
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_d2.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem__d94a43a2c343
import Theorems.hex_38.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memGG
import Theorems.hex_c2.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_H_star_Drb
import Theorems.hex_18.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_comm_Tvprod
import Theorems.hex_31.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_star_all
import Theorems.hex_18.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_star_Ar
import Theorems.hex_d0.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_star_Br
import Theorems.hex_3c.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_raising_constant_commute_sites
import Theorems.hex_0d.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_raising_constant_gamma_shift
import Theorems.hex_5b.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_star_lowering_constant
import Theorems.hex_fe.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_lowering_constant
import Theorems.hex_d1.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lowering_constant
import Theorems.hex_26.hex_69.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Dr
import Theorems.hex_9f.hex_78.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_prod
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Q
theorem _root_.solution (y : ℂ) : star (L.R0 y) = L.R0v (starRingEnd ℂ y) := by
  obtain ⟨-, -, -, -, -, -, -, hg, -, -, -⟩ := star_all hL hLaw
  set Y := starRingEnd ℂ y
  unfold LevelData.R0 LevelData.R0v
  rw [star_mul, star_mul, star_add, star_mul, star_Ar hL hLaw, star_Br hL hLaw, star_lowering_constant hL hLaw, hg,
    star_Drb hL hLaw]

  have ha : L.Avr Y * L.m0 (Y + 1) = L.m0 (Y + 1) * L.Avr Y := by
    obtain ⟨h1, h2, h3⟩ := raising_constant_commute_sites L (Y + 1)
    exact ((comm_Tvprod L (L.m0 (Y + 1)) h1 h2 h3 Y).1).symm
  have hGA : L.GG * L.Avr Y = L.Avr Y * L.GG ∧ L.GG * L.Bvr Y = L.Bvr Y * L.GG :=
    comm_Tvprod L L.GG (fun l => (L.pb_GG l).symm) (fun l => fc L (m_GG L) (m_cb L l)) (fun l => fc L (m_GG L) (m_cbi L l)) Y
  have hDA : L.Dr * L.Avr Y = L.Avr Y * L.Dr ∧ L.Dr * L.Bvr Y = L.Bvr Y * L.Dr :=
    comm_Tvprod L L.Dr (fun l => (comm_prod L.c (L.pb l) (fun m => L.pb_c l m)).symm)
      (fun l => cl_comm L (memDr L) (memF L (m_cb L l))) (fun l => cl_comm L (memDr L) (memF L (m_cbi L l))) Y
  have hDm : L.Dr * L.m0 Y = L.m0 Y * L.Dr := by
    unfold LevelData.m0
    have h1 : L.nabs * L.Dr = L.Dr * L.nabs := comm_Dr L (fun l => L.nabs_c l)
    have h2 : L.Dr * (L.ζ * L.GGi) = L.ζ * L.GGi * L.Dr :=
      cl_comm L (memDr L) (Subring.mul_mem _ (memζ L) (memF L (m_GGi L)))
    rw [mul_sub, sub_mul, mul_neg, neg_mul, h1, ← mul_assoc, ← Algebra.commutes, mul_assoc, h2]
    simp only [mul_assoc]
  have hD1 : L.Dr * (L.m0 Y * L.Avr Y + L.Bvr Y) = (L.m0 Y * L.Avr Y + L.Bvr Y) * L.Dr := by
    rw [mul_add, add_mul, ← mul_assoc, hDm, mul_assoc, hDA.1, hDA.2, mul_assoc]
  have hDG : L.Dr * L.GG = L.GG * L.Dr := cl_comm L (memDr L) (memGG L)
  calc (L.Avr Y * L.m0 (Y + 1) + L.Bvr Y) * (L.GG * L.Dr)
      = (L.m0 (Y + 1) * (L.Avr Y * L.GG) + L.Bvr Y * L.GG) * L.Dr := by
        rw [ha]; simp only [add_mul, mul_assoc]
    _ = (L.m0 (Y + 1) * L.GG * L.Avr Y + L.GG * L.Bvr Y) * L.Dr := by
        rw [← hGA.1, ← hGA.2, mul_assoc]
    _ = L.GG * (L.m0 Y * L.Avr Y + L.Bvr Y) * L.Dr := by
        rw [raising_constant_gamma_shift]; simp only [mul_add, mul_assoc]
    _ = L.Dr * L.GG * (L.m0 Y * L.Avr Y + L.Bvr Y) := by
        rw [mul_assoc, ← hD1, ← mul_assoc, ← hDG]
end Formalism.FourierDecayAlt.P.MAx3.Q
