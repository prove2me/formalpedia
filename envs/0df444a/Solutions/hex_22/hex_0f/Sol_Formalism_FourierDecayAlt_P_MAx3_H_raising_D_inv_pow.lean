-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.H.raising_D_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:14:45.458619+00:00
-- url     : https://prove2.me/submissions/2bac8b67-7917-4419-b150-5b8f452e202f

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
import Theorems.hex_77.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrb
import Theorems.hex_63.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDi
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_42.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrb
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_e1.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDi
import Theorems.hex_33.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx3_H_raising_mul_D_inv
import Theorems.hex_14.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx3_H_Ahat_Dipow
import Theorems.hex_ba.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memPow
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.H
theorem _root_.solution (i : ℕ) (Y : ℂ) : ∃ cs : List (ℂ × ℂ), L.R0 Y * L.Di ^ i =
    L.Di ^ i * (L.R0 (Y - i) + (cs.map fun x => x.1 • (L.Drb * L.Di * L.Ahat x.2)).sum) := by
  induction i generalizing Y with
  | zero => exact ⟨[], by simp⟩
  | succ i ih =>
    obtain ⟨cs, hcs⟩ := ih (Y - 1)
    refine ⟨cs ++ [(-L.TT, Y - 1 - i)], ?_⟩
    have hDD : L.Drb * L.Di * L.Di ^ i = L.Di ^ i * (L.Drb * L.Di) :=
      cl_comm L (Subring.mul_mem _ (memDrb L) (memDi L)) (memPow L (memDi L) i)
    have e : (Y - 1 - (i : ℂ)) = Y - ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    have hX : algebraMap ℂ A L.TT * (L.Drb * L.Di * L.Ahat (Y - 1)) * L.Di ^ i =
        L.Di ^ i * (L.TT • (L.Drb * L.Di * L.Ahat (Y - 1 - i))) := by
      rw [mul_assoc, mul_assoc (L.Drb * L.Di), Ahat_Dipow, ← mul_assoc (L.Drb * L.Di), hDD,
        Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, Algebra.commutes L.TT (L.Di ^ i)]
      simp only [mul_assoc]
    calc L.R0 Y * L.Di ^ (i + 1) = L.R0 Y * L.Di * L.Di ^ i := by rw [pow_succ', mul_assoc]
      _ = L.Di * (L.R0 (Y - 1) * L.Di ^ i - algebraMap ℂ A L.TT * (L.Drb * L.Di * L.Ahat (Y - 1)) * L.Di ^ i) := by
          rw [raising_mul_D_inv, mul_assoc, sub_mul]
      _ = L.Di ^ (i + 1) * (L.R0 (Y - ((i + 1 : ℕ) : ℂ)) +
            ((cs ++ [(-L.TT, Y - 1 - i)]).map fun x => x.1 • (L.Drb * L.Di * L.Ahat x.2)).sum) := by
          rw [hcs, hX, ← mul_sub, ← mul_assoc, ← pow_succ', e, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, neg_smul, ← sub_eq_add_neg, add_sub_assoc, ← e]
end Formalism.FourierDecayAlt.P.MAx3.H
