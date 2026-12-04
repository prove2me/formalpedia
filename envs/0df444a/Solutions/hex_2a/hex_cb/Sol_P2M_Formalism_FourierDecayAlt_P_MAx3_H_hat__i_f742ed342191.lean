-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_MAx3_H_hat__i_f742ed342191
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:57:29.210765+00:00
-- url     : https://prove2.me/submissions/11fab63a-4993-491f-a491-dcb268adb817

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
import Theorems.hex_a0.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_apply
import Theorems.hex_f0.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_alg
import Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
import Theorems.hex_ac.hex_9a.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_fix
import Theorems.hex_96.hex_3e.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_of_eq
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_c6.hex_62.Thm_Formalism_FourierDecayAlt_P_RuleGD_keyA
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534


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
theorem _root_.solution (Y : ℂ) : L.Ahat Y * L.ζi = L.ζi * L.Ahat Y ∧
    L.R0 Y * L.ζi = L.ζi * L.R0 Y + L.ζi * L.Drb * L.GG * L.ζi * L.Ar Y := by
  have hfx : ∀ x ∈ L.fns, cj L.ζi L.ζ L.ζi_ζ L.ζ_ζi x = x := fun x hx => cj_fix _ _ _ _ (fc L hx (m_ζi L))
  have hnab : cj L.ζi L.ζ L.ζi_ζ L.ζ_ζi L.nab = L.nab + algebraMap ℂ A 0 * (L.ζb * L.GGi) - L.ζi := by
    rw [cj_of_eq _ _ _ _ (a := -L.ζi) (by rw [L.nab_ζi, neg_mul]; abel), map_neg, hfx _ (m_ζi L), map_zero,
      zero_mul, add_zero, sub_eq_add_neg]
  obtain ⟨a1, a2⟩ := keyA L (cj L.ζi L.ζ L.ζi_ζ L.ζ_ζi) 0 L.ζi (cj_alg _ _ _ _)
    (fun l => by rw [map_zero, add_zero]; exact cj_fix _ _ _ _ (L.p_ζi l))
    (fun l => hfx _ (m_c L l)) (fun l => hfx _ (m_ci L l)) (fun l => hfx _ (m_cb L l))
    (hfx _ (m_GG L)) (hfx _ (m_ζb L)) (hfx _ (m_GGi L)) hnab Y
  rw [add_zero, cj_apply] at a1 a2
  constructor
  · calc L.Ahat Y * L.ζi = L.ζi * (L.ζ * L.Ahat Y * L.ζi) := by
          rw [← mul_assoc, ← mul_assoc, L.ζi_ζ, one_mul]
      _ = L.ζi * L.Ahat Y := by rw [a1]
  · calc L.R0 Y * L.ζi = L.ζi * (L.ζ * L.R0 Y * L.ζi) := by
          rw [← mul_assoc, ← mul_assoc, L.ζi_ζ, one_mul]
      _ = _ := by rw [a2, mul_add]; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.H
