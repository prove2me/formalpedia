-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Q.Avr_Drb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:37.149226+00:00
-- url     : https://prove2.me/submissions/b066078d-db87-4698-858d-a1cfaaf3e225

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
import Theorems.hex_27.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drb_Drbi
import Theorems.hex_b3.hex_0c.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drbi_Drb
import Theorems.hex_f0.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_alg
import Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
import Theorems.hex_ac.hex_9a.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_fix
import Theorems.hex_96.hex_3e.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_of_eq
import Theorems.hex_72.hex_ad.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Drb
import Theorems.hex_7f.hex_5a.Thm_Formalism_FourierDecayAlt_P_RuleGD_fns_Drb
import Theorems.hex_4c.hex_8e.Thm_Formalism_FourierDecayAlt_P_RuleGD_keyV
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi
import Theorems.hex_8b.hex_f3.Thm_Formalism_FourierDecayAlt_P_RuleGD_pb_Drb
import Theorems.hex_d5.hex_3e.Thm_Formalism_FourierDecayAlt_P_RuleSS_pb_Drb
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a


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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.Q
theorem _root_.solution (Y : ℂ) : L.Avr Y * L.Drb = L.Drb * L.Avr (Y - 1) := by
  have hfx : ∀ x ∈ L.fns, cj L.Drb L.Drbi (Drb_Drbi L) (Drbi_Drb L) x = x :=
    fun x hx => cj_fix _ _ _ _ (fns_Drb L hx)
  obtain ⟨h1, -⟩ := keyV L (cj L.Drb L.Drbi (Drb_Drbi L) (Drbi_Drb L)) 1 (-(L.ζ * L.GGi)) (cj_alg _ _ _ _)
    (fun l => by rw [cj_of_eq _ _ _ _ (pb_Drb L l), map_one, map_one])
    (fun l => hfx _ (m_cb L l)) (fun l => hfx _ (m_cbi L l)) (fun l => hfx _ (m_c L l))
    (hfx _ (m_GG L)) (hfx _ (m_ζ L)) (hfx _ (m_GGi L))
    (by rw [cj_fix _ _ _ _ (comm_Drb L (fun l => L.nabs_cb l)), map_one, one_mul, sub_neg_eq_add, sub_add_cancel]) Y
  rw [cj_apply] at h1
  unfold LevelData.Ahatv at h1
  calc L.Avr Y * L.Drb = L.Drbi * (L.Drb * L.Avr Y) * L.Drb := by rw [← mul_assoc, Drbi_Drb, one_mul]
    _ = L.Drb * L.Avr (Y - 1) := by rw [← h1]
end Formalism.FourierDecayAlt.P.MAx3.Q
