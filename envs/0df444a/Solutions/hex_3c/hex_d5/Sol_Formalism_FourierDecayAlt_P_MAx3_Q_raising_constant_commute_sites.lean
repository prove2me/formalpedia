-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Q.raising_constant_commute_sites
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:32.291319+00:00
-- url     : https://prove2.me/submissions/c07fee0a-267c-42d1-b01c-894e6967eac7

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
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_53.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memF
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_d2.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem__d94a43a2c343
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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.Q
theorem _root_.solution (Y : ℂ) : (∀ l, L.m0 Y * L.pb l = L.pb l * L.m0 Y) ∧ (∀ l, L.m0 Y * L.cb l = L.cb l * L.m0 Y) ∧
    (∀ l, L.m0 Y * L.cbi l = L.cbi l * L.m0 Y) := by
  have hz : ∀ l, L.ζ * L.GGi * L.pb l = L.pb l * (L.ζ * L.GGi) := fun l => by
    rw [mul_assoc, ← L.pb_GGi, ← mul_assoc, ← L.pb_ζ, mul_assoc]
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
  · unfold LevelData.m0
    rw [sub_mul, mul_sub, neg_mul, mul_neg, ← L.pb_nabs, mul_assoc, hz, ← mul_assoc, ← mul_assoc,
      Algebra.commutes]
    simp only [mul_assoc]
  · unfold LevelData.m0
    have h1 : L.ζ * L.GGi * L.cb l = L.cb l * (L.ζ * L.GGi) :=
      cl_comm L (Subring.mul_mem _ (memζ L) (memF L (m_GGi L))) (memF L (m_cb L l))
    rw [sub_mul, mul_sub, neg_mul, mul_neg, L.nabs_cb, mul_assoc, h1, ← mul_assoc, ← mul_assoc, Algebra.commutes]
    simp only [mul_assoc]
  · unfold LevelData.m0
    have h1 : L.ζ * L.GGi * L.cbi l = L.cbi l * (L.ζ * L.GGi) :=
      cl_comm L (Subring.mul_mem _ (memζ L) (memF L (m_GGi L))) (memF L (m_cbi L l))
    rw [sub_mul, mul_sub, neg_mul, mul_neg, L.nabs_cbi, mul_assoc, h1, ← mul_assoc, ← mul_assoc, Algebra.commutes]
    simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.Q
