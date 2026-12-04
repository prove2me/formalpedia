-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.hatv_Gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:13:38.350972+00:00
-- url     : https://prove2.me/submissions/741424cf-31eb-44c7-a199-d4cc237f09da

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
import Theorems.hex_ac.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gs_mul_neg
import Theorems.hex_54.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_L_conj_hatv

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {X : A P (DQ P)} (hX : X ∈ minusHats L) : ∃ X', X' ∈ minusHats L ∧ X * G.Gs P (-1) = G.Gs P (-1) * X' := by
  rcases hX with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨L.Ahatv (y + 1), Or.inl ⟨_, rfl⟩, ?_⟩
    have h := (Formalism.FourierDecayAlt.P.MAx3.L.conj_hatv hTTp.le hL (-1) y).1
    rw [neg_neg] at h
    have e : y - ((-1 : ℝ) : ℂ) = y + 1 := by push_cast; ring
    rw [e] at h
    rw [← h, ← mul_assoc, ← mul_assoc, show G.Gs P (-1) * G.Gs P 1 = 1 by simpa using G.Gs_mul_neg P (-1), one_mul]
  · refine ⟨L.R0v (y + 1), Or.inr ⟨_, rfl⟩, ?_⟩
    have h := (Formalism.FourierDecayAlt.P.MAx3.L.conj_hatv hTTp.le hL (-1) y).2
    rw [neg_neg] at h
    have e : y - ((-1 : ℝ) : ℂ) = y + 1 := by push_cast; ring
    rw [e] at h
    rw [← h, ← mul_assoc, ← mul_assoc, show G.Gs P (-1) * G.Gs P 1 = 1 by simpa using G.Gs_mul_neg P (-1), one_mul]
end Formalism.FourierDecayAlt.P.MAx3.AB
