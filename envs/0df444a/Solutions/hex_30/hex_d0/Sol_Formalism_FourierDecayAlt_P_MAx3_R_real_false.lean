-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.real_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:38.094723+00:00
-- url     : https://prove2.me/submissions/cf045fd3-fa82-4697-a7e4-8f3a035e35e9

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (W c0 qY qYs psY psYs sY sYs phY phYs : ℝ) (hW : 0 ≤ W) (hc0 : 0 < c0)
    (hqYs : 0 ≤ qYs) (hpsYs : 0 ≤ psYs) (hsY : 0 < sY) (hsYs : 0 < sYs) (hphY : 0 < phY) (hphYs : 0 < phYs)
    (hqY : 0 ≤ qY) (hpsY : 0 ≤ psY)
    (hq : qY ≤ Real.exp 6 * qYs) (hps : psY ≤ Real.exp 1 * psYs) (hs : sYs ≤ Real.exp 3 * sY)
    (hph : phYs ≤ Real.exp 2 * phY) :
    W * (c0 * (qY * psY / (sY * phY))) ≤ Real.exp 12 * (W * (c0 * (qYs * psYs / (sYs * phYs)))) := by
  have he : Real.exp 12 = Real.exp 6 * Real.exp 1 * Real.exp 3 * Real.exp 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have key : qY * psY * (sYs * phYs) ≤ Real.exp 12 * (qYs * psYs) * (sY * phY) := by
    calc qY * psY * (sYs * phYs) ≤ (Real.exp 6 * qYs) * (Real.exp 1 * psYs) * ((Real.exp 3 * sY) * (Real.exp 2 * phY)) := by
          gcongr
      _ = Real.exp 12 * (qYs * psYs) * (sY * phY) := by rw [he]; ring
  have h2 : qY * psY / (sY * phY) ≤ Real.exp 12 * (qYs * psYs / (sYs * phYs)) := by
    rw [div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [key]
  calc W * (c0 * (qY * psY / (sY * phY))) ≤ W * (c0 * (Real.exp 12 * (qYs * psYs / (sYs * phYs)))) := by gcongr
    _ = Real.exp 12 * (W * (c0 * (qYs * psYs / (sYs * phYs)))) := by ring
end Formalism.FourierDecayAlt.P.MAx3.R
