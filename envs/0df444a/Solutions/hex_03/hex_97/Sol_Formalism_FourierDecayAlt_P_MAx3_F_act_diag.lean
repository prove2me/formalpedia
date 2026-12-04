-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.act_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:41:14.285393+00:00
-- url     : https://prove2.me/submissions/8525100e-ec86-4935-a321-664e08fe07eb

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
import Theorems.hex_e2.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_F_act_sc
import Theorems.hex_9a.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_F_act_kap
import Theorems.hex_a5.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_F_zw_pow_apply
import Theorems.hex_84.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_F_diag_vec
import Theorems.hex_a9.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_sc
import Theorems.hex_cd.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_kap
import Theorems.hex_d9.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_sc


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
set_option maxHeartbeats 2000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hTT : 0 ≤ P.TT) (n : ℕ) {N : ℕ} (cc : Ix (Fin N) → M.Ty P → ℂ) (Nx : SlopeTestRemainingChoices (Fin N) (A P (DQ P)))
    (g : Ix (Fin N) → A P (DQ P)) (j : M.Ty P → SmQ P.r P.TT) (e : Ix (Fin N)) (π : M.Ty P) (q : Qp P.r P.TT) :
    evQ P (actA P (∑ e1, (Matrix.diagonal (fun e => sc P (DQ P) (zw P ^ n) * kap P (DQ P) (cc e)) * Nx) e e1 * g e1) j π) q =
      ((Wq P q : ℝ) : ℂ) ^ n * cc e π * evQ P (actA P (∑ e1, Nx e e1 * g e1) j π) q := by
  rw [diag_vec, mul_assoc, act_sc, act_kap]
  rw [zw_pow_apply P hTT]
  show _ * (cc e π * _) = _
  rw [← mul_assoc]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.F
