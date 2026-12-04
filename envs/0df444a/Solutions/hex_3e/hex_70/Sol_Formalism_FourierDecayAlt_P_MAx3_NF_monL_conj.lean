-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.monL_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:26:06.684049+00:00
-- url     : https://prove2.me/submissions/301cb7cb-f8d8-451e-b765-868a755d0838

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
import Theorems.hex_8c.hex_6e.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_mul
import Theorems.hex_cc.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_G_hat_Gs
import Theorems.hex_6a.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_G_D_comm
import Theorems.hex_33.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx3_G_io_mul
import Theorems.hex_f8.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_gamma_power
import Theorems.hex_22.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_gamma_power_left
import Theorems.hex_a3.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monL_mem
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_b4.hex_5f.Thm_Formalism_FourierDecayAlt_P_Fr3_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_b6.hex_42.Thm_Formalism_FourierDecayAlt_P_Wd6_io_mul
import Theorems.hex_74.hex_d5.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
variable {P l L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (u : Qp P.r P.TT → M.Ty P → ℂ) (hu : ∀ π, (fun q => u q π) ∈ smSub P.r P.TT) (s : ℝ) :
    ∀ (w : List ℝ) (t : ℝ) (q : Qp P.r P.TT) (k : Iota P w.length),
      monL P L (fun q π => ((Gq P q ^ s : ℝ) : ℂ) * u q π) t w q k =
        ((Gq P q ^ s : ℝ) : ℂ) * monL P L u (t + s) w q k
  | [], t, q, k => rfl
  | y :: w, t, q, bi => by
    have ih : monL P L (fun q π => ((Gq P q ^ s : ℝ) : ℂ) * u q π) t w =
        wordModuleApply P (io (G.Gs P s)) (monL P L u (t + s) w) := by
      funext q' k'
      rw [solution u hu s w t q' k', G.apply_matrix_gamma_power P s _ (monL_mem P L u hu (t + s) w) q' k']
    obtain ⟨b, i⟩ := bi
    obtain ⟨hDi, hDbi⟩ := G.D_comm hTT hL s
    have hc : ((y : ℂ) + t) + s = (y : ℂ) + ((t + s : ℝ) : ℂ) := by push_cast; ring
    show wordModuleApply P (io (if b then lb L ((y : ℂ) + t) else la L ((y : ℂ) + t))) _ q i =
      _ * wordModuleApply P (io (if b then lb L ((y : ℂ) + ((t + s : ℝ) : ℂ)) else la L ((y : ℂ) + ((t + s : ℝ) : ℂ)))) _ q i
    rw [ih, ← G.apply_matrix_mul, ← G.io_mul]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      have e : la L ((y : ℂ) + t) * G.Gs P s = G.Gs P s * la L ((y : ℂ) + ((t + s : ℝ) : ℂ)) := by
        unfold la
        rw [mul_assoc, (G.hat_Gs hTT hL s _).1, ← mul_assoc, hDi.eq, mul_assoc, hc]
      rw [e, G.io_mul, G.apply_matrix_gamma_power_left]
    · simp only [if_true]
      have e : lb L ((y : ℂ) + t) * G.Gs P s = G.Gs P s * lb L ((y : ℂ) + ((t + s : ℝ) : ℂ)) := by
        unfold lb
        rw [mul_assoc, (G.hat_Gs hTT hL s _).2, ← mul_assoc, hDbi.eq, mul_assoc, hc]
      rw [e, G.io_mul, G.apply_matrix_gamma_power_left]
end Formalism.FourierDecayAlt.P.MAx3.NF
