-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.fst_leib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:20.717185+00:00
-- url     : https://prove2.me/submissions/dec886c9-bd1e-4340-a1a0-bca6a141fff3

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
import Theorems.hex_ee.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx3_G_pfst_mul
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_op_sum_apply
import Theorems.hex_ec.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_G_op_mul_apply
import Theorems.hex_d5.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gpow_mul_neg
import Theorems.hex_8d.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx3_L_Phiq_rpow
import Theorems.hex_53.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_L_isJ_unique
import Theorems.hex_14.hex_02.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_L_pfst_smul__285e5021c4da
import Theorems.hex_89.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx3_L_multiplierPair_fst
import Theorems.hex_35.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx3_L_isJ_const_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_f1.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_isJ_sum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution (x : (DQ P).Pr) (c : ℕ → (DQ P).Pr) (d : ℕ) (σ : ℝ) (hx1 : x.1 ∈ okSub P)
    (hconj : ∀ s : ℝ, (DQ P).fnP (G.Gpow P (-s)) (G.Gpow P (-s)) * x * (DQ P).fnP (G.Gpow P s) (G.Gpow P s) =
      ∑ k ∈ Finset.range (d + 1), (((σ * s : ℝ) : ℂ) ^ k) • c k)
    (φ : ℝ → ℝ) (hφ : LE.SmoothLog φ) (f : SmQ P.r P.TT) :
    x.1 (Phi P φ 0 * f) = ∑ p ∈ Finset.range (d + 1), Phi P φ p * (((σ : ℂ) ^ p) • asS P ((c p).1 f)) := by
  have hGG : ∀ s, G.Gpow P s * G.Gpow P (-s) = 1 := G.Gpow_mul_neg P
  refine isJ_unique P (F := fun ψ => x.1 (Phi P ψ 0 * f))
    (F' := fun ψ => ∑ p ∈ Finset.range (d + 1), Phi P ψ p * (((σ : ℂ) ^ p) • asS P ((c p).1 f)))
    (hx1 _ (isJ_const_mul P 0 f)) (isJ_sum P _ _ fun p _ => isJ_const_mul P p _) (fun s => ?_) φ hφ
  have h1 : G.Gpow P (-s) * asS P (x.1 (G.Gpow P s * f)) =
      ∑ k ∈ Finset.range (d + 1), (((σ * s : ℝ) : ℂ) ^ k) • asS P ((c k).1 f) := by
    have := congrArg (fun y : (DQ P).Pr => asS P (y.1 f)) (hconj s)
    simp only [asS, G.pfst_mul, multiplierPair_fst, G.pfst_sum, pfst_smul', G.op_mul_apply, G.op_sum_apply] at this
    exact this
  show asS P (x.1 (G.Gpow P s * f)) = _
  rw [show asS P (x.1 (G.Gpow P s * f)) = G.Gpow P s * (G.Gpow P (-s) * asS P (x.1 (G.Gpow P s * f))) by
    rw [← mul_assoc, hGG, one_mul], h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Phiq_rpow]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1; push_cast; ring
end Formalism.FourierDecayAlt.P.MAx3.L
