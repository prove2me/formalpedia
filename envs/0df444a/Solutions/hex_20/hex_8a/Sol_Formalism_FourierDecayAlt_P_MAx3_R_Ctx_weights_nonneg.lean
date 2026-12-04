-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.weights_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:46:13.371152+00:00
-- url     : https://prove2.me/submissions/ed197d13-9d35-4ea4-b57f-a91ca8b9db15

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
import Theorems.hex_47.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_pos
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_b2.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_mem
import Theorems.hex_66.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_pos
import Theorems.hex_f9.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_pairwise
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sx_pos
import Theorems.hex_22.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_qp_pos
import Theorems.hex_4f.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_mid_I
import Theorems.hex_4c.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_true_real
import Theorems.hex_21.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_false_real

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (q : Qp P.r P.TT) (i : Iota P w.length) :
    0 ≤ dwW P l (Y :: w) q (true, i) ∧ 0 ≤ dwW P l (Y :: w) q (false, i) := by
  have hTT : 0 < P.TT := mul_pos h.hOK.T_pos h.hOK.T'_pos
  have hYI := h.mid_I Y h.hYm
  have hwI : ∀ p ∈ w, p ∈ Set.Icc α β := fun p hp => h.mid_I p (h.hwm p hp)
  set π := (ixOf P w.length i).2
  have hpos : ∀ b ∈ tl w, 0 < sx P l π b.pt.re ∧ 0 < sx P l π (b.pt.re + 1) ∧ 0 < qp P b.pt.re := fun b hb => by
    obtain ⟨p, hp, ep⟩ := tl_mem w hb
    rw [ep, Complex.ofReal_re]
    exact ⟨(h.sx_pos π p (hwI p hp)).1, (h.sx_pos π p (hwI p hp)).2, h.qp_pos p (hwI p hp)⟩
  have hfarY : ∀ b ∈ tl w, Lb ≤ Y - b.pt.re := fun b hb => by
    obtain ⟨p, hp, ep⟩ := tl_mem w hb; rw [ep, Complex.ofReal_re]; exact (h.hfar p hp).1
  have hW : 0 ≤ Wq P q ^ (w.length + 1) := pow_nonneg (MAx3.Wq_pos P hTT.le q).le _
  have hsx := h.sx_pos π Y hYI
  constructor
  · rw [dw_true_real]
    have h1 := csR_pos (sx P l π) (qp P) Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (true, i)).1
      (tl_pairwise w Lb h.hord) hpos
    have hph := phR_bounds Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (true, i)).1 Y hfarY
    exact mul_nonneg hW (mul_nonneg h1.le (mul_nonneg hsx.1.le (by linarith [hph.1])))
  · rw [dw_false_real]
    have h1 := csR_pos (sx P l π) (qp P) Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (false, i)).1
      (tl_pairwise w Lb h.hord) hpos
    have hps := psR_bounds Lb h.hL2.le (tl w) Y hfarY
    have hph := phR_bounds Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (false, i)).1 (Y + 1)
      (fun b hb => by have := hfarY b hb; linarith)
    exact mul_nonneg hW (mul_nonneg h1.le (div_nonneg (mul_nonneg (h.qp_pos Y hYI).le (by linarith [hps.1]))
      (mul_nonneg hsx.2.le (by linarith [hph.1]))))
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
