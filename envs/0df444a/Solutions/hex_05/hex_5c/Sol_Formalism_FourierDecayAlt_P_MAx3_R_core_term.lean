-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.core_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:10:20.649117+00:00
-- url     : https://prove2.me/submissions/05e5ffe4-7244-4d3b-9ba9-9ed9d2825d17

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
import Theorems.hex_bc.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qp_split
import Theorems.hex_35.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Nrm_eq
import Theorems.hex_47.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xpoly_up
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (lc : ℕ) (πs πt : M.Ty P) (m : ℕ) (hm : m ∈ Icc 1 (P.k - 1))
    (hup : ∀ i ∈ Icc 1 (P.k - 1), M.rho P πt i = M.rho P πs i + if i = m then 1 else 0) (Y : ℝ)
    (hT : P.T * P.T' ≠ 0) (hq : qp P Y ≠ 0) (h0 : Y + M.rho P πs m ≠ 0) (h1 : Y + M.rho P πs m + 1 ≠ 0)
    (hNf : ∏ i ∈ Icc 1 P.k, (Y - (-(1 / 2) - P.u i)) ≠ 0) (hNg : ∏ i ∈ Icc 1 P.k, (Y - (-(1 / 2) - P.u' i)) ≠ 0)
    (hDf : ∏ j ∈ Icc 1 (P.k - 1), (Y - (-M.rho P πs j - 1)) ≠ 0) (hDg : ∏ j ∈ Icc 1 (P.k - 1), (Y - -M.rho P πs j) ≠ 0)
    (hA : 0 ≤ resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) m) :
    M.Nrm P m πs * sx P lc πt Y * sx P lc πs (Y + 1) / (qp P Y * (Y + M.rho P πs m + 1) ^ 4) ≤
      resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) m *
        |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) (-M.rho P πs m - 1)| /
        (|ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) Y| *
          |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) Y| *
          |Y - (-M.rho P πs m - 1)| ^ 3 * |Y - -M.rho P πs m|) := by
  set A := resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) m
  set G := ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) (-M.rho P πs m - 1)
  set Nf := ∏ i ∈ Icc 1 P.k, (Y - (-(1 / 2) - P.u i))
  set Ng := ∏ i ∈ Icc 1 P.k, (Y - (-(1 / 2) - P.u' i))
  set Df := ∏ j ∈ Icc 1 (P.k - 1), (Y - (-M.rho P πs j - 1))
  set Dg := ∏ j ∈ Icc 1 (P.k - 1), (Y - -M.rho P πs j)
  have hf : ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) Y = Nf / Df := rfl
  have hg : ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) Y = Ng / Dg := rfl
  have hxs1 : I.xpoly P.k (M.rho P πs) (Y + 1) = Df := prod_congr rfl fun j _ => by ring
  have hxs : I.xpoly P.k (M.rho P πs) Y = Dg := prod_congr rfl fun j _ => by ring
  have hqp : qp P Y = -(P.T * P.T') * (Nf * Ng) := by
    rw [qp_split]
    congr 1
    congr 1 <;> exact prod_congr rfl fun i _ => by ring
  have hup' := xpoly_up P.k (M.rho P πs) (M.rho P πt) m hm hup Y
  have hsx : sx P lc πt Y * sx P lc πs (Y + 1) = I.xpoly P.k (M.rho P πt) Y * Df := by
    unfold sx
    rw [hxs1]
    have : ((-1 : ℝ) ^ (P.k - lc)) * (-1) ^ (P.k - lc) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (I.xpoly P.k (M.rho P πt) Y * Df) * this
  have hN : M.Nrm P m πs = P.T * P.T' * A * G := Nrm_eq P πs m hm
  have key : M.Nrm P m πs * sx P lc πt Y * sx P lc πs (Y + 1) / (qp P Y * (Y + M.rho P πs m + 1) ^ 4) =
      -(A * G) / (Nf / Df * (Ng / Dg) * (Y - -M.rho P πs m) * (Y - (-M.rho P πs m - 1)) ^ 3) := by
    rw [mul_assoc (M.Nrm P m πs), hsx, hN, hqp]
    have e1 : Y - -M.rho P πs m = Y + M.rho P πs m := by ring
    have e2 : Y - (-M.rho P πs m - 1) = Y + M.rho P πs m + 1 := by ring
    rw [e1, e2]
    have hxt : I.xpoly P.k (M.rho P πt) Y = Dg * (Y + M.rho P πs m + 1) / (Y + M.rho P πs m) := by
      rw [eq_div_iff h0, ← hxs, hup']
    rw [hxt]
    have hT1 : P.T ≠ 0 := left_ne_zero_of_mul hT
    have hT2 : P.T' ≠ 0 := right_ne_zero_of_mul hT
    field_simp
  rw [key, ← hf, ← hg]
  calc -(A * G) / (ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) Y *
        ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) Y *
        (Y - -M.rho P πs m) * (Y - (-M.rho P πs m - 1)) ^ 3)
      ≤ |-(A * G) / (ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) Y *
        ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) Y *
        (Y - -M.rho P πs m) * (Y - (-M.rho P πs m - 1)) ^ 3)| := le_abs_self _
    _ = _ := by
        rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hA, abs_mul, abs_mul, abs_mul, abs_pow]
        ring
end Formalism.FourierDecayAlt.P.MAx3.R
