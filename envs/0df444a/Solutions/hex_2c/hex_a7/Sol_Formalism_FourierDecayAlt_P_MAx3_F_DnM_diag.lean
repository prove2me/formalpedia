-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.DnM_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:10:38.313152+00:00
-- url     : https://prove2.me/submissions/cdd21551-4de9-4401-9653-644b74a72289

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
import Theorems.hex_a7.hex_b5.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cs_cons
import Theorems.hex_f8.hex_4b.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_F_sc_pow__41f5cfceb2fb
import Theorems.hex_31.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_F_io_pow__0477a1c2034c
import Theorems.hex_1a.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_F_wt_sc
import Theorems.hex_aa.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_F_io_diag
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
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
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hL : IsModelLevel P (DQ P) L) (Y : ℝ) (w : List ℝ)
    (hc : (ofWord L (startM P (DQ P) l) (wordP w)).c =
      Matrix.diagonal fun e => kap P (DQ P) fun π => cs (M.x0 P l π) (M.qC P) (wordP w) e)
    (hx : ∀ Y, (ofWord L (startM P (DQ P) l) (wordP w)).x Y =
      Matrix.diagonal fun e => kap P (DQ P) fun π => xs (M.x0 P l π) (wordP w) e Y)
    (hxi : ∀ Y, (ofWord L (startM P (DQ P) l) (wordP w)).xi Y =
      Matrix.diagonal fun e => kap P (DQ P) fun π => (xs (M.x0 P l π) (wordP w) e Y)⁻¹)
    (hq : (ofWord L (startM P (DQ P) l) (wordP w)).q = qw (M.qC P) (wordP w)) (b : Fin 2) :
    DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) b b =
      Matrix.diagonal fun e => sc P (DQ P) (zw P ^ (w.length + 1)) *
        kap P (DQ P) (fun π => cs (M.x0 P l π) (M.qC P) (wordP (Y :: w)) (sn e b)) := by
  unfold DnM d0
  rw [Matrix.diagonal_mul, wt_sc hL, io_pow', ← sc_pow' P, io_diag, hc, Matrix.diagonal_mul_diagonal]
  unfold Dg
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hq, hxi, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
    congr 1
    funext e
    rw [Pi.smul_apply, ← map_smul, mul_assoc, ← map_mul]
    congr 2
    funext π
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [cs_cons, if_pos rfl, div_eq_mul_inv]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hx, Matrix.diagonal_mul_diagonal]
    congr 1
    funext e
    rw [mul_assoc, ← map_mul]
    congr 2
    funext π
    simp only [Pi.mul_apply]
    rw [cs_cons, if_neg (by decide)]
end Formalism.FourierDecayAlt.P.MAx3.F
