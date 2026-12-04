-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.ee_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:37.239593+00:00
-- url     : https://prove2.me/submissions/4a13c889-12fd-4d91-a2ca-d0d58bfa9d12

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
import Theorems.hex_e2.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_frame_memB
import Theorems.hex_2e.hex_1d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4__bi_BA_9427cacea00a
import Theorems.hex_10.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_io_B
import Theorems.hex_e8.hex_f4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_frame_memB
import Theorems.hex_ae.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_const
import Theorems.hex_52.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_add
import Theorems.hex_73.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_smul
import Theorems.hex_76.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_lmul
import Theorems.hex_1c.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_rmul
import Theorems.hex_5c.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_neg
import Theorems.hex_26.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_ins
import Theorems.hex_07.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_mono
import Theorems.hex_d0.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_eeA_rep
import Theorems.hex_cd.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_sub
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {S : Type} [Fintype S] [DecidableEq S]
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (l : ℕ) : ∀ v : List (Letter ℂ S), (∀ a ∈ v, a.plus = true) →
    Rep L (Gw P v) (fun Y => (ofWord L (startM P (DQ P) l) v).ee Y)
  | [], _ => rep_mono (fun Y hY => hY.1) (eeA_rep hL hLaw)
  | a :: v, h => by
    have ih := rep_mono (fun Y (hY : Y ∈ Gw P (a :: v)) => (⟨hY.1, fun b hb => hY.2 b (List.mem_cons_of_mem _ hb)⟩ :
      Y ∈ Gw P v)) (solution l v fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨he, hx, hxi⟩ := frame_memB hL hLaw l v
    have hpl : a.plus = true := h a List.mem_cons_self
    have hcont : ∀ Y ∈ Gw P (a :: v), ContinuousAt (fun Y : ℂ => (Y - a.pt)⁻¹) Y := fun Y hY =>
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 (hY.2 a List.mem_cons_self))
    have htz : (tz L : SlopeTestRemainingChoices S (A P (DQ P))) ∈ UB L S := io_B hL hLaw (Subalgebra.smul_mem _ (ζbi_BA hL hLaw) _)
    simp only [ofWord, hpl, if_true]
    show Rep L (Gw P (a :: v)) (fun Y => ins a.intersection_update_fsHerm_neg_one !![(ofWord L (startM P (DQ P) l) v).ee Y -
      (ofWord L (startM P (DQ P) l) v).DD Y a.pt + tz L, -((Y - a.pt)⁻¹ • 1); 0,
      (ofWord L (startM P (DQ P) l) v).xi a.pt * (ofWord L (startM P (DQ P) l) v).ee Y *
        (ofWord L (startM P (DQ P) l) v).x a.pt])
    refine rep_ins hL hLaw a.intersection_update_fsHerm_neg_one _ fun i j => ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one, FrameData.DD]
      exact rep_add (rep_sub ih (rep_smul _ hcont (rep_sub ih (rep_const (he a.pt))))) (rep_const htz)
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      exact rep_neg (rep_smul _ hcont (rep_const (Subalgebra.one_mem _)))
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      exact rep_const (Subalgebra.zero_mem _)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      exact rep_rmul _ (hx a.pt) (rep_lmul _ (hxi a.pt) ih)
end Formalism.FourierDecayAlt.P.MAx3.I4
