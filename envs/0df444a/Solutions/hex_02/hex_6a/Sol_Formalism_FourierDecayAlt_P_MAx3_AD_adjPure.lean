-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.adjPure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:45:20.288592+00:00
-- url     : https://prove2.me/submissions/9a7baa94-34e7-4dbc-aec0-cd1ec146bb27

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
import Theorems.hex_ba.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_zero
import Theorems.hex_24.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_add
import Theorems.hex_d7.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_smul_mat
import Theorems.hex_29.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_actA_zero
import Theorems.hex_9e.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_star_hat
import Theorems.hex_7e.hex_d8.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_hatPast
import Theorems.hex_aa.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_jadj_bridge
import Theorems.hex_33.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_add_left
import Theorems.hex_06.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_smul_left
import Theorems.hex_9d.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_zero_left
import Theorems.hex_b8.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_int_Z
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_fc.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_one
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) (hA : JAdj P L j m) :
    ∀ (W : List (A P (DQ P))), (∀ a ∈ W, a ∈ hatSet P L) → ∀ (k : ℕ), k + W.length ≤ m →
      ∀ z ∈ Z P L k, ipA P (actA P z j) (actA P W.prod j) = ipA P (actA P (star W.prod * z) j) j
  | [], _, k, _, z, _ => by
    simp only [List.prod_nil, star_one, one_mul]
    rw [MAx2.R2.act_one]
  | X :: W', hW, k, hk, z, hz => by
    have hX : X ∈ hatSet P L := hW X (by simp)
    have hW' : ∀ a ∈ W', a ∈ hatSet P L := fun a ha => hW a (by simp [ha])
    have hk' : k + 1 + W'.length ≤ m := by simp at hk; omega
    have hsX : star X ∈ hatSet P L := star_hat hL hLaw hX

    have stepA : ipA P (actA P z j) (actA P (X * W'.prod) j) = ipA P (actA P (star X * z) j) (actA P W'.prod j) := by
      have hXW : ∀ a ∈ X :: W', a ∈ hatSet P L := hW
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨φ, b, v, hφ, hb, hv, hlen, rfl⟩ := hx
        have := jadj_bridge hA hφ hb hsX (v := v) (w := W') (by omega) hv hW'
        rw [star_star] at this
        exact this.symm
      | zero => rw [F.actA_zero, mul_zero, F.actA_zero, ipA_zero_left, ipA_zero_left]
      | add x y hx hy h1 h2 =>
        rw [F.actA_add, mul_add, F.actA_add,
          ipA_add_left (fun π => by
            have := int_Z hTTp hL hLaw hD (by omega) hx hXW (by simp; omega) π; simpa using this)
            (fun π => by
              have := int_Z hTTp hL hLaw hD (by omega) hy hXW (by simp; omega) π; simpa using this),
          ipA_add_left (int_Z hTTp hL hLaw hD (by omega) (hatPast hTTp.le hL hLaw hsX hx) hW' (by omega))
            (int_Z hTTp hL hLaw hD (by omega) (hatPast hTTp.le hL hLaw hsX hy) hW' (by omega)), h1, h2]
      | smul c x hx h1 =>
        rw [F.actA_smul_mat, mul_smul_comm, F.actA_smul_mat, ipA_smul_left, ipA_smul_left, h1]
    have hz' : star X * z ∈ Z P L (k + 1) := hatPast hTTp.le hL hLaw hsX hz
    rw [List.prod_cons, stepA, solution hD hA W' hW' (k + 1) hk' (star X * z) hz', star_mul, mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.AD
