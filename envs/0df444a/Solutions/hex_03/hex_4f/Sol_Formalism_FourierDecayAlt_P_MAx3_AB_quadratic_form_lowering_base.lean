-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.quadratic_form_lowering_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:20:45.709145+00:00
-- url     : https://prove2.me/submissions/03f0568e-1138-44dc-b7ac-5343ae177994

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
import Theorems.hex_0c.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_comm_fnP
import Theorems.hex_8e.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_zero
import Theorems.hex_fc.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_add
import Theorems.hex_36.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_smul
import Theorems.hex_13.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_D_power_identity_one
import Theorems.hex_c0.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_D_power_identity_four
import Theorems.hex_ce.hex_38.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_QA_LX
import Theorems.hex_df.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_kap_SB
import Theorems.hex_10.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_star_letA
import Theorems.hex_28.hex_48.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_rearr1
import Theorems.hex_3e.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_star_BA_span
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {m0 : ℕ} (hD : JDecay P L j m0) (hA : JAdj P L j m0) {N : ℕ} (hm0 : N + (N + 2) ≤ m0) {ψ : ℝ → ℝ}
    (hψ : admitted ψ) {x : A P (DQ P)} (hx : x ∈ NFD L N) (Y : ℝ) (κ : M.Ty P → ℂ) {E : A P (DQ P)}
    (hE : E ∈ Formalism.FourierDecayAlt.P.MAx3.I4.BA L) {y : A P (DQ P)} (hy : y ∈ NFD L (N + 1)) :
    QA L j (Ph P ψ * x) (star (E * (L.Di * L.Ahat (Y : ℂ))) * ((L.ζ * L.ζb * L.GGi) ^ (N + 1) * kap P (DQ P) κ * y)) := by
  obtain ⟨hD', hDi, hDb, hDbi, hG, hW⟩ := fnPs hTTp hL hLaw
  obtain ⟨hγ, -⟩ := D_power_identity_four hTTp hL hLaw N
  have hγ' : L.Di ^ 1 * L.Db ^ (N + 1) * L.Dbi ^ N ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L := by
    rw [pow_one, hγ]; exact Submonoid.subset_closure (Or.inl (Or.inl (Or.inl (by simp))))
  rw [star_mul, star_letA hTTp hL hLaw]
  have hsE := star_BA_span hTTp hL hLaw hE
  generalize star E = e at hsE
  clear hE
  induction hsE using Submodule.span_induction with
  | mem b hb =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, H, hβ, hH, hl, rfl⟩ := hy
      have e1 : L.Ahatv ((Y : ℂ) - 1) * L.Dbi * b * ((L.ζ * L.ζb * L.GGi) ^ (N + 1) * kap P (DQ P) κ *
          (β * L.Dbi ^ (N + 1) * H.prod)) = L.Ahatv ((Y : ℂ) - 1) *
          ((b * (kap P (DQ P) κ * β)) * (L.D ^ (N + 1) * L.Dbi ^ 1) * G.Gs P (-1) ^ (N + 1)) * H.prod := by
        have cb : L.Dbi * b = b * L.Dbi := (SB_comm_fnP hL hLaw hb hDbi).symm
        rw [mul_assoc (L.Ahatv _), cb, mul_assoc, mul_assoc, rearr1 hTTp hL hLaw N κ hβ L.Dbi hDbi,
          D_power_identity_one hTTp hL hLaw, pow_one]
        simp only [mul_assoc]
      rw [e1]
      exact QA_LX hTTp hL hLaw hD hA hm0 hγ' hψ hx (Or.inl ⟨_, rfl⟩)
        (Submonoid.mul_mem _ hb (Submonoid.mul_mem _ (kap_SB hTTp hL hLaw κ) hβ)) hH hl
    | zero => rw [mul_zero, mul_zero]; exact QA_zero _
    | add a c _ _ h1 h2 => rw [mul_add, mul_add]; exact QA_add h1 h2
    | smul c a _ h1 => rw [mul_smul_comm, mul_smul_comm]; exact QA_smul c h1
  | zero => rw [mul_zero, zero_mul]; exact QA_zero _
  | add a c _ _ h1 h2 => rw [mul_add, add_mul]; exact QA_add h1 h2
  | smul c a _ h1 => rw [mul_smul_comm, smul_mul_assoc]; exact QA_smul c h1
end Formalism.FourierDecayAlt.P.MAx3.AB
