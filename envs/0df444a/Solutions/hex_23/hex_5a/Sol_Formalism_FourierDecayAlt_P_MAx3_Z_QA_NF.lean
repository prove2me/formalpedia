-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.QA_NF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:13:12.266176+00:00
-- url     : https://prove2.me/submissions/a88bc75a-872b-43b7-8fb8-f2032e034850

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
import Theorems.hex_a3.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_Ph
import Theorems.hex_c4.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_pow
import Theorems.hex_0c.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_comm_fnP
import Theorems.hex_ca.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_Ph_memZ
import Theorems.hex_5e.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_word_memZ
import Theorems.hex_8e.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_zero
import Theorems.hex_fc.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_add
import Theorems.hex_36.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_smul
import Theorems.hex_a2.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_gen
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
open ComplexConjugate
open Formalism.FourierDecayAlt.P.MAx2.Jet (Phi)
open Formalism.FourierDecayAlt.P.MAx3.I4 (SB)
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) (hA : JAdj P L j m) {a : A P (DQ P)} {N : ℕ} (hm : N + N ≤ m)
    (hsa : ∀ φ, admitted φ → Ph P φ * L.Di ^ N * a ∈ Z P L N) {χ : ℝ → ℝ} (hχ : admitted χ) {y : A P (DQ P)}
    (hy : y ∈ NFD L N) : QA L j a (y * Ph P χ) := by
  obtain ⟨-, -, -, hDbi, -⟩ := fnP_D hL
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, H, hb, hH, hl, rfl⟩ := hx
    have hz : H.prod * Ph P χ ∈ Z P L (0 + H.length) :=
      word_memZ hTTp hL hLaw H (fun h hh => Or.inl (Or.inl (hH h hh))) (Ph_memZ hχ)
    rw [zero_add, hl] at hz
    rw [mul_assoc]
    suffices key : ∀ z ∈ Z P L N, QA L j a (b * L.Dbi ^ N * z) from key _ hz
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨φ, b', v, hφ, hb', hv, hlen, rfl⟩ := hz
      have e : b * L.Dbi ^ N * (Ph P φ * b' * v.prod) = (b * b') * (L.Dbi ^ N * Ph P φ) * v.prod := by
        have c := SB_comm_fnP hL hLaw hb' (isFnP_mul (isFnP_pow hDbi N) (isFnP_Ph φ))
        calc b * L.Dbi ^ N * (Ph P φ * b' * v.prod) = b * ((L.Dbi ^ N * Ph P φ) * b') * v.prod := by
              simp only [mul_assoc]
          _ = b * (b' * (L.Dbi ^ N * Ph P φ)) * v.prod := by rw [c]
          _ = _ := by simp only [mul_assoc]
      rw [e]
      exact QA_gen hTTp hL hLaw hD hA hm hsa (Submonoid.mul_mem _ hb hb') hφ hv hlen
    | zero => rw [mul_zero]; exact QA_zero a
    | add u v _ _ hu hv => rw [mul_add]; exact QA_add hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact QA_smul c hu
  | zero => rw [zero_mul]; exact QA_zero a
  | add u v _ _ hu hv => rw [add_mul]; exact QA_add hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact QA_smul c hu
end Formalism.FourierDecayAlt.P.MAx3.Z
