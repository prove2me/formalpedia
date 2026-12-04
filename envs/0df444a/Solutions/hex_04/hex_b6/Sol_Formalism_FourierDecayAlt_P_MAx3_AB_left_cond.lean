-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.left_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:31.545348+00:00
-- url     : https://prove2.me/submissions/74d1bd66-1543-43fa-8a02-3d3c12842dd6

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
import Theorems.hex_15.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_Gspow_memZ
import Theorems.hex_5d.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_more
import Theorems.hex_be.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_star_Gs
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
theorem _root_.solution {N n k m : ℕ} (hγ : L.Di ^ k * L.Db ^ n * L.Dbi ^ N ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L) {ψ : ℝ → ℝ}
    (hψ : admitted ψ) {x : A P (DQ P)} (hx : x ∈ NFD L N) :
    star (L.D ^ n * L.Dbi ^ k * G.Gs P (-1) ^ m) * (Ph P ψ * x) ∈ Z P L N := by
  obtain ⟨-, -, -, h4, h5, -⟩ := star_more hL hLaw
  obtain ⟨hD, hDi, hDb, hDbi, -⟩ := fnP_D hL
  have hst : star (L.D ^ n * L.Dbi ^ k * G.Gs P (-1) ^ m) = G.Gs P (-1) ^ m * (L.Di ^ k * L.Db ^ n) := by
    rw [star_mul, star_mul, star_pow, star_pow, star_pow, star_Gs hTTp hL hLaw, h4, h5]
  rw [hst]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, H, hβ, hH, hl, rfl⟩ := hy
    have hG : IsFnP (L.Di ^ k * L.Db ^ n) := isFnP_mul (isFnP_pow hDi k) (isFnP_pow hDb n)
    have e : G.Gs P (-1) ^ m * (L.Di ^ k * L.Db ^ n) * (Ph P ψ * (β * L.Dbi ^ N * H.prod)) =
        G.Gs P (-1) ^ m * (Ph P ψ * (β * (L.Di ^ k * L.Db ^ n * L.Dbi ^ N)) * H.prod) := by
      have c1 : L.Di ^ k * L.Db ^ n * Ph P ψ = Ph P ψ * (L.Di ^ k * L.Db ^ n) := isFnP_comm hG (isFnP_Ph ψ)
      have c2 : L.Di ^ k * L.Db ^ n * β = β * (L.Di ^ k * L.Db ^ n) := (SB_comm_fnP hL hLaw hβ hG).symm
      calc G.Gs P (-1) ^ m * (L.Di ^ k * L.Db ^ n) * (Ph P ψ * (β * L.Dbi ^ N * H.prod))
          = G.Gs P (-1) ^ m * ((L.Di ^ k * L.Db ^ n * Ph P ψ) * β * L.Dbi ^ N * H.prod) := by simp only [mul_assoc]
        _ = G.Gs P (-1) ^ m * (Ph P ψ * ((L.Di ^ k * L.Db ^ n) * β) * L.Dbi ^ N * H.prod) := by
            rw [c1]; simp only [mul_assoc]
        _ = _ := by rw [c2]; simp only [mul_assoc]
    rw [e]
    refine Gspow_memZ hTTp hL hLaw m (Submodule.subset_span ⟨ψ, _, H, hψ, Submonoid.mul_mem _ hβ hγ,
      fun h hh => Or.inl (Or.inl (hH h hh)), hl.le, rfl⟩)
  | zero => simp
  | add a b _ _ h1 h2 => rw [mul_add, mul_add]; exact Submodule.add_mem _ h1 h2
  | smul c a _ h1 => rw [mul_smul_comm, mul_smul_comm]; exact Submodule.smul_mem _ c h1
end Formalism.FourierDecayAlt.P.MAx3.AB
