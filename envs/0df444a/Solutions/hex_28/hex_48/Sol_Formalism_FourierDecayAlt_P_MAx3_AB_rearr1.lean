-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.rearr1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:46:09.459333+00:00
-- url     : https://prove2.me/submissions/ddc231bb-e035-4d35-8044-9643470bfbcb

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
import Theorems.hex_c4.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_pow
import Theorems.hex_0c.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_comm_fnP
import Theorems.hex_df.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_kap_SB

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
theorem _root_.solution (N : ℕ) (κ : M.Ty P → ℂ) {β : A P (DQ P)} (hβ : β ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L) (F : A P (DQ P))
    (hF : IsFnP F) (Hp : A P (DQ P)) :
    F * ((L.ζ * L.ζb * L.GGi) ^ (N + 1) * kap P (DQ P) κ * (β * L.Dbi ^ (N + 1) * Hp)) =
      (kap P (DQ P) κ * β) * (F * ((L.ζ * L.ζb * L.GGi) ^ (N + 1) * L.Dbi ^ (N + 1))) * Hp := by
  obtain ⟨hD, hDi, hDb, hDbi, hG, hW⟩ := fnPs hTTp hL hLaw
  have hkβ : kap P (DQ P) κ * β ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L := Submonoid.mul_mem _ (kap_SB hTTp hL hLaw κ) hβ
  have c1 : (L.ζ * L.ζb * L.GGi) ^ (N + 1) * (kap P (DQ P) κ * β) = (kap P (DQ P) κ * β) * (L.ζ * L.ζb * L.GGi) ^ (N + 1) :=
    (SB_comm_fnP hL hLaw hkβ (isFnP_pow hW (N + 1))).symm
  have c2 : F * (kap P (DQ P) κ * β) = (kap P (DQ P) κ * β) * F := (SB_comm_fnP hL hLaw hkβ hF).symm
  calc F * ((L.ζ * L.ζb * L.GGi) ^ (N + 1) * kap P (DQ P) κ * (β * L.Dbi ^ (N + 1) * Hp))
      = F * ((L.ζ * L.ζb * L.GGi) ^ (N + 1) * (kap P (DQ P) κ * β)) * L.Dbi ^ (N + 1) * Hp := by simp only [mul_assoc]
    _ = (F * (kap P (DQ P) κ * β)) * (L.ζ * L.ζb * L.GGi) ^ (N + 1) * L.Dbi ^ (N + 1) * Hp := by
        rw [c1]; simp only [mul_assoc]
    _ = _ := by rw [c2]; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.AB
