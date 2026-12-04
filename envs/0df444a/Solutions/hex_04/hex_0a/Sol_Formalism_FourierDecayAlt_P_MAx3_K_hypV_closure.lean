-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.K.hypV_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:57:46.679433+00:00
-- url     : https://prove2.me/submissions/4f049e29-a2c0-40ff-b76e-c43458b3a8c1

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
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A} {Hs : Set A}
namespace Formalism.FourierDecayAlt.P.MAx3.K
theorem _root_.solution (T : Set A)
    (hA : ∀ b ∈ T, ∃ t : ℂ, ∀ Y, L.Ahatv Y * b = b * L.Ahatv (Y + t))
    (hR : ∀ b ∈ T, RaisingVariantCommutesModulo L (Submonoid.closure T) b)
    (hdrv : L.Dr * L.Dbi ∈ Submonoid.closure T) : HypV L (Submonoid.closure T) := by
  have P1 : ∀ b ∈ Submonoid.closure T, (∃ t : ℂ, ∀ Y, L.Ahatv Y * b = b * L.Ahatv (Y + t)) ∧
      RaisingVariantCommutesModulo L (Submonoid.closure T) b := by
    intro b hb
    induction hb using Submonoid.closure_induction with
    | mem x hx => exact ⟨hA x hx, hR x hx⟩
    | one => exact ⟨⟨0, fun Y => by simp⟩, fun Y => ⟨0, [], by simp, by simp⟩⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨⟨tx, htx⟩, rx⟩ := ihx
      obtain ⟨⟨ty, hty⟩, ry⟩ := ihy
      refine ⟨⟨tx + ty, fun Y => by rw [← mul_assoc, htx, mul_assoc, hty, mul_assoc, add_assoc]⟩, fun Y => ?_⟩
      obtain ⟨t1, ts1, hts1, e1⟩ := rx Y
      obtain ⟨t2, ts2, hts2, e2⟩ := ry (Y + t1)
      refine ⟨t1 + t2, (ts1.map fun z => (z.1, z.2.1 * y, z.2.2 + ty)) ++ (ts2.map fun z => (z.1, x * z.2.1, z.2.2)),
        ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
          exact Submonoid.mul_mem _ (hts1 z' hz') hy
        · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
          exact Submonoid.mul_mem _ hx (hts2 z' hz')
      · have s1 : (ts1.map fun z => z.1 • (z.2.1 * L.Ahatv z.2.2)).sum * y =
            ((ts1.map fun z => (z.1, z.2.1 * y, z.2.2 + ty)).map fun z => z.1 • (z.2.1 * L.Ahatv z.2.2)).sum := by
          rw [← List.sum_map_mul_right, List.map_map]
          congr 1
          refine List.map_congr_left fun z _ => ?_
          simp only [Function.comp_apply, smul_mul_assoc, mul_assoc, hty]
        have s2 : x * (ts2.map fun z => z.1 • (z.2.1 * L.Ahatv z.2.2)).sum =
            ((ts2.map fun z => (z.1, x * z.2.1, z.2.2)).map fun z => z.1 • (z.2.1 * L.Ahatv z.2.2)).sum := by
          rw [← List.sum_map_mul_left, List.map_map]
          congr 1
          refine List.map_congr_left fun z _ => ?_
          simp only [Function.comp_apply, mul_smul_comm, mul_assoc]
        calc L.R0v Y * (x * y) = (L.R0v Y * x) * y := by rw [mul_assoc]
          _ = x * (L.R0v (Y + t1) * y) + (ts1.map fun z => z.1 • (z.2.1 * L.Ahatv z.2.2)).sum * y := by
              rw [e1, add_mul, mul_assoc]
          _ = _ := by
              rw [e2, s1, mul_add, s2, List.map_append, List.sum_append, ← mul_assoc, add_assoc Y]
              abel
  exact ⟨fun b hb => (P1 b hb).1, fun b hb Y => (P1 b hb).2 Y, hdrv⟩
end Formalism.FourierDecayAlt.P.MAx3.K
