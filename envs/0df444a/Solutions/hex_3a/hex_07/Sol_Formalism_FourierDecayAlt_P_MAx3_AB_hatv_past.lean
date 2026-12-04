-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.hatv_past
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:01.969287+00:00
-- url     : https://prove2.me/submissions/9367aa53-cd6f-4bbf-b63d-3216f24a0f05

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
import Theorems.hex_ad.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDr
import Theorems.hex_5b.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memD
import Theorems.hex_b6.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDbi
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_a8.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDr
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_94.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memD
import Theorems.hex_0f.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbi
import Theorems.hex_ba.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memPow
import Theorems.hex_f6.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_K_raising_variant_D_bar_inv_pow
import Theorems.hex_b7.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_raising_variant_D_pow
import Theorems.hex_35.hex_e9.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_Ahatv_DD
import Theorems.hex_ee.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_MS_gen
import Theorems.hex_b4.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_MS_sum
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum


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
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r) (S : Submonoid A)
variable {L S}
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution (hV : HypV L S) {X : A} (hX : X ∈ minusHats L) {β : A} (hβ : β ∈ S) (n k : ℕ) :
    X * (β * (L.D ^ n * L.Dbi ^ k)) ∈ MS L S n k := by
  have hc : ∀ z, z ∈ Subring.closure (FS L) → (L.D ^ n * L.Dbi ^ k) * z = z * (L.D ^ n * L.Dbi ^ k) := fun z hz =>
    cl_comm L (Subring.mul_mem _ (memPow L (memD L) n) (memPow L (memDbi L) k)) hz
  rcases hX with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨t, ht⟩ := hV.ahatv β hβ
    rw [← mul_assoc, ht, mul_assoc, Ahatv_DD, ← mul_assoc]
    exact MS_gen hβ (Or.inl ⟨_, rfl⟩) n k
  · obtain ⟨t, ts, hts, e⟩ := hV.r0v β hβ y
    obtain ⟨cs, hcs⟩ := raising_variant_D_bar_inv_pow L k (y + t)
    rw [← mul_assoc, e, add_mul]
    refine Submodule.add_mem _ ?_ ?_
    ·
      have e2 : β * L.R0v (y + t) * (L.D ^ n * L.Dbi ^ k) = β * (L.D ^ n * L.Dbi ^ k) * L.R0v (y + t + k) +
          (cs.map fun x => x.1 • ((β * (L.Dr * L.Dbi)) * (L.D ^ n * L.Dbi ^ k) * L.Ahatv x.2)).sum := by
        rw [mul_assoc β, ← mul_assoc (L.R0v _), raising_variant_D_pow, mul_assoc, hcs, mul_add, mul_add, mul_add]
        congr 1
        · simp only [mul_assoc]
        · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
          congr 1
          refine List.map_congr_left fun x _ => ?_
          simp only [mul_smul_comm]
          congr 1
          have h1 := hc (L.Dr * L.Dbi) (Subring.mul_mem _ (memDr L) (memDbi L))
          calc β * (L.D ^ n * (L.Dbi ^ k * (L.Dr * L.Dbi * L.Ahatv x.2)))
              = β * ((L.D ^ n * L.Dbi ^ k) * (L.Dr * L.Dbi) * L.Ahatv x.2) := by simp only [mul_assoc]
            _ = β * ((L.Dr * L.Dbi) * (L.D ^ n * L.Dbi ^ k) * L.Ahatv x.2) := by rw [h1]
            _ = _ := by simp only [mul_assoc]
      rw [e2]
      refine Submodule.add_mem _ (MS_gen hβ (Or.inr ⟨_, rfl⟩) n k) (MS_sum _ _ fun x _ => ?_)
      exact Submodule.smul_mem _ _ (MS_gen (S.mul_mem hβ hV.drv) (Or.inl ⟨_, rfl⟩) n k)
    ·
      rw [← List.sum_map_mul_right]
      refine MS_sum _ _ fun x hx => ?_
      simp only [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      rw [mul_assoc, Ahatv_DD, ← mul_assoc]
      exact MS_gen (hts x hx) (Or.inl ⟨_, rfl⟩) n k
end Formalism.FourierDecayAlt.P.MAx3.AB
