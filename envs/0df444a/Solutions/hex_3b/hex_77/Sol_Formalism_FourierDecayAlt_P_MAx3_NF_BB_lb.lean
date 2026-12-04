-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.BB_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:47:01.954734+00:00
-- url     : https://prove2.me/submissions/99d77ce5-7f8a-4338-a7e8-b96a22bd88b6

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
import Theorems.hex_60.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_S_lb
import Theorems.hex_34.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_kap_letters
import Theorems.hex_e6.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_zbi_letters
import Theorems.hex_0c.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_SS_hyps
import Theorems.hex_39.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_BB_la
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (L : LevelData (A P (DQ P)) P.r)
variable {P L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hL
include hTT
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution {β : A P (DQ P)} (hβ : β ∈ BB P L) :
    ∃ β' ∈ BB P L, ∀ y : ℂ, lb L y * β = β * lb L y + β' * la L y := by
  induction hβ using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨0, Subalgebra.zero_mem _, fun y => by rw [zero_mul, add_zero]; exact (zbi_letters y).2⟩
    · exact ⟨0, Subalgebra.zero_mem _, fun y => by rw [zero_mul, add_zero]; exact (kap_letters hL f y).2⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := SS_hyps hTT hL i hi
      refine ⟨algebraMap ℂ (A P (DQ P)) L.TT * (L.ζbi * (L.ζ * L.ζbi * SS P (DQ P) i)), ?_,
        fun y => S_lb L _ h1 h2 h3 h4 h5 y⟩
      refine mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Algebra.subset_adjoin ?_) (Algebra.subset_adjoin ?_))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨i, hi, rfl⟩
  | algebraMap z =>
    exact ⟨0, Subalgebra.zero_mem _, fun y => by rw [zero_mul, add_zero]; exact (Algebra.commutes z _).symm⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨x', hx', ex⟩ := ihx
    obtain ⟨y', hy', ey⟩ := ihy
    exact ⟨x' + y', add_mem hx' hy', fun t => by rw [mul_add, ex, ey, add_mul, add_mul]; abel⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨x', hx', ex⟩ := ihx
    obtain ⟨y', hy', ey⟩ := ihy
    refine ⟨x * y' + x' * y, add_mem (mul_mem hx hy') (mul_mem hx' hy), fun t => ?_⟩
    rw [← mul_assoc, ex, add_mul, mul_assoc, ey, mul_assoc x', BB_la hTT hL hy t]
    simp only [mul_add, add_mul, mul_assoc]
    abel
end Formalism.FourierDecayAlt.P.MAx3.NF
