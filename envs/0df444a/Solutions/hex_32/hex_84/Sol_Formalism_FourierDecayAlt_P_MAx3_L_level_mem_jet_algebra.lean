-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.level_mem_jet_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:10:33.953544+00:00
-- url     : https://prove2.me/submissions/1ab534c0-cd31-4208-8b11-06335457bab7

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
import Theorems.hex_e5.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_L_generators_sub_jet
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_75.hex_5d.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_gens_sub
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_scalar_mem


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable (P : M.Par)
variable {P} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution : (∀ l, L.p l ∈ JetMatrixAlgebra P) ∧ (∀ l, L.pb l ∈ JetMatrixAlgebra P) ∧ (∀ l, L.c l ∈ JetMatrixAlgebra P) ∧ (∀ l, L.ci l ∈ JetMatrixAlgebra P) ∧
    (∀ l, L.cb l ∈ JetMatrixAlgebra P) ∧ (∀ l, L.cbi l ∈ JetMatrixAlgebra P) ∧ L.ζ ∈ JetMatrixAlgebra P ∧ L.ζi ∈ JetMatrixAlgebra P ∧ L.ζb ∈ JetMatrixAlgebra P ∧ L.ζbi ∈ JetMatrixAlgebra P ∧
    L.GG ∈ JetMatrixAlgebra P ∧ L.GGi ∈ JetMatrixAlgebra P ∧ L.nab ∈ JetMatrixAlgebra P ∧ L.nabs ∈ JetMatrixAlgebra P := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL
  have gm2 : ∀ a ∈ (DQ P).gens P.TT, a ∈ prSub P ⊓ prSub2 P := fun a ha => ⟨gens_sub P ha, generators_sub_jet P ha⟩
  have gm : ∀ a ∈ (DQ P).gens P.TT, sc P (DQ P) a ∈ JetMatrixAlgebra P := fun a ha => scalar_mem _ _ (gm2 a ha)
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; exact gm _ (by simp [DAlg.gens])
  · rw [hpb]; exact gm _ (by simp [DAlg.gens])
  · rw [hc]; exact gm _ (by simp [DAlg.gens])
  · rw [hci]; exact gm _ (by simp [DAlg.gens])
  · rw [hcb]; exact gm _ (by simp [DAlg.gens])
  · rw [hcbi]; exact gm _ (by simp [DAlg.gens])
  · rw [hz]; exact gm _ (by simp [DAlg.gens])
  · rw [hzi]; exact gm _ (by simp [DAlg.gens])
  · rw [hzb]; exact gm _ (by simp [DAlg.gens])
  · rw [hzbi]; exact gm _ (by simp [DAlg.gens])
  · rw [hg]; exact gm _ (by simp [DAlg.gens])
  · rw [hgi]; exact gm _ (by simp [DAlg.gens])
  · rw [hn]
    refine diag_mem _ _ fun π => add_mem (gm2 _ (by simp [DAlg.gens])) (Subalgebra.smul_mem _
      (mul_mem (gm2 _ (by simp [DAlg.gens])) (gm2 _ (by simp [DAlg.gens]))) _)
  · rw [hns]
    refine diag_mem _ _ fun π => add_mem (neg_mem (gm2 _ (by simp [DAlg.gens]))) (Subalgebra.smul_mem _
      (mul_mem (gm2 _ (by simp [DAlg.gens])) (gm2 _ (by simp [DAlg.gens]))) _)
end Formalism.FourierDecayAlt.P.MAx3.L
