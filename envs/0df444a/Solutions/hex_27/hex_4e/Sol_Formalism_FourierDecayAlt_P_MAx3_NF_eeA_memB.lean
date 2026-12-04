-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.eeA_memB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:36:30.508306+00:00
-- url     : https://prove2.me/submissions/ba5e4646-1a0a-4772-81a5-0403ac177fd8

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
import Theorems.hex_08.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_sc_diag
import Theorems.hex_18.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_kap_comm_diag
import Theorems.hex_29.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_fns_sc
import Theorems.hex_4e.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_kap_memB
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sc_mul
import Theorems.hex_56.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_sc_mul
import Theorems.hex_9b.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_comm_diag
import Theorems.hex_c5.hex_4b.Thm_Formalism_FourierDecayAlt_P_Mx5_sc_mul
import Theorems.hex_eb.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx6_sc_mul
import Theorems.hex_32.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_diag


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
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
variable {S : Type} [Fintype S] [DecidableEq S]
variable {P L} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (Y : ℂ) : eeA P (DQ P) Y ∈ BB P L := by
  have hL' := hL
  obtain ⟨-, -, -, -, -, -, hz, -, -, hzbi, -⟩ := hL'
  unfold eeA
  rw [← hz, ← hzbi, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun j hj => ?_
  have hc : L.ζ * L.ζbi * (kap P (DQ P) fun π => (Y + (M.rho P π j : ℂ))⁻¹) =
      (kap P (DQ P) fun π => (Y + (M.rho P π j : ℂ))⁻¹) * (L.ζ * L.ζbi) := by
    obtain ⟨w1, e1⟩ := fns_sc hL L.ζ (by simp [LevelData.fns])
    obtain ⟨w2, e2⟩ := fns_sc hL L.ζbi (by simp [LevelData.fns])
    rw [e1, e2, G.sc_mul, G.sc_diag]
    exact kap_comm_diag P _ _
  rw [← mul_assoc, hc, mul_assoc]
  refine mul_mem (kap_memB P L _) (Algebra.subset_adjoin (Or.inr ⟨j, ?_, by simp only [mul_assoc]⟩))
  simpa using hj
end Formalism.FourierDecayAlt.P.MAx3.NF
