-- Prove2me | solution 1 for GlobalTheory.MixWeight.sum_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:52.643913+00:00
-- url     : https://prove2.me/submissions/6fb3d365-7006-480e-a216-fd818aa648ac

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
import Definitions.hex_bc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualDirectionDerivativeMixedCoordinateBound
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLaws
import Definitions.hex_a0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsBis
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedThetaSeriesRapidDecay
import Theorems.hex_aa.hex_c5.Thm_GlobalTheory_MixWeight_norm_le_forms
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped Pointwise
open Formalism.IndefR.Datum
open GlobalTheory.Grid
noncomputable section
open GlobalTheory GlobalTheory.MixWeight
namespace GlobalTheory.MixWeight
theorem _root_.solution {m r : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (hG : IsUnit G.det) (ξ : ℂ) (hξ : ξ ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Matrix (Fin m) (Fin r) ℂ,
      ∑ k, ∑ j, ‖x k j‖ ≤ A * ∑ i : Fin m, ∑ j : Fin r, ∑ b : Bool,
        |2 * (ξ * (xᴴ * G * Matrix.single i j (if b then Complex.I else 1)).trace).re| := by
  have hg0 : 0 ≤ ∑ i, ∑ k, ‖G⁻¹ i k‖ := by positivity
  refine ⟨m * (∑ i, ∑ k, ‖G⁻¹ i k‖) * ‖ξ‖⁻¹, by positivity, fun x => ?_⟩
  have hx : x = (xᴴ * G * G⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.conjTranspose_conjTranspose]
  have hxkj : ∀ k j, ‖x k j‖ ≤ (∑ i, ∑ k, ‖G⁻¹ i k‖) * ∑ i, ‖(xᴴ * G) j i‖ := by
    intro k j
    rw [hx, Matrix.conjTranspose_apply, norm_star, Matrix.mul_apply, ← hx]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun k' => ‖G⁻¹ i k'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i' => ∑ k', ‖G⁻¹ i' k'‖) (fun _ _ => by positivity) (Finset.mem_univ i))
  have key : ∑ k, ∑ j, ‖x k j‖ ≤ m * (∑ i, ∑ k, ‖G⁻¹ i k‖) * ‖ξ‖⁻¹ * ∑ i : Fin m, ∑ j : Fin r, ∑ b : Bool,
      |2 * (ξ * (xᴴ * G * Matrix.single i j (if b then Complex.I else 1)).trace).re| := by
    calc ∑ k, ∑ j, ‖x k j‖ ≤ ∑ _k : Fin m, ∑ j, (∑ i, ∑ k, ‖G⁻¹ i k‖) * ∑ i, ‖(xᴴ * G) j i‖ :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hxkj k j
      _ = m * (∑ i, ∑ k, ‖G⁻¹ i k‖) * ∑ j, ∑ i, ‖(xᴴ * G) j i‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
      _ = m * (∑ i, ∑ k, ‖G⁻¹ i k‖) * ∑ i, ∑ j, ‖(xᴴ * G) j i‖ := by congr 1; exact Finset.sum_comm
      _ ≤ m * (∑ i, ∑ k, ‖G⁻¹ i k‖) * ∑ i, ∑ j, ‖ξ‖⁻¹ * ∑ b : Bool,
            |2 * (ξ * (xᴴ * G * Matrix.single i j (if b then Complex.I else 1)).trace).re| := by
          gcongr with i _ j _
          exact norm_le_forms _ ξ hξ i j
      _ = _ := by
          rw [mul_assoc ((m : ℝ) * ∑ i, ∑ k, ‖G⁻¹ i k‖) ‖ξ‖⁻¹, Finset.mul_sum (a := ‖ξ‖⁻¹)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          rfl
  exact key
end GlobalTheory.MixWeight
