-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_UnfoldingIntegral_of_reindex_1af8f11ed7f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:31:33.106927+00:00
-- url     : https://prove2.me/submissions/aeb88887-5f39-40f9-a584-f2003f4c14b6

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Theorems.hex_15.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_UnfoldingIntegral_iff_forall_69c65e6184a1
import Theorems.hex_58.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_forall_isFundamentalDomain_of_mulEquiv_b094e21b7fd1
import Theorems.hex_c3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_continuous_archReindex_e9c181096cac
import Theorems.hex_9b.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_vecStabGroup_reindex_de19a926ee84
import Theorems.hex_e3.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_archReindexBack_b0487755b57c
import Theorems.hex_23.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_invApply_reindex_93a39275dea2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
open Reindex
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
namespace UnfoldingIntegral
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ)
    (hS : UnfoldingIntegral.Statement h (v.reindex e)) : UnfoldingIntegral.Statement h v := by
  rw [UnfoldingIntegral.iff_forall] at hS ⊢
  intro M μ _ D La x₀ hLa hx₀ hne hiso
  exact forall_isFundamentalDomain_of_mulEquiv (archReindexEquiv h v e)
    (continuous_archReindex h v e) (continuous_archReindexBack h v e)
    (vecStabGroup_reindex h v e La x₀)
    (fun t => {g : archUnitary h v | M.len (invApply g (vecAt v x₀)) < t})
    (fun t => {g | (majReindex e M).len (invApply g (vecAt (v.reindex e) x₀)) < t})
    (fun t => by
      ext g
      exact iff_of_eq (congrArg (· < t) (len_invApply_reindex e M g x₀)))
    _ (fun μ' hμ' s' hs' => by
      have := hμ'
      exact hS (majReindex e M) μ' D La x₀ hLa hx₀ hne hiso s' hs') μ
end UnfoldingIntegral
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
