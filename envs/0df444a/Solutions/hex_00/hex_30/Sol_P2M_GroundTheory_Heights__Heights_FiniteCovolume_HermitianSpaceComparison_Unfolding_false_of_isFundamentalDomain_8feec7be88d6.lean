-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_false_of_isFundamentalDomain_8feec7be88d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:20.235492+00:00
-- url     : https://prove2.me/submissions/655415da-1b33-4592-813d-e3f1e0712072

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain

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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsHaarMeasure]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
theorem _root_.solution {s : Set G} (hs : IsFundamentalDomain Γ s μ)
    (U : ℕ → Set G) (hinv : ∀ n, ∀ γ ∈ Γ, ∀ g, γ * g ∈ U n ↔ g ∈ U n)
    (hcov : ∀ g, ∃ n, g ∈ U n) (hnull : ∀ n, μ (s ∩ U n) = 0) : False := by
  have hU : ∀ n, μ (U n) = 0 := by
    intro n
    refine hs.measure_zero_of_invariant (U n) (fun γ => ?_) (by rw [Set.inter_comm]; exact hnull n)
    ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv]
    exact hinv n _ (Γ.inv_mem γ.2) g
  have huniv : μ Set.univ = 0 := by
    rw [show (Set.univ : Set G) = ⋃ n, U n from (Set.iUnion_eq_univ_iff.2 hcov).symm]
    exact measure_iUnion_null hU
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 huniv)
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
