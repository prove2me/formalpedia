-- Prove2me | solution 1 for PositivityTheory.ThKEst.fv_exists_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:17.429959+00:00
-- url     : https://prove2.me/submissions/1ceb9a5b-3aff-4e5b-9691-94f99679bd72

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9c.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolume
import Definitions.hex_e5.hex_6e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FundamentalDomainFiniteVolume
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hσ : IsCMExt F E σ) : ∃ c : E, c ≠ 0 ∧ σ c = -c := by
  obtain ⟨-, hE, -, hc⟩ := hσ
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have hss : ∀ x, σ (σ x) = x := fun x => τ.injective (by rw [hc, hc, star_star])
  by_contra hn
  refine IsTotallyComplex.complexEmbedding_not_isReal τ ?_
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hx : x - σ x = 0 := by
    by_contra h
    exact hn ⟨_, h, by rw [map_sub, hss, neg_sub]⟩
  have h2 := hc τ x
  rw [← sub_eq_zero.1 hx] at h2
  exact h2.symm
end PositivityTheory.ThKEst
