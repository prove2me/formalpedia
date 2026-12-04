-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.gen_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:56.330212+00:00
-- url     : https://prove2.me/submissions/a8b71254-0677-4bcf-957c-530a78f59205

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
variable {G H : Type} [TopologicalSpace G] [TopologicalSpace H] [SecondCountableTopology G] [MeasurableSpace H] [BorelSpace H]
  {ν : Measure H} [IsFiniteMeasure ν] {k : G × H → ℂ}
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution [LocallyCompactSpace G] (hk : Continuous k)
    (hb : ∀ Ω, IsCompact Ω → ∃ K : ℝ, ∀ g ∈ Ω, ∀ h, ‖k (g, h)‖ ≤ K) : Continuous fun g => ∫ h, k (g, h) ∂ν :=
  continuous_iff_continuousAt.2 fun g₀ => by
    obtain ⟨Ω, hΩ, hg⟩ := exists_compact_mem_nhds g₀
    obtain ⟨K, hK⟩ := hb Ω hΩ
    exact continuousAt_of_dominated (bound := fun _ => K)
      (.of_forall fun g => (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by filter_upwards [hg] with g hg using .of_forall (hK g hg)) (integrable_const _)
      (.of_forall fun h => (hk.comp (continuous_id.prodMk continuous_const)).continuousAt)
end PositivityTheory.ThKEnd.Orth
