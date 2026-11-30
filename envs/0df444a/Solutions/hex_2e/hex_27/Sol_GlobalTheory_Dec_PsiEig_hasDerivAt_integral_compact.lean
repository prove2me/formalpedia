-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.hasDerivAt_integral_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:13:56.1401+00:00
-- url     : https://prove2.me/submissions/56a2fd9f-bc6b-4a71-88bd-8e10844118b3

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
theorem _root_.solution {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] {F F' : ℝ → K → ℂ} {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hF : ∀ t ∈ s, Continuous (F t)) (hF' : ContinuousOn (fun x : ℝ × K => F' x.1 x.2) (s ×ˢ Set.univ))
    (hd : ∀ k, ∀ t ∈ s, HasDerivAt (F · k) (F' t k) t) :
    HasDerivAt (fun t => ∫ k, F t k ∂μ) (∫ k, F' 0 k ∂μ) 0 := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  have hδ : (0 : ℝ) < r / 2 := by positivity
  have hcb : Metric.closedBall (0 : ℝ) (r / 2) ⊆ s := fun t ht =>
    hrs (Metric.closedBall_subset_ball (by linarith) ht)
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) (r / 2) ×ˢ (Set.univ : Set K)) :=
    (isCompact_closedBall 0 (r / 2)).prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hF'.mono (Set.prod_mono hcb subset_rfl))
  have h0 : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn (hF 0 h0).continuousOn
  have hF'0 : Continuous (F' 0) :=
    hF'.comp_continuous (continuous_const.prodMk continuous_id) fun k => ⟨h0, trivial⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ)) (F := F) (F' := F')
    (bound := fun _ => C) (Metric.ball_mem_nhds 0 hδ)
    (by filter_upwards [hs] with t ht; exact (hF t ht).aestronglyMeasurable)
    (Integrable.of_bound (hF 0 h0).aestronglyMeasurable C0 (ae_of_all _ fun k => hC0 k trivial))
    hF'0.aestronglyMeasurable
    (ae_of_all _ fun k t ht => hC (t, k) ⟨Metric.ball_subset_closedBall ht, trivial⟩)
    (integrable_const C)
    (ae_of_all _ fun k t ht => hd k t (hcb (Metric.ball_subset_closedBall ht)))
  exact key.2
end GlobalTheory.Dec.PsiEig
