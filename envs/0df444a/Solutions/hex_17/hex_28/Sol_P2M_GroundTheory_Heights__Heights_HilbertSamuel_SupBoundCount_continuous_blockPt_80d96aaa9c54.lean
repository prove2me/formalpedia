-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_blockPt_80d96aaa9c54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:50:18.418604+00:00
-- url     : https://prove2.me/submissions/bec6036f-c051-4736-ae16-483b1b02ff0c

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_a7.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuousOn_lift_ba953b762d39
import Theorems.hex_f7.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_isOpen_blockNonzero_8ddfc8ec9993


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution {β : Type*} [TopologicalSpace β] (d : HSMBlockDatum D K ι Ω)
    {Φ : ((Σ k, ι k) → ℂ) → β} (hc : ContinuousOn Φ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})
    (hinv : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) → Φ (fun p => c p.1 * z p) = Φ z) :
    Continuous fun x => Φ (blockPt d x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hU := (d.R.isOpen_U x₀).mem_nhds (d.R.mem_U x₀)
  have h1 : ContinuousAt (d.R.lift x₀) x₀ := (continuousOn_lift d x₀).continuousAt hU
  have h0 : d.R.lift x₀ x₀ ∈ {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} :=
    (d.R.mem x₀ x₀ (d.R.mem_U x₀)).1
  have h2 : ContinuousAt (fun x => Φ (d.R.lift x₀ x)) x₀ :=
    (hc.continuousAt (SupBoundBlock.isOpen_blockNonzero.mem_nhds h0)).comp h1
  refine h2.congr ?_
  filter_upwards [hU] with x hx
  obtain ⟨c, hc0, he⟩ := d.R.compat x x₀ x ⟨d.R.mem_U x, hx⟩
  show Φ (d.R.lift x₀ x) = Φ (d.R.lift x x)
  rw [he, hinv c _ hc0]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
