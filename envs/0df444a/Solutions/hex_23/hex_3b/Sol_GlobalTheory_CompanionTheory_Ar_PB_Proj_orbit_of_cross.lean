-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.orbit_of_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:50.822315+00:00
-- url     : https://prove2.me/submissions/4ff89c2d-1454-496e-96ed-fda50d15cf2b

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.Proj
theorem _root_.solution {z w : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0)
    (h : ∀ k (i i' : ι k), z ⟨k, i⟩ * w ⟨k, i'⟩ = z ⟨k, i'⟩ * w ⟨k, i⟩) : SameOrbit z w := by
  choose p hp using hw
  refine ⟨fun k => z ⟨k, p k⟩ / w ⟨k, p k⟩, fun k => ?_, ?_⟩
  · refine div_ne_zero (fun h0 => ?_) (hp k)
    obtain ⟨i, hi⟩ := hz k
    have := h k i (p k)
    rw [h0, zero_mul] at this
    exact (mul_ne_zero hi (hp k)) this
  · funext ⟨k, i⟩
    have := h k i (p k)
    have hk := hp k
    simp only
    field_simp
    linear_combination this
end GlobalTheory.CompanionTheory.Ar.PB.Proj
