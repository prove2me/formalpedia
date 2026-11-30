-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:20.444144+00:00
-- url     : https://prove2.me/submissions/b5f5e899-a5ca-4a14-bc3c-449a41bcaeb1

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {m : ℕ} {γ : (Fin m → ℂ) → (Σ k, ι k) → ℂ} {w : Fin m → ℂ}
    (hγ : ContinuousAt γ w) {c : (k : K) → ι k} {f : Ω} (hd : InFrameDomain y c f (γ w)) :
    ∀ᶠ w' in 𝓝 w, InFrameDomain y c f (γ w') := by
  obtain ⟨hc, v, ⟨d, g, h, hg, hh, hy, hyg, hz, hv⟩, hv0⟩ := hd
  have hgz : eval (γ w) (map (Int.castRingHom ℂ) g) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hv
    exact hv0 hv
  have hG : ContinuousAt (fun w' => eval (γ w') (map (Int.castRingHom ℂ) g)) w :=
    (MvPolynomial.continuous_eval (map (Int.castRingHom ℂ) g)).continuousAt.comp hγ
  have hH : ContinuousAt (fun w' => eval (γ w') (map (Int.castRingHom ℂ) h)) w :=
    (MvPolynomial.continuous_eval (map (Int.castRingHom ℂ) h)).continuousAt.comp hγ
  have hC : ∀ᶠ w' in 𝓝 w, ∀ k, γ w' ⟨k, c k⟩ ≠ 0 := Filter.eventually_all.2 fun k =>
    ((continuous_apply (⟨k, c k⟩ : Σ k, ι k)).continuousAt.comp hγ).eventually_ne (hc k)
  filter_upwards [hG.eventually_ne hgz, hH.eventually_ne hz, hC] with w' hg' hh' hc'
  exact ⟨hc', _, ⟨d, g, h, hg, hh, hy, hyg, hh', rfl⟩, div_ne_zero hg' hh'⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
