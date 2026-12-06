-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.preconn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:17.706274+00:00
-- url     : https://prove2.me/submissions/b8943c6f-56fc-495f-9e19-3351cae7c730

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
theorem solution {U : Set ℂ} (hU : ∀ s, ∀ᶠ z in 𝓝[≠] s, z ∈ U) : IsPreconnected U := by
  obtain ⟨t, ht, -, hc⟩ := isLindelof_univ.elim_nhds_subcover (fun s => insert s U) fun s _ => insert_mem_nhds_iff.2 (hU s)
  have : (Uᶜ).Countable := ht.mono fun z hz => by
    obtain ⟨s, hs, e⟩ := Set.mem_iUnion₂.1 (hc (Set.mem_univ z))
    exact e.resolve_right hz ▸ hs
  simpa using (this.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
