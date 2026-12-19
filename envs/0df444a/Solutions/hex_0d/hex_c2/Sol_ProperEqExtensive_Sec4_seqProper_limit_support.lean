-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProper_limit_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:59:56.443831+00:00
-- url     : https://prove2.me/submissions/09a9fad5-dd48-468c-815b-cc14a99308a6

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProper_limit_support' (T : TFDP) (u : Fin T.m → ℝ) (x : ℕ → Fin T.m → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hx : ∀ t, T.IsSeqProperBR u (ε t) (x t))
    (xs : Fin T.m → ℝ) (hlim : Tendsto x atTop (𝓝 xs)) :
    ∀ σ, T.ustar u σ < T.ustar u T.root → xs σ = 0 := by
  intro σ hσ
  have hc : Tendsto (fun t => x t σ) atTop (𝓝 (xs σ)) := tendsto_pi_nhds.1 hlim σ
  have hle : ∀ t, x t σ ≤ ε t := fun t => by
    have := (hx t).2.2 σ T.root hσ
    rwa [(hx t).1.1, mul_one] at this
  have h1 : xs σ ≤ 0 := le_of_tendsto_of_tendsto hc hε (Eventually.of_forall hle)
  have h2 : 0 ≤ xs σ := ge_of_tendsto hc (Eventually.of_forall fun t => ((hx t).2.1 σ).le)
  linarith

end ProperEqExtensive.Sec4

open ProperEqExtensive Filter Topology in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (x : ℕ → Fin T.m → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hx : ∀ t, T.IsSeqProperBR u (ε t) (x t))
    (xs : Fin T.m → ℝ) (hlim : Tendsto x atTop (𝓝 xs)) :
    ∀ σ, T.ustar u σ < T.ustar u T.root → xs σ = 0 :=
  ProperEqExtensive.Sec4.seqProper_limit_support' T u x ε hε hx xs hlim
