-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.chain_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:13:50.333669+00:00
-- url     : https://prove2.me/submissions/506abc0d-9c1b-40fc-8517-8067a5340219

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
variable (j : ℕ) (th : ℤ → Prop) [DecidablePred th]
variable {j th}
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
theorem _root_.solution {a b d : ℤ} (h1 : Chain j th a b) (h2 : Chain j th b d) :
    Chain j th a d := by
  obtain ⟨m1, c1, hm1, h10, h1m, hs1⟩ := h1
  obtain ⟨m2, c2, hm2, h20, h2m, hs2⟩ := h2
  refine ⟨m1 + m2, fun k => if k ≤ m1 then c1 k else c2 (k - m1), by omega, ?_, ?_, ?_⟩
  · simp [h10]
  · have hn : ¬ (m1 + m2 ≤ m1) := by omega
    simp only [hn, if_false]
    rw [Nat.add_sub_cancel_left]
    exact h2m
  · intro k hk
    by_cases hk1 : k + 1 ≤ m1
    · have hk0 : k ≤ m1 := by omega
      simp only [hk0, hk1, if_true]
      exact hs1 k (by omega)
    · by_cases hkm : k = m1
      · subst hkm
        simp only [le_refl, if_true, hk1, if_false]
        rw [h1m, ← h20, show k + 1 - k = 0 + 1 by omega]
        exact hs2 0 hm2
      · have hk0 : ¬ k ≤ m1 := by omega
        simp only [hk0, hk1, if_false]
        rw [show k + 1 - m1 = (k - m1) + 1 by omega]
        exact hs2 (k - m1) (by omega)
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
