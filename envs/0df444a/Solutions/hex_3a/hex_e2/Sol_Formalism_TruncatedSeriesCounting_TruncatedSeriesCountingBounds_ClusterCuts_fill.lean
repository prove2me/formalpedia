-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.fill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:11:52.903632+00:00
-- url     : https://prove2.me/submissions/126a92c1-958d-448f-a677-1c0b55f9b681

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
import Theorems.hex_90.hex_f1.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_chain_of_step
import Theorems.hex_43.hex_e7.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_chain_trans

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
theorem _root_.solution (hj : 1 ≤ j) (s : ℕ) : ∀ (a e : ℤ), j ≤ s →
    (∀ i : ℤ, a < i → i ≤ a + s → ¬ th i) → a + s ≤ e → e ≤ a + s + j + 1 →
    ((Finset.Ioc (a + s) e).filter th).card ≤ 2 → Chain j th a e := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a e hs hfree hae hea hcard
    by_cases h2 : s < 2 * j
    · apply chain_of_step
      refine ⟨?_, by omega, by omega, ?_⟩
      · intro i hi1 hij
        apply hfree <;> omega
      · calc ((Finset.Ioc a e).filter th).card
            ≤ ((Finset.Ioc (a + s) e).filter th).card := by
              apply Finset.card_le_card
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hi ⊢
              refine ⟨⟨?_, hi.1.2⟩, hi.2⟩
              by_contra hc
              push Not at hc
              exact hfree i hi.1.1 hc hi.2
          _ ≤ 2 := hcard
    · push Not at h2
      apply chain_trans (b := a + j)
      · apply chain_of_step
        refine ⟨?_, by omega, by omega, ?_⟩
        · intro i hi1 hij
          apply hfree <;> omega
        · have he : (Finset.Ioc a (a + j)).filter th = ∅ := by
            apply Finset.filter_false_of_mem
            intro i hi
            simp only [Finset.mem_Ioc] at hi
            exact hfree i hi.1 (by omega)
          rw [he]
          simp
      · have hsj : ((s - j : ℕ) : ℤ) = (s : ℤ) - j := by
          rw [Nat.cast_sub (by omega)]
        have hpt : a + (j : ℤ) + ((s - j : ℕ) : ℤ) = a + s := by rw [hsj]; ring
        apply ih (s - j) (by omega) (a + j) e (by omega)
        · intro i hi1 hi2
          exact hfree i (by omega) (by rw [hpt] at hi2; exact hi2)
        · rw [hpt]; exact hae
        · rw [hpt]; exact hea
        · rw [hpt]; exact hcard
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
