-- Prove2me | solution 1 for GlobalTheory.Published.thetaRationalInvariance_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:02:02.870749+00:00
-- url     : https://prove2.me/submissions/681abb05-17f3-49ee-b37c-29d4f6b1e96a

import Mathlib
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ThetaRationalInvarianceHolds
import Theorems.hex_27.hex_13.Thm_GlobalTheory_OddRank_oddEq_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : ThetaRationalInvariance := by
  intro D cc δ hc N N' hN e0 he W
  have h : ∀ (ε n : ℤ) (k : ℕ), (ε = 1 ∨ ε = -1) → Even (n - k) →
      (∃ a, 2 * a = ε * n + k) ∧ ∃ a, 2 * a = ε * n - k := by
    rintro ε n k (rfl | rfl) ⟨j, hj⟩
    · exact ⟨⟨j + k, by omega⟩, ⟨j, by omega⟩⟩
    · exact ⟨⟨-j, by omega⟩, ⟨-j - k, by omega⟩⟩
  choose a' ha' using fun τ => (h _ _ N W.ep_pm.1 (W.chV.par τ)).1
  choose a ha using fun τ => (h _ _ N' W.ep_pm.2 (W.chV'.par τ)).2
  exact ⟨a, a', ha, ha', fun g g' γ γ' hr hr' =>
    GlobalTheory.OddRank.oddEq_of_mem hc hN he W g g' γ γ' a a' hr hr' ha' ha⟩
end GlobalTheory.Published
