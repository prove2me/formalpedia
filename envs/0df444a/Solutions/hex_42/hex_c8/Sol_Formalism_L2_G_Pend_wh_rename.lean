-- Prove2me | solution 1 for Formalism.L2.G.Pend.wh_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:50:33.008568+00:00
-- url     : https://prove2.me/submissions/42975079-00e8-4bde-8c2b-7f77f7326ab3

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution {σ τ R : Type*} [CommSemiring R] (f : τ → σ) (w : σ → ℕ) {F : MvPolynomial τ R} {d : ℕ}
    (h : IsWeightedHomogeneous (w ∘ f) F d) : IsWeightedHomogeneous w (rename f F) d := by
  intro e he
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f F e he
  rw [← h hu]
  show Finsupp.linearCombination ℕ w (u.mapDomain f) = Finsupp.linearCombination ℕ (w ∘ f) u
  rw [Finsupp.linearCombination_mapDomain]
end Formalism.L2.G.Pend
