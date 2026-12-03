-- Prove2me | solution 1 for Gp91.GlobalTheory.UnitBoxWords.box_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T04:04:51.995871+00:00
-- url     : https://prove2.me/submissions/f8bbc224-e28c-4182-b3ac-35a616dd7d2f

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_9d.hex_dc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_KFiniteDerivativesFiniteSpan
import Theorems.hex_ca.hex_33.Thm_Gp91_GlobalTheory_UnitBoxWords_box_words_fintype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.UnitBoxWords
open PI.UpqRep GlobalTheory.DerivedAction
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ}
namespace Gp91.GlobalTheory.UnitBoxWords
theorem _root_.solution : PI.KFinSmooth → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (R : Rep k r), R.IsDG ε mu → ∀ x ∈ R.TK, ∀ m : ℕ, ∃ (M : ℕ) (xs : Fin M → R.H), (∀ i, xs i ∈ R.TK) ∧ ∀ a : List (Mx k r), (∀ Y ∈ a, B.unitLie k r Y) → a.length ≤ m → ∃ co : Fin M → ℝ, (∀ i, |co i| ≤ 1) ∧ PI.UpqRep.dsigW (k := k) (r := r) R.σ a x = ∑ i, (co i : ℂ) • xs i := by
  intro hK k r ε mu R hR x hx m
  obtain ⟨ι, hι, xs, hxs, hrep⟩ := Gp91.GlobalTheory.UnitBoxWords.box_words_fintype hK R hR hx m
  refine ⟨Fintype.card ι, fun i => xs ((Fintype.equivFin ι).symm i), fun i => hxs _, ?_⟩
  intro a ha hlen
  obtain ⟨co, hco, heq⟩ := hrep a ha hlen
  refine ⟨fun i => co ((Fintype.equivFin ι).symm i), fun i => hco _, ?_⟩
  rw [heq]
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (co i : ℂ) • xs i)).symm
end Gp91.GlobalTheory.UnitBoxWords
