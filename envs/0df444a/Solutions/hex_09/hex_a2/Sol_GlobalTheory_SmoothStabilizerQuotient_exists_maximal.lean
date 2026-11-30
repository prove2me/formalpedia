-- Prove2me | solution 1 for GlobalTheory.SmoothStabilizerQuotient.exists_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:39.655474+00:00
-- url     : https://prove2.me/submissions/0b45b3e1-c421-4f4c-9120-abcb44cf5dad

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_5c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleSubquotient
import Theorems.hex_fb.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_total


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmoothStabilizerQuotient
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.SmoothStabilizerQuotient
theorem _root_.solution (π : Representation ℂ G V) {v : V} (hv : v ≠ 0) :
    ∃ T : Subrepresentation π, Maximal (fun U : Subrepresentation π => v ∉ U.toSubmodule) T := by
  have := zorn_le_nonempty₀ {U : Subrepresentation π | v ∉ U.toSubmodule} ?_ ⊥
    (by
      intro h
      exact hv h)
  · obtain ⟨T, -, hT⟩ := this
    exact ⟨T, hT⟩
  intro c hc hch y hy
  haveI : Nonempty c := ⟨⟨y, hy⟩⟩
  have hdir : Directed (· ≤ ·) (fun U : c => U.1.toSubmodule) := by
    intro a b
    rcases hch.total a.2 b.2 with h | h
    · exact ⟨b, h, le_rfl⟩
    · exact ⟨a, le_rfl, h⟩
  refine ⟨⟨⨆ U : c, U.1.toSubmodule, ?_⟩, ?_, ?_⟩
  · intro g x hx
    rw [Submodule.mem_iSup_of_directed _ hdir] at hx ⊢
    obtain ⟨U, hU⟩ := hx
    exact ⟨U, U.1.apply_mem_toSubmodule g hU⟩
  · intro hx
    obtain ⟨U, hU⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hx
    exact hc U.2 hU
  · intro U hU x hx
    exact (Submodule.mem_iSup_of_directed _ hdir).2 ⟨⟨U, hU⟩, hx⟩
end GlobalTheory.SmoothStabilizerQuotient
