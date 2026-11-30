-- Prove2me | solution 1 for GlobalTheory.SmoothStabilizerQuotient.mem_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:42.12813+00:00
-- url     : https://prove2.me/submissions/9afc009f-86f0-4068-9a36-52bf1dab0646

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_5c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleSubquotient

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
theorem _root_.solution {π : Representation ℂ G V} {σ : Representation ℂ G W} (S : Subrepresentation π)
    (f : S.toRepresentation.IntertwiningMap σ) (R : Subrepresentation σ) (x : S.toSubmodule) :
    x.1 ∈ (lift S f R).toSubmodule ↔ f x ∈ R.toSubmodule := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain rfl : y = x := Subtype.ext hxy
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩
end GlobalTheory.SmoothStabilizerQuotient
