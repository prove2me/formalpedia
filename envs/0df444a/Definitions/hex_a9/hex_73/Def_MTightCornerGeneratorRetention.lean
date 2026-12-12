-- Prove2me | Definitions.hex_a9.hex_73.Def_MTightCornerGeneratorRetention
-- name    : MTightCornerGeneratorRetention
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:20:21.273547+00:00
-- url     : https://prove2.me/theorems/a9731746-07f2-5d58-9905-7020031b32f2
-- title:
--   Matroid prophet module Submission.TightCorner.GeneratorRetention
-- statement:
--   Module `Submission.TightCorner.GeneratorRetention` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/GeneratorRetention.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_f4.hex_54.Def_MTightCornerGeneratorExtension
import Definitions.hex_fa.hex_5a.Def_MTightCornerRetainedReconstruction

/-!
A canonical independent extension batch is retained occurrence-by-occurrence whenever the prefix
before a generator is spanned by the base and the earlier generators. This is the bridge from
matroid basis extension to the greedy retained-set reconstruction.
-/

namespace TightCorner

open Set OAI.MatroidProphet.Pivots

/-- Force an occurrence into the greedy retained set when it is a new generator over a base and
its entire preceding prefix is spanned by the base together with the other generators. -/
theorem retained_of_independent_generator
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β)
    (R K : Set α) (hRK : M.Indep (R ∪ K))
    (hgen : label o ∈ K) (hnotR : label o ∉ R)
    (control : Finset β)
    (hcontrol : label '' (control : Set β) ⊆ R ∪ (K \ {label o}))
    (hprior : ∀ p, time p < time o →
      label p ∈ M.closure (label '' (control : Set β))) :
    o ∈ keptOccurrences M label time := by
  have hnew : label o ∉ label '' (control : Set β) := by
    intro he
    have he' := hcontrol he
    rcases he' with hR | hK
    · exact hnotR hR
    · exact hK.2 rfl
  have hsub : insert (label o) (label '' (control : Set β)) ⊆ R ∪ K := by
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr hgen
    · exact (hcontrol hx).imp_right (fun h => h.1)
  exact retained_of_indep_control_extension M label time o control hprior hnew
    (hRK.subset hsub)

/-- Retain a generator when the actual earlier path lies in the span of the fixed independent
base plus all the other generators. This form allows the base to be represented by its closure,
without requiring basis elements themselves to occur in the stream. -/
theorem retained_of_independent_generator_over_span
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β)
    (R K : Set α) (hRK : M.Indep (R ∪ K))
    (hgen : label o ∈ K) (hnotR : label o ∉ R)
    (hprior : ∀ p, time p < time o →
      label p ∈ M.closure (R ∪ (K \ {label o}))) :
    o ∈ keptOccurrences M label time := by
  have hnot : label o ∉ M.closure (R ∪ (K \ {label o})) := by
    have he : label o ∈ R ∪ K := Or.inr hgen
    have hnot' := hRK.notMem_closure_sdiff_of_mem (e := label o) he
    have heq : (R ∪ K) \ {label o} = R ∪ (K \ {label o}) := by
      ext x
      constructor
      · rintro ⟨hx, hxe⟩
        rcases hx with hxR | hxK
        · exact Or.inl hxR
        · exact Or.inr ⟨hxK, hxe⟩
      · rintro (hxR | ⟨hxK, hxe⟩)
        · refine ⟨Or.inl hxR, ?_⟩
          intro hxe
          exact hnotR (hxe ▸ hxR)
        · exact ⟨Or.inr hxK, hxe⟩
    simpa [heq] using hnot'
  exact retained_of_outside_set_closure M label time o
    (R ∪ (K \ {label o})) hprior hnot

end TightCorner


