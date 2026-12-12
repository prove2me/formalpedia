-- Prove2me | Definitions.hex_fa.hex_5a.Def_MTightCornerRetainedReconstruction
-- name    : MTightCornerRetainedReconstruction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:19:27.677981+00:00
-- url     : https://prove2.me/theorems/fa5adb08-6646-5dcd-85fe-e02ecfe8dd52
-- title:
--   Matroid prophet module Submission.TightCorner.RetainedReconstruction
-- statement:
--   Module `Submission.TightCorner.RetainedReconstruction` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RetainedReconstruction.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ff.hex_a5.Def_MOAIProbabilityMatroidProphetPivotsPatterns
import Definitions.hex_a3.hex_f2.Def_MOAIProbabilityMatroidProphetPivotsOccurrenceSupport

/-!
A local reconstruction primitive for marked interleavings.  The retained status of an old
occurrence is determined by its earlier retained old occurrences together with the complete
retained movable set.  This is the closure criterion behind the fixed-movable-set reconstruction
used in the exact-record residual count.
-/

namespace TightCorner

open Set Finset OAI.MatroidProphet.Pivots

/-- An occurrence whose label is already spanned by its complete earlier prefix is omitted by the
retained greedy scan. This is the direct converse needed to ensure some padded coordinates are
not actually retained. -/
theorem not_retained_of_label_in_prefix_closure
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β)
    (hspan : label o ∈ M.closure (label '' {p | time p < time o})) :
    o ∉ OAI.MatroidProphet.Pivots.keptOccurrences M label time := by
  classical
  intro hkeep
  exact (Finset.mem_filter.mp hkeep).2 hspan

/-- Appending occurrences strictly later than an existing pivot preserves that pivot: neither
its weak nor strict prefix span changes. This is useful for padding one stream with coordinates
that occur only in the other stream. -/
theorem isPivot_preserved_by_late_extension
    {α β γ : Type*} (M : Matroid α) (label : β → α) (time : β → ℕ)
    (label' : β ⊕ γ → α) (time' : β ⊕ γ → ℕ)
    (hlabel : ∀ b, label' (Sum.inl b) = label b)
    (htime : ∀ b, time' (Sum.inl b) = time b)
    (e : α) (o : β) (hlate : ∀ c, time o < time' (Sum.inr c)) :
    IsPivot M label time e o → IsPivot M label' time' e (Sum.inl o) := by
  intro hpivot
  have hweak : label' '' {p : β ⊕ γ | time' p ≤ time o} =
      label '' {p : β | time p ≤ time o} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | inl b => exact ⟨b, by simpa [htime] using hp, by simpa [hlabel]⟩
      | inr c => exact False.elim (not_le_of_gt (hlate c) hp)
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Sum.inl b, by simpa [htime] using hb, by simpa [hlabel]⟩
  have hstrict : label' '' {p : β ⊕ γ | time' p < time o} =
      label '' {p : β | time p < time o} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | inl b => exact ⟨b, by simpa [htime] using hp, by simpa [hlabel]⟩
      | inr c => exact False.elim (not_lt_of_ge (le_of_lt (hlate c)) hp)
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Sum.inl b, by simpa [htime] using hb, by simpa [hlabel]⟩
  change e ∈ M.closure (label '' {p | time p ≤ time o}) ∧
    e ∉ M.closure (label '' {p | time p < time o}) at hpivot
  change e ∈ M.closure (label' '' {p | time' p ≤ time' (Sum.inl o)}) ∧
    e ∉ M.closure (label' '' {p | time' p < time' (Sum.inl o)})
  rw [htime, hweak, hstrict]
  exact hpivot

/-- In an independent occurrence basis, if a test element is already spanned by a designated
subfamily, its unique occurrence support is contained in that subfamily. This lets a paired
stream be padded with later dummy occurrences without changing any pivot-support test. -/
theorem occurrenceSupport_subset_of_spanning_subfamily
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (J J₀ : Finset β) (e : α)
    (hJ₀ : (J₀ : Set β) ⊆ (J : Set β))
    (hI : M.Indep (label '' (J : Set β)))
    (hinj : Set.InjOn label (J : Set β))
    (he : e ∈ M.closure (label '' (J₀ : Set β))) :
    ∀ o ∈ occurrenceSupport M label J e, o ∈ J₀ := by
  have himage : label '' {o : β | o ∈ J ∧ o ∈ J₀} = label '' (J₀ : Set β) := by
    ext x
    constructor
    · rintro ⟨o, ⟨_, ho₀⟩, rfl⟩
      exact ⟨o, ho₀, rfl⟩
    · rintro ⟨o, ho₀, rfl⟩
      exact ⟨o, ⟨hJ₀ ho₀, ho₀⟩, rfl⟩
  have he' : e ∈ M.closure (label '' {o : β | o ∈ J ∧ o ∈ J₀}) := by
    rw [himage]
    exact he
  have hJI : label '' (J₀ : Set β) ⊆ label '' (J : Set β) := Set.image_mono hJ₀
  have hs := (mem_closure_iff_occurrenceSupport M label J e hI
    (M.closure_subset_closure hJI he) hinj (fun o => o ∈ J₀)).mp he'
  intro o ho
  exact hs o ho

/-- A late-dummy padding cannot enter the occurrence support of a test already spanned by a
specified set of old occurrences. The supplied retained set may contain dummy occurrences; the
independent-basis support theorem confines its unique support to the old spanning subfamily. -/
theorem occurrenceSupport_excludes_late_dummies
    {α β γ : Type*} [Fintype (β ⊕ γ)] [DecidableEq (β ⊕ γ)]
    (M : Matroid α) (label : β ⊕ γ → α) (J J₀ : Finset (β ⊕ γ))
    (old : Finset β) (e : α)
    (hJ₀ : (J₀ : Set (β ⊕ γ)) ⊆ (J : Set (β ⊕ γ)))
    (hold : ∀ o ∈ J₀, ∃ b ∈ old, o = Sum.inl b)
    (hI : M.Indep (label '' (J : Set (β ⊕ γ))))
    (hinj : Set.InjOn label (J : Set (β ⊕ γ)))
    (he : e ∈ M.closure (label '' (J₀ : Set (β ⊕ γ)))) :
    ∀ o ∈ occurrenceSupport M label J e, ∃ b ∈ old, o = Sum.inl b := by
  intro o ho
  have hsupport : o ∈ J₀ := occurrenceSupport_subset_of_spanning_subfamily
    M label J J₀ e hJ₀ hI hinj he o ho
  exact hold o hsupport

/-- Combined padding interface: an old pivot remains a pivot after a late extension, and when its
test is spanned by a designated old subfamily, its extended retained support contains only old
occurrences. This packages the two invariants needed by the paired-stream affine construction. -/
theorem late_extension_pivot_with_old_support
    {α β γ : Type*} [Fintype (β ⊕ γ)] [DecidableEq (β ⊕ γ)]
    (M : Matroid α) (label : β → α) (time : β → ℕ)
    (label' : β ⊕ γ → α) (time' : β ⊕ γ → ℕ)
    (hlabel : ∀ b, label' (Sum.inl b) = label b)
    (htime : ∀ b, time' (Sum.inl b) = time b)
    (e : α) (o : β) (hlate : ∀ c, time o < time' (Sum.inr c))
    (J J₀ : Finset (β ⊕ γ)) (old : Finset β)
    (hJ₀ : (J₀ : Set (β ⊕ γ)) ⊆ (J : Set (β ⊕ γ)))
    (hold : ∀ p ∈ J₀, ∃ b ∈ old, p = Sum.inl b)
    (hI : M.Indep (label' '' (J : Set (β ⊕ γ))))
    (hinj : Set.InjOn label' (J : Set (β ⊕ γ)))
    (he : e ∈ M.closure (label' '' (J₀ : Set (β ⊕ γ))))
    (hpivot : IsPivot M label time e o) :
    IsPivot M label' time' e (Sum.inl o) ∧
      ∀ p ∈ occurrenceSupport M label' J e, ∃ b ∈ old, p = Sum.inl b := by
  exact ⟨isPivot_preserved_by_late_extension M label time label' time'
      hlabel htime e o hlate hpivot,
    occurrenceSupport_excludes_late_dummies M label' J J₀ old e
      hJ₀ hold hI hinj he⟩

/-- In a greedy interleaving, an old occurrence is retained exactly when its label is not spanned
by the preceding retained old occurrences together with all retained movable occurrences. -/
theorem retained_old_iff_not_closure_retained_context
    {α : Type*} [Fintype α] [DecidableEq α] {r q : ℕ}
    (M : Matroid α) (b : ℕ → α) (a : Fin q → α)
    (time : Occurrence r q → ℕ)
    (hground : ∀ o : Occurrence r q, occurrenceLabel b a o ∈ M.E)
    (htime : Function.Injective time)
    (horder : OldOrdered time)
    (i : Fin r) :
    (Sum.inl i ∈ retained M b a time) ↔
      b i.val ∉ M.closure
        (occurrenceLabel b a ''
          {o | o ∈ retained M b a time ∧
            (match o with
             | Sum.inl j => j.val < i.val
             | Sum.inr _ => True)}) := by
  classical
  let label : Occurrence r q → α := occurrenceLabel b a
  let J := retained M b a time
  let prior : Set (Occurrence r q) :=
    {o : Occurrence r q | o ∈ J ∧ (match o with
      | Sum.inl j => j.val < i.val
      | Sum.inr _ => True)}
  have hI : M.Indep (label '' (J : Set (Occurrence r q))) := by
    exact keptOccurrences_indep M label time hground htime
  have hJ : J = keptOccurrences M label time := by
    rfl
  constructor
  · intro hi
    have hiJ : Sum.inl i ∈ J := hi
    have hiImage : label (Sum.inl i) ∈ label '' (J : Set (Occurrence r q)) :=
      ⟨Sum.inl i, hiJ, rfl⟩
    have hnotLabel := hI.notMem_closure_sdiff_of_mem hiImage
    have hinj := kept_label_injOn M label time hground htime
    have hsub : label '' prior ⊆ label '' (J : Set (Occurrence r q)) \ {label (Sum.inl i)} := by
      rintro x ⟨o, ho, rfl⟩
      refine ⟨⟨o, ho.1, rfl⟩, ?_⟩
      intro heq
      have hEq : o = Sum.inl i := hinj ho.1 hiJ heq
      subst o
      simpa [prior] using ho.2
    change label (Sum.inl i) ∉ M.closure (label '' prior)
    exact fun hc => hnotLabel (M.closure_subset_closure hsub hc)
  · intro hnot
    change label (Sum.inl i) ∉ M.closure (label '' prior) at hnot
    by_contra hnotJ
    have hdep : label (Sum.inl i) ∈ M.closure
        (label '' {o | time o < time (Sum.inl i)}) := by
      have : Sum.inl i ∉ retained M b a time := by simpa [J] using hnotJ
      simpa [retained, label] using this
    have hprefix := greedy_prefix_closure M label time hground (time (Sum.inl i))
    have hdep' : label (Sum.inl i) ∈ M.closure
        (label '' {o | o ∈ keptOccurrences M label time ∧
          time o < time (Sum.inl i)}) := by
      rw [hprefix] at hdep
      exact hdep
    apply hnot
    apply M.closure_subset_closure ?_ hdep'
    rintro _ ⟨o, ⟨hoJ, htimeo⟩, rfl⟩
    have hoK : o ∈ keptOccurrences M label time := by simpa [hJ] using hoJ
    cases o with
    | inl j =>
      have hji : j.val < i.val := by
        by_contra hji
        have hle : i.val ≤ j.val := Nat.le_of_not_gt hji
        rcases hle.eq_or_lt with heq | hlt
        · have hji : j = i := Fin.ext heq.symm
          subst j
          exact (Nat.lt_irrefl _ htimeo)
        · exact (Nat.lt_asymm (horder i j hlt) htimeo)
      exact ⟨Sum.inl j, ⟨hoJ, hji⟩, rfl⟩
    | inr j => exact ⟨Sum.inr j, ⟨hoJ, trivial⟩, rfl⟩

/-- An occurrence that extends the span of its complete earlier prefix independently must be
retained by the greedy scan. This is the local fact used for forced canonical generators and
witnesses. -/
theorem retained_of_independent_prior_extension
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β)
    (hprior : label o ∉ label '' {p | time p < time o})
    (hindep : M.Indep (insert (label o) (label '' {p | time p < time o}))) :
    o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time := by
  classical
  have hnot := hindep.notMem_closure_sdiff_of_mem (e := label o) (by simp)
  have hdiff :
      insert (label o) (label '' {p | time p < time o}) \ {label o} =
        label '' {p | time p < time o} := by
    ext x
    simp [hprior]
  rw [hdiff] at hnot
  simpa [OAI.MatroidProphet.Pivots.keptOccurrences] using hnot

/-- A new occurrence outside the closure of a control set is retained whenever every element of
its actual earlier prefix is spanned by that control set. This supports generator constructions
whose canonical extension is independent over a prefix-spanning set. -/
theorem retained_of_outside_control_closure
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β) (control : Finset β)
    (hprior : ∀ p, time p < time o →
      label p ∈ M.closure (label '' (control : Set β)))
    (houtside : label o ∉ M.closure (label '' (control : Set β))) :
    o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time := by
  classical
  have hsub : label '' {p | time p < time o} ⊆ M.closure (label '' (control : Set β)) := by
    rintro x ⟨p, hp, rfl⟩
    exact hprior p hp
  have hcl := M.closure_subset_closure_of_subset_closure hsub
  have hnot : label o ∉ M.closure (label '' {p | time p < time o}) := by
    intro h
    exact houtside (hcl h)
  simpa [OAI.MatroidProphet.Pivots.keptOccurrences] using hnot

/-- A label outside the closure of any set spanning its actual earlier prefix is retained.
Unlike the finite occurrence-control version below, the spanning set need not itself consist of
occurrences in the current stream. -/
theorem retained_of_outside_set_closure
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β) (control : Set α)
    (hprior : ∀ p, time p < time o → label p ∈ M.closure control)
    (houtside : label o ∉ M.closure control) :
    o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time := by
  classical
  have hsub : label '' {p | time p < time o} ⊆ M.closure control := by
    rintro x ⟨p, hp, rfl⟩
    exact hprior p hp
  have hcl := M.closure_subset_closure_of_subset_closure hsub
  have hnot : label o ∉ M.closure (label '' {p | time p < time o}) := by
    intro h
    exact houtside (hcl h)
  simpa [OAI.MatroidProphet.Pivots.keptOccurrences] using hnot

/-- If a batch element independently extends a fixed control set and that set spans the actual
earlier prefix, then the batch element is retained. This is the generator/witness application of
the prefix-closure criterion. -/
theorem retained_of_indep_control_extension
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β) (control : Finset β)
    (hprior : ∀ p, time p < time o →
      label p ∈ M.closure (label '' (control : Set β)))
    (hnew : label o ∉ label '' (control : Set β))
    (hindep : M.Indep (insert (label o) (label '' (control : Set β)))) :
    o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time := by
  classical
  have hnot := hindep.notMem_closure_sdiff_of_mem (e := label o) (by simp)
  have hdiff :
      insert (label o) (label '' (control : Set β)) \ {label o} =
        label '' (control : Set β) := by
    ext x
    simp [hnew]
  rw [hdiff] at hnot
  exact retained_of_outside_control_closure M label time o control hprior hnot

/-- An element that independently extends the retained part of its earlier prefix is itself
retained. The key premise that all earlier labels are spanned by the retained prefix follows from
the greedy-prefix closure theorem, rather than being assumed separately. -/
theorem retained_of_independent_kept_prefix
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matroid α) (label : β → α) (time : β → ℕ) (o : β)
    (hground : ∀ p, label p ∈ M.E)
    (hnew : label o ∉ label ''
      {p | p ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time ∧ time p < time o})
    (hindep : M.Indep (insert (label o) (label ''
      {p | p ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time ∧ time p < time o}))) :
    o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time := by
  classical
  let control : Set β :=
    {p | p ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time ∧ time p < time o}
  have hprior : ∀ p, time p < time o → label p ∈ M.closure (label '' control) := by
    intro p hp
    have hmem : label p ∈ label '' {q | time q < time o} := ⟨p, hp, rfl⟩
    have hgroundPrefix : label '' {q | time q < time o} ⊆ M.E := by
      rintro x ⟨q, _, rfl⟩
      exact hground q
    have hprefix : label p ∈ M.closure (label '' {q | time q < time o}) :=
      M.mem_closure_of_mem hmem hgroundPrefix
    rw [OAI.MatroidProphet.Pivots.greedy_prefix_closure M label time hground (time o)] at hprefix
    exact hprefix
  have hnot := hindep.notMem_closure_sdiff_of_mem (e := label o) (by simp)
  have hdiff : insert (label o) (label '' control) \ {label o} = label '' control := by
    ext x
    simp [control, hnew]
  rw [hdiff] at hnot
  have hsub : label '' {p | time p < time o} ⊆ M.closure (label '' control) := by
    rintro x ⟨p, hp, rfl⟩
    exact hprior p hp
  have hcl := M.closure_subset_closure_of_subset_closure hsub
  have hnotPrefix : label o ∉ M.closure (label '' {p | time p < time o}) := by
    intro h
    exact hnot (hcl h)
  simpa [OAI.MatroidProphet.Pivots.keptOccurrences] using hnotPrefix

/-- If two interleavings preserve the same order of old occurrences and retain exactly the same
movable occurrences, then they retain exactly the same old occurrences. This is the fixed-movable
set reconstruction principle used to count second-stream bases. -/
theorem retained_old_eq_of_movable_eq
    {α : Type*} [Fintype α] [DecidableEq α] {r q : ℕ}
    (M : Matroid α) (b : ℕ → α) (a : Fin q → α)
    (time₁ time₂ : Occurrence r q → ℕ)
    (hground₁ : ∀ o : Occurrence r q, occurrenceLabel b a o ∈ M.E)
    (hground₂ : ∀ o : Occurrence r q, occurrenceLabel b a o ∈ M.E)
    (htime₁ : Function.Injective time₁) (htime₂ : Function.Injective time₂)
    (horder₁ : OldOrdered time₁) (horder₂ : OldOrdered time₂)
    (hMov : ∀ j : Fin q,
      (Sum.inr j ∈ retained M b a time₁ ↔ Sum.inr j ∈ retained M b a time₂)) :
    ∀ i : Fin r,
      (Sum.inl i ∈ retained M b a time₁ ↔ Sum.inl i ∈ retained M b a time₂) := by
  classical
  let label : Occurrence r q → α := occurrenceLabel b a
  have aux : ∀ k, ∀ i : Fin r, i.val = k →
      (Sum.inl i ∈ retained M b a time₁ ↔ Sum.inl i ∈ retained M b a time₂) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik
      have hctx :
          {o : Occurrence r q | o ∈ retained M b a time₁ ∧
            (match o with | Sum.inl j => j.val < i.val | Sum.inr _ => True)} =
          {o : Occurrence r q | o ∈ retained M b a time₂ ∧
            (match o with | Sum.inl j => j.val < i.val | Sum.inr _ => True)} := by
        ext o
        cases o with
        | inl j =>
          simp only [Set.mem_setOf_eq]
          constructor
          · rintro ⟨hj, hlt⟩
            have hltk : j.val < k := by simpa [hik] using hlt
            exact ⟨(ih j.val hltk j rfl).mp hj, hlt⟩
          · rintro ⟨hj, hlt⟩
            have hltk : j.val < k := by simpa [hik] using hlt
            exact ⟨(ih j.val hltk j rfl).mpr hj, hlt⟩
        | inr j =>
          simp only [Set.mem_setOf_eq]
          simpa using hMov j
      have himage := congrArg (fun S : Set (Occurrence r q) => label '' S) hctx
      have hc₁ := retained_old_iff_not_closure_retained_context M b a time₁
        hground₁ htime₁ horder₁ i
      have hc₂ := retained_old_iff_not_closure_retained_context M b a time₂
        hground₂ htime₂ horder₂ i
      constructor
      · intro h
        apply hc₂.mpr
        rw [← himage]
        exact hc₁.mp h
      · intro h
        apply hc₁.mpr
        rw [himage]
        exact hc₂.mp h
  intro i
  exact aux i.val i rfl

/-- Retained movable indices in a finite old/movable interleaving. -/
def retainedMovableIndices {r q : ℕ} (J : Finset (Occurrence r q)) : Finset (Fin q) :=
  Finset.univ.filter (fun j => Sum.inr j ∈ J)

/-- The family of retained occurrence sets obtained from injectively-timed interleavings that
preserve the old order. -/
noncomputable def injectiveRetainedFamily {α : Type*} [Fintype α] [DecidableEq α]
    {r q : ℕ} (M : Matroid α) (b : ℕ → α) (a : Fin q → α) :
    Finset (Finset (Occurrence r q)) := by
  classical
  exact Finset.univ.filter (fun J => ∃ time, OldOrdered time ∧
    Function.Injective time ∧ retained M b a time = J)

/-- For fixed old and movable labels, the retained basis family has at most `2^q` members when
times are injective. Each retained movable subset determines the old retained subset. -/
theorem card_injectiveRetainedFamily_le {α : Type*} [Fintype α] [DecidableEq α]
    {r q : ℕ} (M : Matroid α) (b : ℕ → α) (a : Fin q → α)
    (hground : ∀ o : Occurrence r q, occurrenceLabel b a o ∈ M.E) :
    (injectiveRetainedFamily (r := r) M b a).card ≤ 2 ^ q := by
  classical
  let family : Finset (Finset (Occurrence r q)) := injectiveRetainedFamily (r := r) M b a
  calc
    family.card ≤ (Finset.powerset (Finset.univ : Finset (Fin q))).card := by
      apply Finset.card_le_card_of_injOn retainedMovableIndices
      · intro J hJ
        apply Finset.mem_powerset.mpr
        intro j hj
        simp [retainedMovableIndices]
      · intro J hJ K hK hproj
        obtain ⟨t₁, ho₁, hi₁, hJeq⟩ := (Finset.mem_filter.mp hJ).2
        obtain ⟨t₂, ho₂, hi₂, hKeq⟩ := (Finset.mem_filter.mp hK).2
        apply Finset.ext
        intro o
        cases o with
        | inl i =>
          have hMov : ∀ j : Fin q,
              (Sum.inr j ∈ retained M b a t₁ ↔ Sum.inr j ∈ retained M b a t₂) := by
            intro j
            have h := congrArg (fun S : Finset (Fin q) => j ∈ S) hproj
            simpa [retainedMovableIndices, hJeq, hKeq] using h
          have hOld := retained_old_eq_of_movable_eq M b a t₁ t₂
            hground hground hi₁ hi₂ ho₁ ho₂ hMov i
          simpa [hJeq, hKeq] using hOld
        | inr j =>
          have h := congrArg (fun S : Finset (Fin q) => j ∈ S) hproj
          simpa [retainedMovableIndices, hJeq, hKeq] using h
    _ = 2 ^ q := by simp

/-- Retained occurrence families with a fixed core among movable occurrences and all remaining
movable occurrences drawn from a prescribed finite set. -/
noncomputable def constrainedRetainedFamily {α : Type*} [Fintype α] [DecidableEq α]
    {r q : ℕ} (M : Matroid α) (b : ℕ → α) (a : Fin q → α)
    (core extra : Finset (Fin q)) : Finset (Finset (Occurrence r q)) := by
  classical
  exact Finset.univ.filter (fun J => ∃ time, OldOrdered time ∧ Function.Injective time ∧
    retained M b a time = J ∧ core ⊆ retainedMovableIndices J ∧
      retainedMovableIndices J ⊆ core ∪ extra)

/-- If a fixed movable core is always retained and all other retained movable occurrences come
from `extra`, the number of possible retained occurrence sets is at most `2^|extra|`. This is the
fixed-core form needed for second-stream witnesses plus a subset of generators. -/
theorem card_constrainedRetainedFamily_le {α : Type*} [Fintype α] [DecidableEq α]
    {r q : ℕ} (M : Matroid α) (b : ℕ → α) (a : Fin q → α)
    (hground : ∀ o : Occurrence r q, occurrenceLabel b a o ∈ M.E)
    (core extra : Finset (Fin q)) :
    (constrainedRetainedFamily (r := r) M b a core extra).card ≤
      2 ^ (extra \ core).card := by
  classical
  let family : Finset (Finset (Occurrence r q)) :=
    constrainedRetainedFamily (r := r) M b a core extra
  calc
    family.card ≤ (Finset.powerset (extra \ core)).card := by
      apply Finset.card_le_card_of_injOn (fun J => retainedMovableIndices J \ core)
      · intro J hJ
        obtain ⟨t, ho, hi, hJ, hcore, hcover⟩ := (Finset.mem_filter.mp hJ).2
        apply Finset.mem_powerset.mpr
        intro j hj
        have hjT : j ∈ retainedMovableIndices J := (Finset.mem_sdiff.mp hj).1
        have hjnot : j ∉ core := (Finset.mem_sdiff.mp hj).2
        exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp (hcover hjT)).resolve_left hjnot, hjnot⟩
      · intro J hJ K hK hsame
        obtain ⟨t₁, ho₁, hi₁, hJeq, hcore₁, hcover₁⟩ := (Finset.mem_filter.mp hJ).2
        obtain ⟨t₂, ho₂, hi₂, hKeq, hcore₂, hcover₂⟩ := (Finset.mem_filter.mp hK).2
        have hMov : retainedMovableIndices J = retainedMovableIndices K := by
          apply Finset.ext
          intro j
          by_cases hj : j ∈ core
          · simp [hcore₁ hj, hcore₂ hj]
          · have h := congrArg (fun S : Finset (Fin q) => j ∈ S) hsame
            simpa [Finset.mem_sdiff, hj] using h
        have hJset : J = K := by
          apply Finset.ext
          intro o
          cases o with
          | inl i =>
            have hMov' : ∀ j : Fin q,
                (Sum.inr j ∈ retained M b a t₁ ↔ Sum.inr j ∈ retained M b a t₂) := by
              intro j
              have h := congrArg (fun S : Finset (Fin q) => j ∈ S) hMov
              simpa [retainedMovableIndices, hJeq, hKeq] using h
            have hOld := retained_old_eq_of_movable_eq M b a t₁ t₂
              hground hground hi₁ hi₂ ho₁ ho₂ hMov' i
            simpa [hJeq, hKeq] using hOld
          | inr j =>
            have h := congrArg (fun S : Finset (Fin q) => j ∈ S) hMov
            simpa [retainedMovableIndices, hJeq, hKeq] using h
        exact hJset
    _ = 2 ^ (extra \ core).card := by simp

/-- For the two linked joint-residual streams, with `j` generators in the first and `j+z`
movable generator/witness coordinates in the second, the retained-basis-pair factor is at most
`4^(2j+z)`. This is the basis-choice factor in the joint residual count. -/
theorem paired_retainedFamily_card_le
    {α : Type*} [Fintype α] {r j z : ℕ}
    (M₀ M₁ : Matroid α) (b₀ b₁ : ℕ → α)
    (a₀ : Fin j → α) (a₁ : Fin (j + z) → α)
    (hground₀ : ∀ k < r, b₀ k ∈ M₀.E)
    (hground₁ : ∀ k < r, b₁ k ∈ M₁.E) :
    (OAI.MatroidProphet.Pivots.retainedFamily (r := r) M₀ b₀ a₀ ×ˢ
      OAI.MatroidProphet.Pivots.retainedFamily (r := r) M₁ b₁ a₁).card ≤
        4 ^ (2 * j + z) := by
  classical
  rw [Finset.card_product]
  have h₀ := OAI.MatroidProphet.Pivots.card_retainedFamily_arbitrary_old
    M₀ b₀ a₀ hground₀
  have h₁ := OAI.MatroidProphet.Pivots.card_retainedFamily_arbitrary_old
    M₁ b₁ a₁ hground₁
  calc
    (OAI.MatroidProphet.Pivots.retainedFamily (r := r) M₀ b₀ a₀).card *
        (OAI.MatroidProphet.Pivots.retainedFamily (r := r) M₁ b₁ a₁).card ≤
        (4 ^ j) * (4 ^ (j + z)) := Nat.mul_le_mul h₀ h₁
    _ = 4 ^ (2 * j + z) := by
      rw [← Nat.pow_add]
      congr 1
      omega

end TightCorner


