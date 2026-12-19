-- Prove2me | Definitions.hex_10.hex_86.Def_P06_DominantStubExactCoverModel
-- name    : P06_DominantStubExactCoverModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:49:14.459963+00:00
-- url     : https://prove2.me/theorems/108682ee-fb96-5f30-987d-a25b4c642938
-- title:
--   Dominant indexed old-stub schedule
-- statement:
--   The indexed old occurrences of a profile, the split between a designated variable's local slots and all other stubs, and an event-level exact-cover equivalence for an injective matching. Pair endpoint roles and unmatched singleton slots are explicitly distinguished.
-- source:
--   Standalone finite-combinatorial dominant branch, proving existence from the profile capacity condition and exact event semantics.

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-- Original-index-labelled old occurrence stubs. -/
abbrev IndexedOldStub (profile : List Nat) :=
  Σ v : Fin profile.length, Fin (profile.get v)

/-- A schedule event is either one endpoint of a matched pair (the Boolean
marks its source or its matched target) or an unmatched target stub, which is
a singleton. -/
abbrev ScheduleEntries (α : Type) (d : Nat) (f : α → Fin d) :=
  Sum (α × Bool) {b : Fin d // ∀ a, f a ≠ b}

/-- Split all indexed old stubs into those outside the designated dominant
variable and the dominant variable's local occurrence slots. -/
noncomputable def dominantStubSplitEquiv
    (profile : List Nat) (a : Fin profile.length) :
    Sum {s : IndexedOldStub profile // s.1 ≠ a} (Fin (profile.get a)) ≃
      IndexedOldStub profile := by
  classical
  refine
    { toFun := fun x =>
        match x with
        | .inl s => s.1
        | .inr k => ⟨a, k⟩
      invFun := fun s =>
        if h : s.1 = a then
          .inr (Fin.cast (congrArg profile.get h) s.2)
        else
          .inl ⟨s, h⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    cases x with
    | inl s => simp [s.property]
    | inr k => simp
  · intro s
    by_cases h : s.1 = a
    · cases h
      simp
    · simp [h]

/-- Split all source stubs and target slots into matched endpoints and the
complementary singleton slots. Injectivity makes the matched target endpoint
unique. -/
noncomputable def dominantScheduleEquiv
    {α : Type} (d : Nat) (f : α → Fin d)
    (hf : Function.Injective f) :
    Sum α (Fin d) ≃ ScheduleEntries α d f := by
  classical
  refine
    { toFun := fun x =>
        match x with
        | .inl a => .inl (a, false)
        | .inr b =>
            if h : ∃ a, f a = b then .inl (Classical.choose h, true)
            else .inr ⟨b, fun a hab => h ⟨a, hab⟩⟩
      invFun := fun x =>
        match x with
        | .inl (a, false) => .inl a
        | .inl (a, true) => .inr (f a)
        | .inr b => .inr b.1
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    cases x with
    | inl a => rfl
    | inr b =>
        by_cases h : ∃ a, f a = b
        · have hspec := Classical.choose_spec h
          simp [h, hspec]
        · simp [h]
  · intro x
    cases x with
    | inl a =>
        cases a with
        | mk a side =>
            cases side with
            | false => rfl
            | true =>
                have h : ∃ x, f x = f a := ⟨a, rfl⟩
                have hchoose : Classical.choose h = a :=
                  hf (Classical.choose_spec h)
                simp [h, hchoose]
    | inr b =>
        simp
        exact b.property

/-- The indexed profile schedule obtained by combining the old-stub split
with the matching event decomposition. -/
noncomputable def dominantProfileScheduleEquiv
    (profile : List Nat) (a : Fin profile.length)
    (f : {s : IndexedOldStub profile // s.1 ≠ a} → Fin (profile.get a))
    (hf : Function.Injective f) :
    IndexedOldStub profile ≃
      ScheduleEntries {s : IndexedOldStub profile // s.1 ≠ a}
        (profile.get a) f :=
  (dominantStubSplitEquiv profile a).symm.trans
    (dominantScheduleEquiv (profile.get a) f hf)
/-- Pointwise semantics of the profile-level event schedule. Every source
stub has a source endpoint, matched dominant slots have the unique target
endpoint, and unmatched dominant slots are singleton events. -/
def DominantProfileScheduleSpec
    (profile : List Nat) (a : Fin profile.length)
    (f : {s : IndexedOldStub profile // s.1 ≠ a} → Fin (profile.get a))
    (hf : Function.Injective f) : Prop :=
  (∀ s : {s : IndexedOldStub profile // s.1 ≠ a},
    dominantProfileScheduleEquiv profile a f hf s.1 = Sum.inl (s, false)) ∧
  (∀ s : {s : IndexedOldStub profile // s.1 ≠ a},
    (dominantProfileScheduleEquiv profile a f hf).symm
      (Sum.inl (s, false)) = s.1) ∧
  (∀ s : {s : IndexedOldStub profile // s.1 ≠ a},
    (dominantProfileScheduleEquiv profile a f hf).symm
      (Sum.inl (s, true)) = ⟨a, f s⟩) ∧
  (∀ k (h : ∃ s : {s : IndexedOldStub profile // s.1 ≠ a}, f s = k),
    dominantProfileScheduleEquiv profile a f hf ⟨a, k⟩ =
      Sum.inl (Classical.choose h, true)) ∧
  (∀ k (h : ∃ s : {s : IndexedOldStub profile // s.1 ≠ a}, f s = k)
      (s : {s : IndexedOldStub profile // s.1 ≠ a}), f s = k →
        s = Classical.choose h) ∧
  (∀ k (h : ∀ s : {s : IndexedOldStub profile // s.1 ≠ a}, f s ≠ k),
    dominantProfileScheduleEquiv profile a f hf ⟨a, k⟩ =
      Sum.inr ⟨k, h⟩) ∧
  (∀ k (h : ∀ s : {s : IndexedOldStub profile // s.1 ≠ a}, f s ≠ k),
    (dominantProfileScheduleEquiv profile a f hf).symm
      (Sum.inr ⟨k, h⟩) = ⟨a, k⟩)


