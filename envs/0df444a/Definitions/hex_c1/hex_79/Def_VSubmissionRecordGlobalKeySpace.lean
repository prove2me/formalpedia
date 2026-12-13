-- Prove2me | Definitions.hex_c1.hex_79.Def_VSubmissionRecordGlobalKeySpace
-- name    : VSubmissionRecordGlobalKeySpace
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:34:30.988599+00:00
-- url     : https://prove2.me/theorems/c17966cb-0587-5113-ba5b-5d7fa86cb6b6
-- title:
--   Van der Waerden module Submission.Record.GlobalKeySpace
-- statement:
--   Module `Submission.Record.GlobalKeySpace` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_2b.hex_91.Def_VSubmissionRecordShortPeriodEvents
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

/-- One finite key space shared by all progressions whose positions lie in a
fixed finite ambient point space. Unlike `FiniteKeyImage key`, this does not
depend on a particular progression. -/
abbrev GlobalKeySpace {X Raw : Type*} [Fintype X] [DecidableEq Raw]
    (g : X → Raw) := {a : Raw // a ∈ Finset.univ.image g}

def globalKeyOf {X Raw : Type*} [Fintype X] [DecidableEq Raw]
    (g : X → Raw) (x : X) : GlobalKeySpace g :=
  ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩

/-- Global and progression-local encodings of ambient keys have exactly the
same equality relation. This lets geometric collision certificates proved in
a local image key space be applied to signatures sharing one global key space. -/
theorem globalKeyOf_eq_iff_finiteKeyOf_eq
    {X Raw : Type*} [Fintype X] [DecidableEq Raw] {k : ℕ}
    (g : X → Raw) (point : Fin k → X) (i j : Fin k) :
    globalKeyOf g (point i) = globalKeyOf g (point j) ↔
      finiteKeyOf (fun i => g (point i)) i = finiteKeyOf (fun i => g (point i)) j := by
  constructor
  · intro h
    have hr : g (point i) = g (point j) := congrArg Subtype.val h
    apply Subtype.ext
    exact hr
  · intro h
    have hr : g (point i) = g (point j) := congrArg Subtype.val h
    apply Subtype.ext
    exact hr

def globalKeyWord {X Raw : Type*} [Fintype X] [DecidableEq Raw]
    {k : ℕ} (g : X → Raw) (point : Fin k → X) :
    Fin k → GlobalKeySpace g := fun i => globalKeyOf g (point i)

/-- Extend a progression-local flip assignment to the shared ambient key
space, preserving its values on every key used by the progression. -/
noncomputable def extendFiniteKeyAssignment
    {X Raw : Type*} [Fintype X] [DecidableEq Raw] {k : ℕ}
    (g : X → Raw) (point : Fin k → X)
    (ξ : FiniteKeyImage (fun i => g (point i)) → Bool) : GlobalKeySpace g → Bool :=
  fun a => if h : ∃ i, g (point i) = a.val then
    ξ (finiteKeyOf (fun i => g (point i)) (Classical.choose h)) else false

theorem extendFiniteKeyAssignment_on_point
    {X Raw : Type*} [Fintype X] [DecidableEq Raw] {k : ℕ}
    (g : X → Raw) (point : Fin k → X)
    (ξ : FiniteKeyImage (fun i => g (point i)) → Bool) (i : Fin k) :
    extendFiniteKeyAssignment g point ξ (globalKeyOf g (point i)) =
      ξ (finiteKeyOf (fun i => g (point i)) i) := by
  classical
  unfold extendFiniteKeyAssignment
  split
  · rename_i h
    apply congrArg ξ
    apply Subtype.ext
    exact Classical.choose_spec h
  · rename_i h
    exact (h ⟨i, rfl⟩).elim

/-- Restrict an assignment on the shared ambient key space to the keys used
by one progression. -/
noncomputable def restrictGlobalKeyAssignment
    {X Raw : Type*} [Fintype X] [DecidableEq Raw] {k : ℕ}
    (g : X → Raw) (point : Fin k → X)
    (ξ : GlobalKeySpace g → Bool) :
    FiniteKeyImage (fun i => g (point i)) → Bool := fun a =>
      ξ ⟨a.val, by
        obtain ⟨i, hi⟩ := Finset.mem_image.mp a.property
        exact Finset.mem_image.mpr ⟨point i, Finset.mem_univ _, hi.2⟩⟩

@[simp] theorem restrictGlobalKeyAssignment_finiteKeyOf
    {X Raw : Type*} [Fintype X] [DecidableEq Raw] {k : ℕ}
    (g : X → Raw) (point : Fin k → X)
    (ξ : GlobalKeySpace g → Bool) (i : Fin k) :
    restrictGlobalKeyAssignment g point ξ
      (finiteKeyOf (fun i => g (point i)) i) =
        ξ (globalKeyOf g (point i)) := by
  apply congrArg ξ
  apply Subtype.ext
  rfl

/-- Two finite image families have equal cardinality when their values have
exactly the same equality relation on the parameter set. -/
noncomputable def finsetImageEquiv {A B C : Type*} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] (s : Finset A) (f : A → B) (g : A → C)
    (hrel : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    {b : B // b ∈ s.image f} ≃ {c : C // c ∈ s.image g} := by
  classical
  let preF : {b : B // b ∈ s.image f} → A := fun x =>
    Classical.choose (Finset.mem_image.mp x.2)
  have preF_spec (x : {b : B // b ∈ s.image f}) :
      preF x ∈ s ∧ f (preF x) = x.1 :=
    Classical.choose_spec (Finset.mem_image.mp x.2)
  let preG : {c : C // c ∈ s.image g} → A := fun y =>
    Classical.choose (Finset.mem_image.mp y.2)
  have preG_spec (y : {c : C // c ∈ s.image g}) :
      preG y ∈ s ∧ g (preG y) = y.1 :=
    Classical.choose_spec (Finset.mem_image.mp y.2)
  refine {
    toFun := fun x => ⟨g (preF x), Finset.mem_image.mpr ⟨preF x, (preF_spec x).1, rfl⟩⟩
    invFun := fun y => ⟨f (preG y), Finset.mem_image.mpr ⟨preG y, (preG_spec y).1, rfl⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    let y : {c : C // c ∈ s.image g} :=
      ⟨g (preF x), Finset.mem_image.mpr ⟨preF x, (preF_spec x).1, rfl⟩⟩
    apply Subtype.ext
    have hg : g (preF x) = g (preG y) := (preG_spec y).2.symm
    have hf := (hrel (preF x) (preF_spec x).1 (preG y) (preG_spec y).1).2 hg
    calc
      f (preG y) = f (preF x) := hf.symm
      _ = x.1 := (preF_spec x).2
  · intro y
    let x : {b : B // b ∈ s.image f} :=
      ⟨f (preG y), Finset.mem_image.mpr ⟨preG y, (preG_spec y).1, rfl⟩⟩
    apply Subtype.ext
    have hf : f (preG y) = f (preF x) := (preF_spec x).2.symm
    have hg := (hrel (preG y) (preG_spec y).1 (preF x) (preF_spec x).1).1 hf
    calc
      g (preF x) = g (preG y) := hg.symm
      _ = y.1 := (preG_spec y).2

theorem globalKeyWord_image_card_eq {A X Raw : Type*} [Fintype X]
    [DecidableEq Raw] {k : ℕ} (params : Finset A) (point : A → Fin k → X)
    (g : X → Raw) :
    (params.image fun a i => g (point a i)).card =
      (params.image fun a => globalKeyWord g (point a)).card := by
  classical
  have hrel (a : A) (ha : a ∈ params) (b : A) (hb : b ∈ params) :
      (fun i => g (point a i)) = (fun i => g (point b i)) ↔
      globalKeyWord g (point a) = globalKeyWord g (point b) := by
    constructor
    · intro h
      funext i
      apply Subtype.ext
      exact congrFun h i
    · intro h
      funext i
      exact congrArg Subtype.val (congrFun h i)
  have he := finsetImageEquiv params (fun a i => g (point a i))
    (fun a => globalKeyWord g (point a)) hrel
  have hc := Fintype.card_congr he
  simpa only [Fintype.card_coe] using hc

theorem globalKeyWord_fiber_card_eq {X Raw : Type*} [Fintype X]
    [DecidableEq Raw] {k : ℕ} (g : X → Raw) (point : Fin k → X)
    (a : GlobalKeySpace g) :
    (Finset.univ.filter fun i => globalKeyOf g (point i) = a).card =
      (Finset.univ.filter fun i => g (point i) = a.val).card := by
  classical
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem globalKeyWord_fiber_card_le_two {X Raw : Type*} [Fintype X]
    [DecidableEq Raw] {k : ℕ} (g : X → Raw) (point : Fin k → X)
    (hmult : ∀ a, (Finset.univ.filter fun i => g (point i) = a).card ≤ 2) :
    ∀ a : GlobalKeySpace g,
      (Finset.univ.filter fun i => globalKeyOf g (point i) = a).card ≤ 2 := by
  intro a
  rw [globalKeyWord_fiber_card_eq]
  exact hmult a.val

end OAI.QuantitativeVanDerWaerden


