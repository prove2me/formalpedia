-- Prove2me | solution 1 for ThomasseCharbit.weightedDegree_substitution
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-01T06:06:48.503177+00:00
-- url     : https://prove2.me/submissions/3a607f8b-d439-43ea-b900-e78257d96017

import Mathlib

set_option autoImplicit false

theorem solution {I : Type} {W : I → Type} [Fintype I] [∀ i, Fintype (W i)] [DecidableEq I]
    (s : ℝ) (outer : I → I → Bool) (loopless : ∀ i, outer i i = false)
    (inner : ∀ i, W i → W i → Bool) :
    let bound (X : Type) [Fintype X] (arc : X → X → Bool) : Prop :=
      ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → ∃ x,
        s * (∑ y, if arc y x then w y else 0) + w x ≤ ∑ y, w y
    let expanded (u v : Σ i, W i) : Bool :=
      if h : u.1 = v.1 then inner v.1 (cast (congrArg W h) u.2) v.2 else outer u.1 v.1
    bound I outer → (∀ i, bound (W i) (inner i)) → bound (Σ i, W i) expanded := by
  classical
  intro bound expanded ho hi w hw
  let mass (i : I) : ℝ := ∑ z : W i, w ⟨i, z⟩
  obtain ⟨i, hout⟩ := ho mass (fun i => Finset.sum_nonneg (fun z _ => hw ⟨i, z⟩))
  obtain ⟨x, hin⟩ := hi i (fun z => w ⟨i, z⟩) (fun z => hw ⟨i, z⟩)
  refine ⟨⟨i, x⟩, ?_⟩
  let internal : ℝ := ∑ z : W i, if inner i z x then w ⟨i, z⟩ else 0
  have block (j : I) :
      (∑ z : W j, if expanded ⟨j,z⟩ ⟨i,x⟩ then w ⟨j,z⟩ else 0) =
      (if outer j i then mass j else 0) + (if j = i then internal else 0) := by
    by_cases h : j = i
    · subst j
      simp [expanded, loopless, internal]
    · cases hb : outer j i <;> simp [expanded, h, hb, mass]
  have splitMass :
      (∑ u : Σ j, W j, if expanded u ⟨i,x⟩ then w u else 0) =
      (∑ j, if outer j i then mass j else 0) + internal := by
    rw [Fintype.sum_sigma]
    simp_rw [block]
    rw [Finset.sum_add_distrib]
    simp
  rw [splitMass, Fintype.sum_sigma]
  change s * (∑ j, if outer j i then mass j else 0) + mass i ≤ ∑ j, mass j at hout
  change s * internal + w ⟨i, x⟩ ≤ mass i at hin
  change s * ((∑ j, if outer j i then mass j else 0) + internal) + w ⟨i,x⟩ ≤ ∑ j, mass j
  linarith
