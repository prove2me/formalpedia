-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.srb_neutral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:18:33.278823+00:00
-- url     : https://prove2.me/submissions/7c779640-aaac-45fb-b607-b5dcf51897b4

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem idxOf_map' (σ : α ≃ α) (l : List α) (x : α) :
    List.idxOf (σ x) (l.map σ) = List.idxOf x l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a = x
    · subst h; simp [List.idxOf_cons]
    · have : σ a ≠ σ x := fun e => h (σ.injective e)
      simp [List.idxOf_cons, ih, h, this]

theorem prefers_map (σ : α ≃ α) (l : List α) (x y : α) :
    Prefers (l.map σ) (σ x) (σ y) ↔ Prefers l x y := by
  unfold Prefers
  rw [idxOf_map', idxOf_map']
  simp [σ.injective.eq_iff]
theorem support_map {n : ℕ} (σ : α ≃ α) (R : Profile α n) (x y : α) :
    support (fun i => (R i).map σ) (σ x) (σ y) = support R x y := by
  unfold support; simp only [prefers_map]

theorem beats_map {n : ℕ} (σ : α ≃ α) (R : Profile α n) (x y : α) :
    Beats (fun i => (R i).map σ) (σ x) (σ y) ↔ Beats R x y := by
  unfold Beats; rw [support_map, support_map]

theorem dom_map {n : ℕ} (σ : α ≃ α) (R : Profile α n) (A D : Finset α) :
    IsDominant (fun i => (R i).map σ) (A.map σ.toEmbedding) (D.map σ.toEmbedding) ↔
      IsDominant R A D := by
  unfold IsDominant
  simp only [Finset.map_nonempty, Finset.map_subset_map, Finset.mem_map_equiv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx y hy hyD => ?_⟩
    have := h3 (σ x) (by simpa using hx) (σ y) (by simpa using hy) (by simpa using hyD)
    exact (beats_map σ R x y).1 this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx y hy hyD => ?_⟩
    have := h3 (σ.symm x) (by simpa using hx) (σ.symm y) (by simpa using hy) (by simpa using hyD)
    have := (beats_map σ R _ _).2 this
    simpa using this

theorem smith_map {n : ℕ} (σ : α ≃ α) (R : Profile α n) (A : Finset α) :
    smith (fun i => (R i).map σ) (A.map σ.toEmbedding) = (smith R A).map σ.toEmbedding := by
  ext z
  obtain ⟨x, rfl⟩ := σ.surjective z
  simp only [smith, Finset.mem_filter, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    Finset.mem_powerset]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h D hD hdom
    have := h (D.map σ.toEmbedding) (by simpa using hD) ((dom_map σ R A D).2 hdom)
    simpa using this
  · intro h D hD hdom
    have hD' : D.map σ.symm.toEmbedding ⊆ A := by
      intro w hw
      simp only [Finset.mem_map_equiv] at hw
      have := hD hw
      simpa using this
    have hdom' : IsDominant R A (D.map σ.symm.toEmbedding) := by
      rw [← dom_map σ R A]
      convert hdom using 2 <;> ext w <;> simp
    have := h _ hD' hdom'
    simpa using this

theorem top_map (σ : α ≃ α) (l : List α) (S : Finset α) :
    top (l.map σ) (S.map σ.toEmbedding) = (top l S).map σ := by
  unfold top
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a ∈ S <;> simp [List.find?_cons, h, ih]

theorem solution {n : ℕ} {A : Finset α} {R : Profile α n} (σ : α ≃ α) (x : α) :
    srb (fun i => (R i).map σ) (A.map σ.toEmbedding) (σ x) = srb R A x := by
  unfold srb topCount
  rw [smith_map]
  simp only [top_map]
  congr 3
  ext i
  simp [Option.map_eq_some_iff, σ.injective.eq_iff]
