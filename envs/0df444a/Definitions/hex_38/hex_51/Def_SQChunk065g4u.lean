-- Prove2me | Definitions.hex_38.hex_51.Def_SQChunk065g4u
-- name    : SQChunk065g4u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:43:27.790458+00:00
-- url     : https://prove2.me/theorems/385101ff-ed74-5d2e-99aa-371bc360c69b
-- title:
--   SQChunk065g4u
-- statement:
--   SQChunk065g4u is a chunk in the square-exponent development, successor of the published SQChunk065g3u chunk. It bounds the number of ordinary keys at a cell.

import Definitions.hex_13.hex_15.Def_SQChunk065g2
import Definitions.hex_1c.hex_c5.Def_SQChunk065g3u

set_option autoImplicit false

/-!
# Bounding the number of ordinary keys at a cell

A fresh private state becomes local to the departure cell. The only
non-collector allowed to carry keys from elsewhere is the current
mover. Its number of nonlocal keys grows linearly in its crossing
count, independently of the number of untouched auxiliary marks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U L : ℕ}
  {s s' : Stage F r t T V E X}

def visits (s : Stage F r t T V E X) (v : V) := ∑ e ∈ s.edges v, s.hits e

def loadLimit (U L : ℕ) := (U + 1) * (L + 2) + 1

private def Watch (L : ℕ) (home : Finset (V ⊕ ℕ)) (tag : Tag V T) :=
  tag.role ≠ .collector → (tag.reads \ home).card ≤ tag.role.clock * (L + 2)

def Load (s : Stage F r t T V E X) (U L : ℕ) : Prop :=
  ∃ home : TraceSet V,
    (∀ v, (home v).card ≤ s.visits v + 1) ∧
    (∀ v, (s.footprint v).card ≤ s.visits v * loadLimit U L + 1) ∧
    ∀ v, ∀ a ∈ (s.scene.cell v).stations, Watch L (home v) a.label

variable {home home' : Finset (V ⊕ ℕ)} {a b : Tag V T}

private theorem Watch.mono (h : Watch L home a) (hh : home ⊆ home') : Watch L home' a :=
  fun hn => (card_le_card (sdiff_subset_sdiff (Subset.refl _) hh)).trans (h hn)

private theorem Watch.merge (ha : Watch L home a) (hb : Watch L home b)
    (h : a.role.clock = 0) : Watch L home (a.join b) := by
  by_cases hn : a.role = .collector
  · simp [Watch, Tag.join, hn]
  have he : a.reads \ home = ∅ := card_eq_zero.mp (by simpa [h] using ha hn)
  have hs : (a.reads ∪ b.reads) \ home = b.reads \ home := by
    ext x
    have h := sdiff_eq_empty_iff_subset.mp he
    simp only [mem_sdiff, mem_union]
    grind
  simpa only [Watch, Tag.join, hn, ↓reduceIte, hs] using hb

private theorem Watch.size (h : Watch L home a) (hn : a.role ≠ .collector)
    (hh : home.card ≤ L + 1) : a.reads.card + 1 ≤ (a.role.clock + 1) * (L + 2) := by
  have he : a.reads ⊆ (a.reads \ home) ∪ home := by intro x hx; simp [hx]
  have := (card_le_card he).trans (card_union_le _ _)
  have := h hn
  rw [add_mul, one_mul]
  omega

theorem init_load {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (hc : s.Controls keys ext) (hi : ∀ v, s.footprint v = {Sum.inl v}) : s.Load U L := by
  refine ⟨s.footprint, fun v => ?_, fun v => ?_, fun v a ha _ => ?_⟩
  · simp [hi]
  · simp [hi]
  · simp [sdiff_eq_empty_iff_subset.mpr (hc v a ha).within]

variable [Field F]

theorem Step.load (h : Step P g H U s s') (hc : s.Load U L)
    (hvis : ∀ v, s.visits v ≤ L) : s'.Load U L := by
  obtain ⟨pool, hp, hseen, hw⟩ := hc
  have visits' (v) : s'.visits v = ∑ e ∈ s.edges v, s'.hits e := by rw [visits, h.edges_eq]
  cases h with
  | perm v ls hs =>
    refine ⟨pool, fun z => ?_, fun z => ?_, all_put hw (fun a ha => hw v a (hs.mem_iff.mpr ha))⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
  | expire v c u hv =>
    refine ⟨pool, fun z => ?_, fun z => ?_, ?_⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
    · refine all_put (Q := fun z a => Watch L (pool z) a.label)
        (c := c.insert {u with label := {u.label with role := .collector}}) hw ?_
      have h := hw v
      rw [hv] at h
      simp only [Cell.insert, List.forall_mem_cons] at h ⊢
      exact ⟨fun hn => (hn rfl).elim, h.2⟩
  | merge v c a b n hv ha ready j q hq bound =>
    refine ⟨pool, fun z => ?_, fun z => ?_, ?_⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
    · refine all_put (Q := fun z a => Watch L (pool z) a.label) hw ?_
      have h := hw v
      rw [hv] at h
      simp only [Cell.insert, List.forall_mem_cons] at h ⊢
      exact ⟨h.1.merge h.2.1 (ready.1 a (by simp)), h.2.2⟩
  | cross v w j A B u a S i n hv hw' ne he hh ha hn ready =>
    let s₁ := s.advance a v w j A B S i
    let next := update pool v (insert (.inr s.hidden.length) (pool v))
    have inc (z : V) : s₁.visits z = s.visits z + if j ∈ s.edges z then 1 else 0 := by
      rw [visits']
      have e (k) : s₁.hits k = s.hits k + if k = j then 1 else 0 := by
        by_cases h : k = j <;> simp [s₁, advance, h]
      change (∑ k ∈ s.edges z, s₁.hits k) = _
      simp only [e, sum_add_distrib, sum_ite_eq', visits]
    have near (z : V) (hz : z = v ∨ z = w) : s₁.visits z = s.visits z + 1 := by
      rw [inc, if_pos]
      rcases hz with rfl|rfl
      · simp [edges, hv, Socket.plug, Cell.insert]
      · simp [edges, hw', Socket.plug]
    have mono (z : V) : s.visits z ≤ s₁.visits z := by rw [inc]; omega
    have hu := (hw v u (by simp [hv, Cell.insert])).size (by simp [ha])
      ((hp v).trans (Nat.add_le_add_right (hvis v) 1))
    have hu' : u.label.reads.card + 1 ≤ loadLimit U L := by
      rw [ha, Role.clock] at hu
      unfold loadLimit
      exact hu.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hn.le)).trans (Nat.le_succ _))
    change s₁.Load U L
    refine ⟨next, ?_, ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z; dsimp only [next]; rw [update_self, near v (.inl rfl)]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right (hp v) 1)
      · dsimp only [next]; rw [update_of_ne hz]
        exact (hp z).trans (Nat.add_le_add_right (mono z) 1)
    · intro z
      change (carry _ _ _ v w z).card ≤ _
      unfold carry
      split_ifs with hz
      · rw [near z hz, add_mul, one_mul]
        have h₀ := card_insert_le (Sum.inr s.hidden.length) (s.footprint z ∪ u.label.reads)
        have h₁ := card_union_le (s.footprint z) u.label.reads
        have h₂ := hseen z
        omega
      · exact (hseen z).trans (by gcongr; exact mono z)
    · refine all_advance hv hw' (Q := fun z x => Watch L (next z) x.label) ?_ ?_ ?_
      · intro z x hx
        refine (hw z x hx).mono ?_
        by_cases h : z = v <;> simp [next, h]
      · change Watch L (next v) (Tag.leave _)
        have he : {Sum.inr s.hidden.length} ⊆ next v := by simp [next]
        simp [Watch, Tag.leave, sdiff_eq_empty_iff_subset.mpr he]
      · intro _
        change ((insert (Sum.inr s.hidden.length) u.label.reads) \ next w).card ≤ _
        exact ((card_le_card sdiff_subset).trans (card_insert_le _ _)).trans hu

theorem Reach.footprint_bound (h : s.Reach P g H U s') (hc : s.Load U L)
    (hvis : ∀ a, s.Reach P g H U a → ∀ v, a.visits v ≤ L) (v : V) :
    (s'.footprint v).card ≤ L * loadLimit U L + 1 := by
  have hs : s'.Load U L := by
    induction h with
    | refl => exact hc
    | tail h step ih => exact step.load ih (hvis _ h)
  exact (hs.choose_spec.2.1 v).trans (by gcongr; exact hvis _ h _)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end


