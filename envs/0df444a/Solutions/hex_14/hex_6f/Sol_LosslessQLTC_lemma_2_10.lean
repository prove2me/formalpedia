-- Prove2me | solution 1 for LosslessQLTC.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:18:06.658479+00:00
-- url     : https://prove2.me/submissions/b3e49c93-3ae4-4e48-86a2-189815ea6c21

import Mathlib
import Definitions.hex_a9.hex_2f.Def_LosslessQLTC_Level

open LosslessQLTC

lemma lemma_2_10_card_up {k : ℕ} (X : SquareComplex k) {x y : X.Vtx} (h : X.up x y) :
    (X.type y).card = (X.type x).card + 1 := by
  obtain ⟨i, hi, hy⟩ := X.up_type h
  rw [hy, Finset.card_insert_of_notMem hi]

lemma lemma_2_10_key {k : ℕ} (X : SquareComplex k) (n : ℕ) (u w : X.Vtx) (c : ZMod 2) :
    (∑ v : Level X n, if X.up u v.1 ∧ X.up v.1 w then c else 0) = 0 := by
  classical
  rw [← Finset.sum_filter]
  have hex : ∀ v : Level X n, X.up u v.1 ∧ X.up v.1 w → ∃! b', X.Square w v.1 b' u :=
    fun v hv => X.complete_middle hv.1 hv.2
  let g : ∀ v ∈ Finset.univ.filter (fun v : Level X n => X.up u v.1 ∧ X.up v.1 w), Level X n :=
    fun v hv => ⟨(hex v (Finset.mem_filter.1 hv).2).exists.choose, by
      have hs := (hex v (Finset.mem_filter.1 hv).2).exists.choose_spec
      rw [lemma_2_10_card_up X (X.square_up hs).2.1, ← v.2,
        lemma_2_10_card_up X (Finset.mem_filter.1 hv).2.1]⟩
  have hg : ∀ v hv, X.Square w v.1 (g v hv).1 u := fun v hv =>
    (hex v (Finset.mem_filter.1 hv).2).exists.choose_spec
  have g_mem : ∀ v hv, g v hv ∈ Finset.univ.filter
      (fun v : Level X n => X.up u v.1 ∧ X.up v.1 w) := fun v hv =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (X.square_up (hg v hv)).2.1,
      (X.square_up (hg v hv)).2.2.2⟩
  refine Finset.sum_involution g (fun _ _ => by
      generalize c = c; revert c; decide) (fun v hv _ heq => ?_) g_mem (fun v hv => ?_)
  · have := X.square_type (hg v hv)
    rw [heq] at this
    exact this rfl
  · apply Subtype.ext
    have h1 := hg (g v hv) (g_mem v hv)
    have h2 := X.square_symm (hg v hv)
    exact (hex (g v hv) (Finset.mem_filter.1 (g_mem v hv)).2).unique h1 h2

theorem solution {k : ℕ} (X : SquareComplex k) (q : ℕ) (hq : q + 2 ≤ k) :
    partialMap X q ∘ₗ partialMap X (q + 1) = 0 ∧ delta X (q + 1) ∘ₗ delta X q = 0 := by
  constructor
  · refine LinearMap.ext fun f => funext fun u => ?_
    show (∑ v : Level X (q + 1), if X.up u.1 v.1 then
      (∑ w : Level X (q + 2), if X.up v.1 w.1 then f w else 0) else 0) = 0
    have h1 : ∀ v : Level X (q + 1), (if X.up u.1 v.1 then
        (∑ w : Level X (q + 2), if X.up v.1 w.1 then f w else 0) else 0) =
        ∑ w : Level X (q + 2), if X.up u.1 v.1 ∧ X.up v.1 w.1 then f w else 0 := by
      intro v; by_cases h : X.up u.1 v.1 <;> simp [h]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    exact Finset.sum_eq_zero fun w _ => lemma_2_10_key X (q + 1) u.1 w.1 (f w)
  · refine LinearMap.ext fun f => funext fun w => ?_
    show (∑ v : Level X (q + 1), if X.up v.1 w.1 then
      (∑ u : Level X q, if X.up u.1 v.1 then f u else 0) else 0) = 0
    have h1 : ∀ v : Level X (q + 1), (if X.up v.1 w.1 then
        (∑ u : Level X q, if X.up u.1 v.1 then f u else 0) else 0) =
        ∑ u : Level X q, if X.up u.1 v.1 ∧ X.up v.1 w.1 then f u else 0 := by
      intro v; by_cases h : X.up v.1 w.1 <;> simp [h]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    exact Finset.sum_eq_zero fun u _ => lemma_2_10_key X (q + 1) u.1 w.1 (f u)
