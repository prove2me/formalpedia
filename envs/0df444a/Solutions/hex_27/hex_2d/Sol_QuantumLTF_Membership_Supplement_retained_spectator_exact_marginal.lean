-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.retained_spectator_exact_marginal
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:17:43.229471+00:00
-- url     : https://prove2.me/submissions/1f0f61b5-db6d-487b-872f-513a7b71e6d3

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution {T D G X Q : Type*} [Fintype T] [Fintype D] [Fintype G] [Nonempty T] [DecidableEq T] [DecidableEq X]
    (embed : T × D ↪ G) (x : T → X) (c : T → ℂ) (inactive : D → ℂ) (prepared : Q → ℂ)
    (normInactive : ∑ d, Complex.normSq (inactive d) = 1)
    (out : G → X → Q → ℂ)
    (onRange : ∀ t d v q, out (embed (t,d)) v q =
      if v = x t then c t * inactive d * prepared q else 0)
    (offRange : ∀ g, g ∉ Set.range embed → ∀ v q, out g v q = 0) :
    ∃ (label : G → T) (amp : G → ℂ),
      (∀ t, (∑ g, if label g = t then Complex.normSq (amp g) else 0) = Complex.normSq (c t)) ∧
      ∀ g v q, out g v q = if v = x (label g) then amp g * prepared q else 0 := by
  classical
  let relabel (g : G) (h : g ∈ Set.range embed) : T × D := Classical.choose h
  have hr (g : G) (h : g ∈ Set.range embed) : embed (relabel g h) = g := Classical.choose_spec h
  have hl (t : T) (d : D) (h : embed (t,d) ∈ Set.range embed) :
      relabel (embed (t,d)) h = (t,d) := embed.injective (hr _ h)
  let label (g : G) := if h : g ∈ Set.range embed then (relabel g h).1 else Classical.choice inferInstance
  let amp (g : G) := if h : g ∈ Set.range embed then c (relabel g h).1 * inactive (relabel g h).2 else 0
  have hlabel (t : T) (d : D) : label (embed (t,d)) = t := by
    have H : embed (t,d) ∈ Set.range embed := ⟨_,rfl⟩
    simp [label,H,hl]
  have hamp (t : T) (d : D) : amp (embed (t,d)) = c t * inactive d := by
    have H : embed (t,d) ∈ Set.range embed := ⟨_,rfl⟩
    simp [amp,H,hl]
  refine ⟨label,amp,?_,?_⟩
  · intro t
    let W (g : G) : ℝ := if label g = t then Complex.normSq (amp g) else 0
    have hW (g : G) (hg : g ∉ Set.range embed) : W g = 0 := by simp only [W,amp,dif_neg hg,Complex.normSq_zero,ite_self]
    change ∑ g, W g = _
    calc
      _ = ∑ z : T × D, W (embed z) := by
        calc
          _ = ∑ g ∈ (Finset.univ : Finset (T × D)).map embed, W g := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro g _ hg
            apply hW
            rintro ⟨z,rfl⟩
            exact hg (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩)
          _ = _ := Finset.sum_map _ _ _
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [W,hlabel,hamp,Complex.normSq_mul]
        have eq (a : T) : (∑ d : D, if a = t then Complex.normSq (c a) * Complex.normSq (inactive d) else 0) =
            if a = t then Complex.normSq (c a) else 0 := by
          by_cases h : a = t <;> simp [h,← Finset.mul_sum,normInactive]
        simp_rw [eq]
        simp
  · intro g v q
    by_cases h : g ∈ Set.range embed
    · obtain ⟨z,rfl⟩ := h
      obtain ⟨t,d⟩ := z
      rw [hlabel,hamp,onRange]
    · rw [offRange g h]
      simp only [amp,dif_neg h,zero_mul,ite_self]
