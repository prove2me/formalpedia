-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.derivation_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:40:01.602611+00:00
-- url     : https://prove2.me/submissions/f279e228-15ac-4ad1-bf6e-00fdfd3b1ab5

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {k R A : Type} [CommRing k] [CommRing R] [CommRing A] [Algebra k A] (φ : R →+* A)
    (I : Ideal R) (d : R → R) (hd : ∀ r ∈ I, d r ∈ I) (δ : Derivation k A A) (hδ : ∀ r, δ (φ r) = φ (d r))
    {a : A} (ha : a ∈ I.map φ) : δ a ∈ I.map φ := by
  refine Submodule.span_induction (p := fun a _ => δ a ∈ I.map φ) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨r, hr, rfl⟩
    rw [hδ]; exact Ideal.mem_map_of_mem φ (hd r hr)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x hxI hx
    have hx' : x ∈ I.map φ := hxI
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (by simpa [smul_eq_mul] using Ideal.mul_mem_left (I.map φ) c hx) (by simpa [smul_eq_mul] using Ideal.mul_mem_right (δ c) (I.map φ) hx')
