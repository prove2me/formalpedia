-- Prove2me | solution 1 for WeilConjectures.Etale.B7.nonempty_section_of_data
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:43.327624+00:00
-- url     : https://prove2.me/submissions/572703cc-390e-49c4-9cae-270710067535

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.nonempty_section_of_data`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

section Epi

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

/-- A section of an algebra from compatible idempotent decompositions -/
theorem _root_.solution {S C ι : Type*} [CommRing S] [CommRing C] [Algebra S C]
    [Fintype ι] (ε : ι → C) (hε : CompleteOrthogonalIdempotents ε) (g : ι → S)
    (hg : CompleteOrthogonalIdempotents g)
    (hsurj : ∀ i (c : C), ∃ s : S, algebraMap S C s * ε i = c * ε i)
    (hker : ∀ i (s : S), algebraMap S C s * ε i = 0 → g i * s = 0) :
    Nonempty (C →ₐ[S] S) := by
  classical
  choose σ hσ using hsurj
  have key : ∀ i (c : C) (s : S), algebraMap S C s * ε i = c * ε i → g i * s = g i * σ i c := by
    intro i c s hs
    have := hker i (s - σ i c) (by rw [map_sub, sub_mul, hs, hσ, sub_self])
    rw [mul_sub, sub_eq_zero] at this
    exact this
  have hgg : ∀ i j, g i * g j = if i = j then g i else 0 := by
    intro i j
    split_ifs with h
    · subst h; exact (hg.idem i).eq
    · exact hg.ortho h
  let φ : C → S := fun c ↦ ∑ i, g i * σ i c
  have hφr : ∀ r : S, φ (algebraMap S C r) = r := by
    intro r
    change ∑ i, g i * σ i _ = r
    simp_rw [← key _ _ r rfl, ← Finset.sum_mul, hg.complete, one_mul]
  have h1 : φ 1 = 1 := by simpa using hφr 1
  have h0 : φ 0 = 0 := by simpa using hφr 0
  have hmul : ∀ c c' : C, φ (c * c') = φ c * φ c' := by
    intro c c'
    change ∑ i, g i * σ i (c * c') = (∑ i, g i * σ i c) * ∑ i, g i * σ i c'
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [show g i * σ i c * (g j * σ j c') = (g i * g j) * (σ i c * σ j c') by ring, hg.ortho
        (Ne.symm hj), zero_mul]) (by simp)]
    rw [show g i * σ i c * (g i * σ i c') = (g i * g i) * (σ i c * σ i c') by ring,
      (hg.idem i).eq, ← key i (c * c') (σ i c * σ i c') ?_]
    rw [map_mul, show algebraMap S C (σ i c) * algebraMap S C (σ i c') * ε i =
      (algebraMap S C (σ i c) * ε i) * (algebraMap S C (σ i c') * ε i) by
        rw [show (algebraMap S C (σ i c) * ε i) * (algebraMap S C (σ i c') * ε i) =
          algebraMap S C (σ i c) * algebraMap S C (σ i c') * (ε i * ε i) by ring, (hε.idem i).eq],
      hσ, hσ]
    rw [show c * ε i * (c' * ε i) = c * c' * (ε i * ε i) by ring, (hε.idem i).eq]
  have hadd : ∀ c c' : C, φ (c + c') = φ c + φ c' := by
    intro c c'
    change ∑ i, g i * σ i (c + c') = ∑ i, g i * σ i c + ∑ i, g i * σ i c'
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← key i (c + c') (σ i c + σ i c') (by rw [map_add, add_mul, hσ, hσ, add_mul])]
  let ψ : C →+* S := ⟨⟨⟨φ, h1⟩, hmul⟩, h0, hadd⟩
  exact ⟨{ ψ with commutes' := hφr }⟩

end Epi

section Lift

variable {R K Ct : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing Ct] [Algebra R Ct]

end Lift

section Main

variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K]

end Main

end WeilConjectures.Etale.B7
end

end
