-- Prove2me | solution 1 for CompositeLB.DetSmooth.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:59:01.272278+00:00
-- url     : https://prove2.me/submissions/92987764-6ca9-4f47-9292-9b2100dd44e7

import Mathlib
import Definitions.hex_c4.hex_40.Def_CompositeLB_DetSmooth_Construction

open CompositeLB.DetSmooth

noncomputable def lemma4Rest {d : ℕ} (k : ℕ) (v : ℕ → CompositeLB.DetLip.E d) (δ : ℕ → ℝ)
    (t : ℕ) (y : CompositeLB.DetLip.E d) : ℝ :=
  1 / 8 * ((∑ r ∈ Finset.Icc t k,
      δ r * (inner ℝ y (v (r - 1)) - inner ℝ y (v r)) ^ 2) +
    δ k * (inner ℝ y (v k)) ^ 2)

theorem lemma4_split {d k : ℕ} (a : ℝ) (v : ℕ → CompositeLB.DetLip.E d) (δ : ℕ → ℝ)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) :
    hardF a k v δ = fun y => hardFt a k v δ t y + lemma4Rest k v δ t y := by
  funext y
  unfold hardF hardFt lemma4Rest
  rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) by ext; simp,
    show Finset.Icc t k = Finset.Ico t (k + 1) by ext; simp,
    ← Finset.sum_Ico_consecutive _ ht (by omega : t ≤ k + 1)]
  ring

theorem lemma4_sq_deriv {d : ℕ} (w x : CompositeLB.DetLip.E d) (hx : inner ℝ x w = 0) :
    HasFDerivAt (fun y : CompositeLB.DetLip.E d => (inner ℝ y w) ^ 2) (0 : _ →L[ℝ] ℝ) x := by
  have h1 : HasFDerivAt (fun y : CompositeLB.DetLip.E d => inner ℝ y w) (innerSL ℝ w) x := by
    have := (innerSL ℝ w).hasFDerivAt (x := x)
    convert this using 1
    funext y
    simp [real_inner_comm]
  have := h1.pow 2
  simpa [hx] using this

theorem lemma4_rest_deriv {d k : ℕ} (v : ℕ → CompositeLB.DetLip.E d) (δ : ℕ → ℝ)
    (t : ℕ) (x : CompositeLB.DetLip.E d) (htk : t ≤ k) (hδt : δ t = 0)
    (hx : ∀ r : ℕ, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    HasFDerivAt (lemma4Rest k v δ t) (0 : _ →L[ℝ] ℝ) x := by
  have hsum : HasFDerivAt (fun y : CompositeLB.DetLip.E d => ∑ r ∈ Finset.Icc t k,
      δ r * (inner ℝ y (v (r - 1)) - inner ℝ y (v r)) ^ 2) (0 : _ →L[ℝ] ℝ) x := by
    have := HasFDerivAt.fun_sum (u := Finset.Icc t k)
      (A := fun r (y : CompositeLB.DetLip.E d) =>
        δ r * (inner ℝ y (v (r - 1)) - inner ℝ y (v r)) ^ 2)
      (A' := fun _ => (0 : _ →L[ℝ] ℝ)) (x := x) ?_
    · simpa using this
    intro r hr
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst h
      simp only [hδt, zero_mul]
      exact hasFDerivAt_const _ _
    · have hw : inner ℝ x (v (r - 1) - v r) = 0 := by
        rw [inner_sub_right, hx (r - 1) (by omega) (by omega), hx r (by omega) hr.2, sub_zero]
      have := (lemma4_sq_deriv _ x hw).const_mul (δ r)
      have e : (fun y : CompositeLB.DetLip.E d =>
          δ r * (inner ℝ y (v (r - 1)) - inner ℝ y (v r)) ^ 2) =
          fun y => δ r * (inner ℝ y (v (r - 1) - v r)) ^ 2 := by
        funext y; rw [inner_sub_right]
      rw [e]; simpa using this
  have hk := (lemma4_sq_deriv (v k) x (hx k htk le_rfl)).const_mul (δ k)
  have := (hsum.fun_add hk).const_mul (1 / 8 : ℝ)
  unfold lemma4Rest
  simpa using this

theorem solution {d k : ℕ} (a : ℝ) (v : ℕ → CompositeLB.DetLip.E d) (δ : ℕ → ℝ)
    (t : ℕ) (x : CompositeLB.DetLip.E d) (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v (r : ℕ)))
    (hδ : ∀ r, δ r = 0 ∨ δ r = 1) (hδt : δ t = 0)
    (hx : ∀ r : ℕ, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    ∀ g : CompositeLB.DetLip.E d,
      HasGradientAt (CompositeLB.DetSmooth.hardFt a k v δ t) g x ↔
        HasGradientAt (CompositeLB.DetSmooth.hardF a k v δ) g x := by
  intro g
  have hD := lemma4_rest_deriv v δ t x htk hδt hx
  rw [lemma4_split a v δ t ht htk, hasGradientAt_iff_hasFDerivAt, hasGradientAt_iff_hasFDerivAt]
  constructor
  · intro h
    simpa using h.fun_add hD
  · intro h
    have := h.fun_sub hD
    simpa using this
