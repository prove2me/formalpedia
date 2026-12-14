-- Prove2me | solution 1 for ConstrNestedLogit.Reduce.eq6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:45:28.741929+00:00
-- url     : https://prove2.me/submissions/c62f0265-3076-4fec-8976-6f72d71950f3

import Mathlib
import Definitions.hex_be.hex_4a.Def_NestedLogitVariants_LP_Model
import Definitions.hex_38.hex_5a.Def_ConstrNestedLogit_Reduce_Problems

open ConstrNestedLogit.Reduce

open NestedLogitVariants.LP

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Inequality (6) of the proof of Lemma 3 (p. 13): in the setting of Lemma 3, for a nest `i`
with `R_i(S*_i) > Z*`,
`α V̂_i (R̂_i − Z*) ≥ (γ_i V*_i + α (1 − γ_i) V̂_i)(R*_i − Z*)`. -/
theorem solution (I : Instance ι n) (hvnp : ∀ i, I.vnp i = 0) (hv0 : 0 < I.v0)
    (hv : ∀ i j, 0 < I.v i j) (hγ : ∀ i, 0 < I.γ i ∧ I.γ i ≤ 1)
    (C : ι → Set (Finset (Fin n))) (h0 : ∀ i, ∅ ∈ C i)
    (Sstar : ι → Finset (Fin n)) (hopt : IsOptimal1 I C Sstar)
    (Shat : ι → Finset (Fin n)) (α : ℝ) (hα : 1 ≤ α)
    (h5 : ∀ i, ∀ S ∈ C i, obj7 I i S (uStar I Sstar i) ≤ α * obj7 I i (Shat i) (uStar I Sstar i))
    (i : ι) (hi : revenue I Sstar < R I i (Sstar i)) :
    (I.γ i * V I i (Sstar i) + α * (1 - I.γ i) * V I i (Shat i)) *
        (R I i (Sstar i) - revenue I Sstar) ≤
      α * V I i (Shat i) * (R I i (Shat i) - revenue I Sstar) := by
  -- Step 1: since `γ_i ≤ 1` and `Z* < R*_i`, the maximum defining `u*_i` is its second argument.
  have hu : uStar I Sstar i =
      I.γ i * revenue I Sstar + (1 - I.γ i) * R I i (Sstar i) := by
    have hnn : 0 ≤ (1 - I.γ i) * (R I i (Sstar i) - revenue I Sstar) :=
      mul_nonneg (sub_nonneg.mpr (hγ i).2) (sub_nonneg.mpr hi.le)
    have hle : revenue I Sstar ≤
        I.γ i * revenue I Sstar + (1 - I.γ i) * R I i (Sstar i) := by
      have hid : I.γ i * revenue I Sstar + (1 - I.γ i) * R I i (Sstar i) =
          revenue I Sstar + (1 - I.γ i) * (R I i (Sstar i) - revenue I Sstar) := by
        ring
      rw [hid]
      exact le_add_of_nonneg_right hnn
    exact max_eq_right hle
  -- Step 2: inequality (5) for nest `i`, evaluated at the feasible assortment `S*_i`.
  have h := h5 i (Sstar i) (hopt.1 i)
  rw [hu] at h
  unfold obj7 at h
  -- Step 3: each side of the goal is the matching side of `h` plus one common term.
  have e1 : (I.γ i * V I i (Sstar i) + α * (1 - I.γ i) * V I i (Shat i)) *
        (R I i (Sstar i) - revenue I Sstar) =
      V I i (Sstar i) *
          (R I i (Sstar i) - (I.γ i * revenue I Sstar + (1 - I.γ i) * R I i (Sstar i))) +
        α * (1 - I.γ i) * V I i (Shat i) * (R I i (Sstar i) - revenue I Sstar) := by
    ring
  have e2 : α * V I i (Shat i) * (R I i (Shat i) - revenue I Sstar) =
      α * (V I i (Shat i) *
          (R I i (Shat i) - (I.γ i * revenue I Sstar + (1 - I.γ i) * R I i (Sstar i)))) +
        α * (1 - I.γ i) * V I i (Shat i) * (R I i (Sstar i) - revenue I Sstar) := by
    ring
  rw [e1, e2]
  exact add_le_add h le_rfl
