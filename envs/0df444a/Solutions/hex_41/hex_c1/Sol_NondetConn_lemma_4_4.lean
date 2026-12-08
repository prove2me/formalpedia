-- Prove2me | solution 1 for NondetConn.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:42:35.152623+00:00
-- url     : https://prove2.me/submissions/a14ff5a6-b93f-4a46-9b3a-44e7d885933e

import Mathlib
import Definitions.hex_f5.hex_45.Def_NondetConn_bConn
import Definitions.hex_a2.hex_17.Def_NondetConn_restrictAt
import Definitions.hex_ea.hex_8c.Def_NondetConn_shortcut

set_option linter.unusedVariables false

namespace NC44
open NondetConn Equiv

variable {n : ℕ} (a b : Perm (Fin n)) (u : Fin n)

/-- The value of `b̂⁻¹â` in terms of `σ = b⁻¹a`. -/
lemma val_eq (x : {x : Fin n // x ≠ u}) :
    (((restrictAt a u).trans (shortcut b u (a u)).symm) x).val =
      if b.symm (a x.val) = u then b.symm (a u) else b.symm (a x.val) := by
  simp only [Equiv.trans_apply, restrictAt, shortcut, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
    Equiv.symm_swap]
  have hx : a x.val ≠ a u := fun h => x.2 (a.injective h)
  by_cases h : b.symm (a x.val) = u
  · rw [if_pos h]
    have : a x.val = b u := by have := congrArg b h; simpa using this
    rw [this, Equiv.swap_apply_left]
  · rw [if_neg h]
    have h1 : a x.val ≠ b u := fun h' => h (by rw [h']; simp)
    rw [Equiv.swap_apply_of_ne_of_ne h1 hx]

theorem main (hc : conn a b) : conn (restrictAt a u) (shortcut b u (a u)) := by
  set σ : Perm (Fin n) := a.trans b.symm with hσ
  set τ : Perm {x : Fin n // x ≠ u} := (restrictAt a u).trans (shortcut b u (a u)).symm with hτ
  have hv : ∀ x : {x : Fin n // x ≠ u}, (τ x).val = if σ x.val = u then σ u else σ x.val := by
    intro x; exact val_eq a b u x
  have ps : ∀ (k : ℕ) (y : Fin n), (σ ^ (k + 1)) y = σ ((σ ^ k) y) := by
    intro k y; rw [pow_succ', Perm.mul_apply]
  have step : ∀ (x y y' : {x : Fin n // x ≠ u}), Perm.SameCycle τ x y → τ y = y' →
      Perm.SameCycle τ x y' := by
    intro x y y' h e; rw [← e]; exact Perm.sameCycle_apply_right.mpr h
  have claim : ∀ k : ℕ, ∀ x : {x : Fin n // x ≠ u}, ∀ hk : (σ ^ k) x.val ≠ u,
      Perm.SameCycle τ x ⟨(σ ^ k) x.val, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk
      rcases k with _ | k
      · exact Perm.SameCycle.refl _ _
      · by_cases hk' : (σ ^ k) x.val = u
        · rcases k with _ | k
          · exact absurd hk' x.2
          · have hz : (σ ^ k) x.val ≠ u := by
              intro hz
              have h1 : σ u = u := by rw [ps, hz] at hk'; exact hk'
              have h2 : (σ ^ k) u = u := by
                have : ∀ j : ℕ, (σ ^ j) u = u := by
                  intro j; induction j with
                  | zero => rfl
                  | succ j ihj => rw [ps, ihj, h1]
                exact this k
              exact x.2 ((σ ^ k).injective (hz.trans h2.symm))
            apply step x _ _ (ih k (by omega) x hz)
            apply Subtype.ext
            rw [hv]
            simp only
            rw [← ps, if_pos hk', ps (k + 1), hk']
        · apply step x _ _ (ih k (by omega) x hk')
          apply Subtype.ext
          rw [hv]
          simp only
          rw [← ps, if_neg hk, ps]
  intro x x'
  obtain ⟨k, hk⟩ := (hc x.val x'.val).exists_nat_pow_eq
  have hk2 : (σ ^ k) x.val ≠ u := by rw [hk]; exact x'.2
  have := claim k x hk2
  have he : (⟨(σ ^ k) x.val, hk2⟩ : {x : Fin n // x ≠ u}) = x' := Subtype.ext hk
  rw [he] at this
  exact this

end NC44

open NondetConn in
theorem solution (n : ℕ) (𝒜 ℬ : Finset (Equiv.Perm (Fin n)))
    (hrect : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, bConn n a b) (u : Fin n) :
    ∀ a ∈ 𝒜, ∀ b ∈ ℬ, conn (restrictAt a u) (shortcut b u (a u)) :=
  fun a ha b hb => NC44.main a b u (hrect a ha b hb)

