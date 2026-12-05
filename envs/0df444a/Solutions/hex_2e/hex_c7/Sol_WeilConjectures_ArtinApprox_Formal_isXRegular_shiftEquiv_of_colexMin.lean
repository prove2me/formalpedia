-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Formal.isXRegular_shiftEquiv_of_colexMin
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:32.790652+00:00
-- url     : https://prove2.me/submissions/03a77782-2c6c-49d8-9303-1091f12c58d6

import Mathlib
import Definitions.hex_af.hex_1b.Def_WeilConjectures_ArtinApprox_FormalRegular

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Formal.isXRegular_shiftEquiv_of_colexMin`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u v

section Regularize

variable {R : Type v} [CommRing R] {n : ℕ}

/-- A change of variables making a series $x_0$-regular -/
theorem _root_.solution {g : MvPowerSeries (Fin (n + 1)) R}
    {α : Fin (n + 1) →₀ ℕ} (hα : coeff α g ≠ 0)
    (hmin : ∀ d : Fin (n + 1) →₀ ℕ, coeff d g ≠ 0 →
      ¬ ∃ j, (∀ i, j < i → d i = α i) ∧ d j < α j)
    {M : ℕ} (hM : ∀ i, α i < M) :
    IsXRegular (shiftEquiv (fun k : Fin n ↦ M ^ ((k : ℕ) + 1))
      (fun _ ↦ pow_ne_zero _ (lt_of_le_of_lt (Nat.zero_le _) (hM 0)).ne') g)
      (∑ i : Fin (n + 1), M ^ (i : ℕ) * α i) := by
  set e : Fin n → ℕ := fun k ↦ M ^ ((k : ℕ) + 1) with he_def
  have hw : (Fin.cons 1 e : Fin (n + 1) → ℕ) = fun i : Fin (n + 1) ↦ M ^ (i : ℕ) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ k => simp [he_def]
  have hweight : ∀ d : Fin (n + 1) →₀ ℕ,
      Finsupp.weight (Fin.cons 1 e : Fin (n + 1) → ℕ) d = ∑ i : Fin (n + 1), M ^ (i : ℕ) * d i := by
    intro d
    rw [hw, Finsupp.weight_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]

  have hgt : ∀ d : Fin (n + 1) →₀ ℕ, coeff d g ≠ 0 → d ≠ α →
      ∑ i : Fin (n + 1), M ^ (i : ℕ) * α i < ∑ i : Fin (n + 1), M ^ (i : ℕ) * d i := by
    intro d hd hne
    have hD : (Finset.univ.filter fun i ↦ d i ≠ α i).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact hne (Finsupp.ext fun i ↦ by simpa using h (Finset.mem_univ i))
    set j := (Finset.univ.filter fun i ↦ d i ≠ α i).max' hD
    have hj : d j ≠ α j := (Finset.mem_filter.1 (Finset.max'_mem _ hD)).2
    have hgtj : ∀ i, j < i → d i = α i := by
      intro i hi
      by_contra h
      have := Finset.le_max' (Finset.univ.filter fun i ↦ d i ≠ α i) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      exact absurd hi (not_lt.2 this)
    have hlt : α j < d j := by
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd ⟨j, hgtj, h⟩ (hmin d hd)
      · exact h
    exact weight_lt_of_colex α d hM j hlt fun i hi ↦ (hgtj i hi).symm
  have he : ∀ k, e k ≠ 0 := fun k ↦ pow_ne_zero _ (lt_of_le_of_lt (Nat.zero_le _) (hM 0)).ne'
  rw [isXRegular_iff]
  have hcoeff : ∀ N, coeff (Finsupp.single 0 N) (shiftEquiv e he g) =
      ∑ᶠ d, coeff d g • (if N = ∑ i : Fin (n + 1), M ^ (i : ℕ) * d i then (1 : R) else 0) := by
    intro N
    rw [← coeff_axisRestrict, coeff_axisRestrict_shiftEquiv]
    simp only [hweight]
  constructor
  · rw [hcoeff, finsum_eq_single _ α]
    · simpa using hα
    · intro d hd
      by_cases h0 : coeff d g = 0
      · simp [h0]
      · rw [if_neg (hgt d h0 hd).ne, smul_zero]
  · intro k hk
    rw [hcoeff, finsum_eq_zero_of_forall_eq_zero]
    intro d
    by_cases h0 : coeff d g = 0
    · simp [h0]
    · rw [if_neg, smul_zero]
      intro hkd
      rcases eq_or_ne d α with rfl | hne
      · omega
      · have := hgt d h0 hne; omega

end Regularize

end WeilConjectures.ArtinApprox.Formal
end

end
