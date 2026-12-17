-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a228256
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:01.36662+00:00
-- url     : https://prove2.me/submissions/7f78d494-08ad-4b12-9fd9-a5460136f090

import Mathlib
import Definitions.hex_a2.hex_04.Def_Sublemma_Rem_oeis_a228256

set_option autoImplicit false

open Problem

namespace OMA.A228256Pf

open Problem

/-- Arrays that take the value `0` somewhere. -/
def Z (n : ℕ) : Finset (Fin (n + 3) → Fin 5) :=
  (Fintype.piFinset fun _ => {0}ᶜ)ᶜ

lemma card_Z (n : ℕ) : (Z n).card = 5 ^ (3 + n) - 4 ^ (3 + n) := by
  simp [Z, Finset.card_compl, add_comm]

lemma image_eq (n : ℕ) : Finset.univ.image (thirdDiff n) = (Z n).image (thirdDiff n) := by
  refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.subset_univ _))
  intro d hd
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => (x i).val)
    Finset.univ_nonempty
  let y : Fin (n + 3) → Fin 5 := fun i => ⟨(x i).val - (x i₀).val, by omega⟩
  refine Finset.mem_image.mpr ⟨y, ?_, ?_⟩
  · simp only [Z, Finset.mem_compl, Fintype.mem_piFinset, Finset.mem_singleton, not_forall,
      not_not]
    exact ⟨i₀, Fin.ext (by simp [y])⟩
  · funext i
    simp only [thirdDiff, y]
    have := hmin ⟨i.1, by omega⟩ (Finset.mem_univ _)
    have := hmin ⟨i.1 + 1, by omega⟩ (Finset.mem_univ _)
    have := hmin ⟨i.1 + 2, by omega⟩ (Finset.mem_univ _)
    have := hmin ⟨i.1 + 3, by omega⟩ (Finset.mem_univ _)
    omega

/-- Equal third differences force the difference `y - x` to be a quadratic in the index. -/
lemma quad (n : ℕ) (x y : Fin (n + 3) → Fin 5) (h : thirdDiff n x = thirdDiff n y)
    (k : ℕ) (hk : k < n + 3) :
    2 * ((y ⟨k, hk⟩ : ℤ) - x ⟨k, hk⟩) = 2 * ((y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩) +
      2 * k * (((y ⟨1, by omega⟩ : ℤ) - x ⟨1, by omega⟩) - ((y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩)) +
      k * (k - 1) * (((y ⟨2, by omega⟩ : ℤ) - x ⟨2, by omega⟩) -
        2 * ((y ⟨1, by omega⟩ : ℤ) - x ⟨1, by omega⟩) + ((y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, hk with
    | 0, _ => simp
    | 1, _ => push_cast; ring
    | 2, _ => push_cast; ring
    | m + 3, hk =>
      have h0 := ih m (by omega) (by omega)
      have h1 := ih (m + 1) (by omega) (by omega)
      have h2 := ih (m + 2) (by omega) (by omega)
      have hs := congrFun h ⟨m, by omega⟩
      simp only [thirdDiff] at hs
      push_cast at h1 h2 ⊢
      linear_combination 3 * h2 - 3 * h1 + h0 - 2 * hs

lemma injOn (n : ℕ) (hn : 6 < n) : Set.InjOn (thirdDiff n) (Z n : Set (Fin (n + 3) → Fin 5)) := by
  intro x hx y hy hxy
  simp [Z] at hx hy
  have hq := quad n x y hxy
  have q4 := hq 4 (by omega)
  have q5 := hq 5 (by omega)
  have q9 := hq 9 (by omega)
  simp only [Nat.cast_ofNat] at q4 q5 q9
  have hE : ((y ⟨2, by omega⟩ : ℤ) - x ⟨2, by omega⟩) -
      2 * ((y ⟨1, by omega⟩ : ℤ) - x ⟨1, by omega⟩) + ((y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩) = 0 := by
    omega
  have hD : ((y ⟨1, by omega⟩ : ℤ) - x ⟨1, by omega⟩) - ((y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩) = 0 := by
    omega
  have hconst : ∀ i : Fin (n + 3), (y i : ℤ) - x i = (y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩ := by
    intro i
    have := hq i.1 i.2
    simp only [Fin.eta] at this
    have h2 : 2 * (((y i : ℤ) - x i) - ((y ⟨0, by omega⟩ : ℤ) - x ⟨0, by omega⟩)) = 0 := by
      linear_combination this + 2 * (i.1 : ℤ) * hD + (i.1 : ℤ) * ((i.1 : ℤ) - 1) * hE
    omega
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hj₀⟩ := hy
  have := Fin.val_eq_zero_iff.2 hi₀
  have := Fin.val_eq_zero_iff.2 hj₀
  have h1 := hconst i₀
  have h2 := hconst j₀
  funext i
  have := hconst i
  exact Fin.ext (by omega)

end OMA.A228256Pf

theorem solution : ∀ n : ℕ, 6 < n → a n = 5 ^ (3 + n) - 4 ^ (3 + n) := by
  intro n hn
  unfold Problem.a
  rw [OMA.A228256Pf.image_eq, Finset.card_image_of_injOn (OMA.A228256Pf.injOn n hn),
    OMA.A228256Pf.card_Z]
