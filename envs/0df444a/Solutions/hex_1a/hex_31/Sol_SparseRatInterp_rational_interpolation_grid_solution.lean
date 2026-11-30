-- Prove2me | solution 1 for SparseRatInterp.rational_interpolation_grid_solution
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:58:12.954045+00:00
-- url     : https://prove2.me/submissions/af5bb6b1-c8e1-4ca2-b9d9-fdd49c89c1d9

import Mathlib
open MvPolynomial

section -- SparseGridRational


namespace SparseRatInterp

open MvPolynomial

theorem rational_grid_cross_eq {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g p q : MvPolynomial σ K) (hg : g ≠ 0)
    (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d)
    (hdp : p.totalDegree ≤ d) (hdq : q.totalDegree ≤ d)
    (fit : ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
      eval x p = (eval x f / eval x g) * eval x q) : p * g = f * q := by
  let H := (p * g - f * q) * g
  have hpg : (p * g).totalDegree ≤ 2 * d :=
    (totalDegree_mul _ _).trans (by omega)
  have hfq : (f * q).totalDegree ≤ 2 * d :=
    (totalDegree_mul _ _).trans (by omega)
  have hsub : (p * g - f * q).totalDegree ≤ 2 * d :=
    (totalDegree_sub _ _).trans (max_le hpg hfq)
  have hdeg : H.totalDegree ≤ 3 * d :=
    (totalDegree_mul _ _).trans (by omega)
  have hzero : H = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset H S
    · intro i
      exact ((degreeOf_le_totalDegree H i).trans hdeg).trans_lt (hS i)
    · intro x hx
      simp only [H, map_mul, map_sub]
      by_cases hd : eval x g = 0
      · simp [hd]
      · have hfit := fit x hx hd
        have hcross : eval x p * eval x g = eval x f * eval x q := by
          apply (eq_div_iff hd).mp
          exact hfit.trans (div_mul_eq_mul_div _ _ _)
        rw [hcross, sub_self, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hg)

/-- The linear interpolation constraints always admit the input pair. Any
nonzero bounded-degree solution has nonzero second component and represents
the same rational function. Points where the real denominator vanishes are
left out of the constraints. -/
theorem rational_grid_all_nonzero_solutions {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g : MvPolynomial σ K) (hg : g ≠ 0) (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d) :
    let Valid := fun a b : MvPolynomial σ K => a.totalDegree ≤ d ∧ b.totalDegree ≤ d ∧
      ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b
    Valid f g ∧
      ∀ a b, Valid a b → (a,b) ≠ (0,0) → b ≠ 0 ∧ a * g = f * b := by
  dsimp only
  refine ⟨⟨hdf, hdg, fun x _ h => by field_simp⟩, ?_⟩
  intro a b ⟨hda, hdb, hfit⟩ hnonzero
  have hcross := rational_grid_cross_eq d S hS f g a b hg hdf hdg hda hdb hfit
  refine ⟨?_, hcross⟩
  intro hb
  subst b
  have hz : a * g = 0 := by simpa using hcross
  have ha := (mul_eq_zero.mp hz).resolve_right hg
  exact hnonzero (by simp [ha])

end SparseRatInterp

#print axioms SparseRatInterp.rational_grid_all_nonzero_solutions

end

namespace SparseRatInterp

theorem _root_.solution {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g : MvPolynomial σ K) (hg : g ≠ 0) (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d) :
    let Valid := fun a b : MvPolynomial σ K => a.totalDegree ≤ d ∧ b.totalDegree ≤ d ∧
      ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b
    Valid f g ∧
      ∀ a b, Valid a b → (a,b) ≠ (0,0) → b ≠ 0 ∧ a * g = f * b := rational_grid_all_nonzero_solutions d S hS f g hg hdf hdg

end SparseRatInterp
