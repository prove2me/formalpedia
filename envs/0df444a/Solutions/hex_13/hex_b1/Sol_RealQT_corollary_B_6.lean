-- Prove2me | solution 1 for RealQT.corollary_B_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:05:21.233485+00:00
-- url     : https://prove2.me/submissions/c5a183d6-e129-425f-92d2-619969d23cc8

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

noncomputable def rqW (a b : Fin 2) : ℂ := ⟨I2 a b, J2 a b⟩

noncomputable def rqC (n : ℕ) (x y : Fin n → Fin 2) : ℂ :=
  (((1 / 2 : ℝ) ^ (n - 1) : ℝ) : ℂ) * ∏ i, rqW (x i) (y i)

theorem rq_closed (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → Fin 2) :
    Ibar n x y = (rqC n x y).re ∧ Jbar n x y = (rqC n x y).im := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [rqC, rqW, Ibar, Jbar, IJbar]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hI : Ibar (m + 2) x y = (1 / 2 : ℝ) *
        (Ibar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
         Jbar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hJ : Jbar (m + 2) x y = (1 / 2 : ℝ) *
        (Jbar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
         Ibar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hc : rqC (m + 2) x y = (((1 / 2 : ℝ)) : ℂ) * rqC (m + 1) (Fin.init x) (Fin.init y) *
        rqW (x (Fin.last _)) (y (Fin.last _)) := by
      unfold rqC
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.init, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, pow_succ]
      push_cast; ring
    obtain ⟨i1, j1⟩ := ih (Fin.init x) (Fin.init y)
    rw [hI, hJ, hc, i1, j1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, rqW]
    constructor <;> ring

end RealQT

open RealQT in
theorem solution (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Ibar (m + k) = Matrix.reindex (phaseAppend m k) (phaseAppend m k)
      ((1 / 2 : ℝ) • (Ibar m ⊗ₖ Ibar k - Jbar m ⊗ₖ Jbar k)) ∧
    Jbar (m + k) = Matrix.reindex (phaseAppend m k) (phaseAppend m k)
      ((1 / 2 : ℝ) • (Jbar m ⊗ₖ Ibar k + Ibar m ⊗ₖ Jbar k)) := by
  have hs : ∀ x : Fin (m + k) → Fin 2, (phaseAppend m k).symm x =
      (fun i => x (Fin.castAdd k i), fun i => x (Fin.natAdd m i)) := by
    intro x; simp [phaseAppend]; rfl
  have key : ∀ x y : Fin (m + k) → Fin 2, rqC (m + k) x y =
      (((1 / 2 : ℝ)) : ℂ) * rqC m (fun i => x (Fin.castAdd k i)) (fun i => y (Fin.castAdd k i)) *
        rqC k (fun i => x (Fin.natAdd m i)) (fun i => y (Fin.natAdd m i)) := by
    intro x y; unfold rqC
    rw [Fin.prod_univ_add]
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    rw [show a + 1 + (b + 1) - 1 = (a + b) + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast; rw [pow_succ, pow_add]; ring
  constructor <;> ext x y <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul, hs]
  · rw [(rq_closed _ (by omega) _ _).1, key, (rq_closed m hm _ _).1, (rq_closed k hk _ _).1,
      (rq_closed m hm _ _).2, (rq_closed k hk _ _).2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · rw [(rq_closed _ (by omega) _ _).2, key, (rq_closed m hm _ _).1, (rq_closed k hk _ _).1,
      (rq_closed m hm _ _).2, (rq_closed k hk _ _).2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
