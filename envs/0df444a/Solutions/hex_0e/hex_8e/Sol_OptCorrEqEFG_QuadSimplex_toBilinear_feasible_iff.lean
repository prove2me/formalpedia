-- Prove2me | solution 1 for OptCorrEqEFG.QuadSimplex.toBilinear_feasible_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:40.676568+00:00
-- url     : https://prove2.me/submissions/6c8c2ffb-6fba-4899-bd1e-c8995aee8f3d

import Definitions.hex_e4.hex_ce.Def_OptCorrEqEFG_QuadSimplex

namespace OptCorrEqEFG.QuadSimplex.TB
open OptCorrEqEFG.BilinearGame OptCorrEqEFG.QuadSimplex

theorem factor_sum {n : ℕ} (x : Fin n → ℝ) (hx : AGT.IsLottery x) (i : Fin n) :
    ∑ a, (factor i.val a.val : ℝ) * x a = withOne x i := by
  by_cases h : i.val = 0
  · simp [factor, withOne, h, hx.2]
  · have he (a : Fin n) : (factor i.val a.val : ℝ) * x a = if i = a then x a else 0 := by
      by_cases e : i = a
      · subst e; simp [factor]
      · simp [factor, h, show i.val ≠ a.val from fun h' => e (Fin.ext h'), e]
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, if_true, withOne, h]
    simp

theorem sum4 {n : ℕ} (F : Fin n → Fin n → ℝ) (u v : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, F i j * u i a * v j b = ∑ i, ∑ j, F i j * (∑ a, u i a) * (∑ b, v j b) := by
  have r (i j : Fin n) : F i j * (∑ a, u i a) * (∑ b, v j b) = ∑ a, ∑ b, F i j * u i a * v j b := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    first | rfl | exact Finset.sum_comm
  simp_rw [r]
  have e1 : ∀ a, ∑ b, ∑ i, ∑ j, F i j * u i a * v j b = ∑ i, ∑ j, ∑ b, F i j * u i a * v j b := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  simp_rw [e1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

theorem lifted_value (S : System) (t : Fin S.k) (x y : Fin S.n → ℝ)
    (hx : AGT.IsLottery x) (hy : AGT.IsLottery y) :
    value (toBilinear S) (finSumFinEquiv (Sum.inl t)) x y = value S t (withOne x) (withOne y) := by
  have h1 : value (toBilinear S) (finSumFinEquiv (Sum.inl t)) x y =
      ∑ a : Fin S.n, ∑ b : Fin S.n, (lifted S t a b : ℝ) * x a * y b := by
    simp only [value, toBilinear, Equiv.symm_apply_apply, Sum.elim_inl]
    rfl
  rw [h1]
  have h2 (a b : Fin S.n) : (lifted S t a b : ℝ) * x a * y b =
      ∑ i, ∑ j, (S.a t i j : ℝ) * ((factor i.val a.val : ℝ) * x a) * ((factor j.val b.val : ℝ) * y b) := by
    simp only [lifted, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h2]
  rw [sum4 (fun i j => (S.a t i j : ℝ)) (fun i a => (factor i.val a.val : ℝ) * x a)
    (fun j b => (factor j.val b.val : ℝ) * y b)]
  simp only [value, factor_sum x hx, factor_sum y hy]

theorem delta_sum {n : ℕ} (r : Fin n) (x : Fin n → ℝ) :
    ∑ a, ((if r.val = a.val then 1 else 0 : ℤ) : ℝ) * x a = x r := by
  have hh (a : Fin n) : ((if r.val = a.val then 1 else 0 : ℤ) : ℝ) * x a = if r = a then x a else 0 := by
    by_cases h : r = a
    · subst h; simp
    · simp [h, show r.val ≠ a.val from fun h' => h (Fin.ext h')]
  simp only [hh, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem difference_value (S : System) (r : Fin S.n) (x y : Fin S.n → ℝ)
    (hx : AGT.IsLottery x) (hy : AGT.IsLottery y) :
    value (toBilinear S) (finSumFinEquiv (Sum.inr r)) x y = x r - y r := by
  have h1 : value (toBilinear S) (finSumFinEquiv (Sum.inr r)) x y =
      ∑ a : Fin S.n, ∑ b : Fin S.n, (difference r.val a.val b.val : ℝ) * x a * y b := by
    simp only [value, toBilinear, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl
  rw [h1]
  simp only [difference, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have : ∀ a : Fin S.n, ∑ b : Fin S.n, ((if r.val = a.val then 1 else 0 : ℤ) : ℝ) * x a * y b =
        ((if r.val = a.val then 1 else 0 : ℤ) : ℝ) * x a := by
      intro a; rw [← Finset.mul_sum, hy.2, mul_one]
    simp_rw [this]; exact delta_sum r x
  · rw [Finset.sum_comm]
    have : ∀ b : Fin S.n, ∑ a : Fin S.n, ((if r.val = b.val then 1 else 0 : ℤ) : ℝ) * x a * y b =
        ((if r.val = b.val then 1 else 0 : ℤ) : ℝ) * y b := by
      intro b
      have e : ∀ a : Fin S.n, ((if r.val = b.val then 1 else 0 : ℤ) : ℝ) * x a * y b =
          (((if r.val = b.val then 1 else 0 : ℤ) : ℝ) * y b) * x a := fun a => by ring
      simp_rw [e]; rw [← Finset.mul_sum, hx.2, mul_one]
    simp_rw [this]; exact delta_sum r y

theorem correct (S : System) : BilinearGame.Feasible (toBilinear S) ↔ QuadSimplex.Feasible S := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have he : x = y := by
      funext r; exact sub_eq_zero.mp ((difference_value S r x y hx hy).symm.trans (h _))
    subst he
    exact ⟨x, hx, fun t => (lifted_value S t x x hx hy).symm.trans (h _)⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, x, hx, hx, fun r => ?_⟩
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective r
    cases u with
    | inl t => exact (lifted_value S t x x hx hx).trans (h t)
    | inr i => rw [difference_value S i x x hx hx, sub_self]

end OptCorrEqEFG.QuadSimplex.TB

theorem solution (S : OptCorrEqEFG.BilinearGame.System) :
    OptCorrEqEFG.BilinearGame.Feasible (OptCorrEqEFG.QuadSimplex.toBilinear S) ↔
      OptCorrEqEFG.QuadSimplex.Feasible S := OptCorrEqEFG.QuadSimplex.TB.correct S
