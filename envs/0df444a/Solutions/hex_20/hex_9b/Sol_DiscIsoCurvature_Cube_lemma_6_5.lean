-- Prove2me | solution 1 for DiscIsoCurvature.Cube.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:52:05.103156+00:00
-- url     : https://prove2.me/submissions/805b1fd6-fe82-4fbe-a797-8c3ce248d1ea

import Mathlib
import Definitions.hex_c8.hex_62.Def_DiscIsoCurvature_Cube_Basic
import Definitions.hex_aa.hex_87.Def_DiscIsoCurvature_Cube_Semigroup
import Definitions.hex_57.hex_e2.Def_DiscIsoCurvature_Cube_Curvature

section
namespace DiscIsoCurvature.Cube.Dev.Common

theorem flip_flip {n : ℕ} (x : BoolCube n) (i : Fin n) : flip (flip x i) i = x := by
  unfold flip
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem flip_comm {n : ℕ} (x : BoolCube n) {i j : Fin n} (h : i ≠ j) :
    flip (flip x i) j = flip (flip x j) i := by
  unfold flip
  funext k
  by_cases hk : k = i
  · subst hk; simp [Function.update_of_ne h]
  · by_cases hj : k = j
    · subst hj; simp [Function.update_of_ne hk]
    · simp [Function.update_of_ne hk, Function.update_of_ne hj]

theorem wStar_pos {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (x : BoolCube n) :
    0 < wStar μ i x := by
  unfold wStar
  exact Real.sqrt_pos.2 (div_pos (hμ _) (hμ _))

theorem wStar_flip {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (x : BoolCube n) :
    wStar μ i (flip x i) * wStar μ i x = 1 := by
  unfold wStar
  rw [flip_flip, ← Real.sqrt_mul (div_pos (hμ _) (hμ _)).le]
  have h1 := (hμ x); have h2 := hμ (flip x i)
  rw [show μ x / μ (flip x i) * (μ (flip x i) / μ x) = 1 by field_simp]
  simp

theorem wStar_comm {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) {i j : Fin n} (h : i ≠ j)
    (x : BoolCube n) :
    wStar μ i (flip x j) * wStar μ j x = wStar μ j (flip x i) * wStar μ i x := by
  unfold wStar
  rw [← Real.sqrt_mul (div_pos (hμ _) (hμ _)).le, ← Real.sqrt_mul (div_pos (hμ _) (hμ _)).le,
    flip_comm x h]
  congr 1
  have := hμ x; have := hμ (flip x i); have := hμ (flip x j)
  field_simp

theorem delta_eq {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (g : BoolCube n → ℝ)
    (x : BoolCube n) :
    delta (wStar μ) (qStar μ) i g x = wStar μ i x / 2 * (g (flip x i) - g x) := by
  unfold delta
  have : (1 / 2) * wStar μ i x * qStar μ i x = (wStar μ i x / 2) ^ 2 := by
    have : qStar μ i x = wStar μ i x / 2 := by unfold qStar wStar; ring
    rw [this]; ring
  rw [this, Real.sqrt_sq (div_pos (wStar_pos μ hμ i x) two_pos).le]

theorem qStar_eq {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    qStar μ i x = wStar μ i x / 2 := by unfold qStar wStar; ring

end DiscIsoCurvature.Cube.Dev.Common
end

section
namespace DiscIsoCurvature.Cube.Dev.L65
open Common

theorem key (a c a' c' g0 gi gj gij : ℝ) (ha : 0 < a) (hc : 0 < c) (ha' : 0 < a') (hc' : 0 < c')
    (hrel : a' * c = c' * a) :
    (1 / 2 * (c' - c)) * |a / 2 * (gi - g0)| - |1 / 2 * (a' - a)| * |c / 2 * (gj - g0)| ≤
      c / 2 * (|a' / 2 * (gij - gj)| - |a / 2 * (gi - g0)|)
        - Real.sign (a / 2 * (gi - g0)) * (a / 2 * (c' / 2 * (gij - gi) - c / 2 * (gj - g0))) := by
  have hc'eq : c' = a' * c / a := by field_simp; linarith
  subst hc'eq
  have e1 : |a' / 2 * (gij - gj)| = a' / 2 * |gij - gj| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have e2 : |a / 2 * (gi - g0)| = a / 2 * |gi - g0| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have e3 : |1 / 2 * (a' - a)| = 1 / 2 * |a' - a| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have e4 : |c / 2 * (gj - g0)| = c / 2 * |gj - g0| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have e5 : Real.sign (a / 2 * (gi - g0)) = Real.sign (gi - g0) := by
    have hp : 0 < a / 2 := by positivity
    rcases lt_trichotomy (gi - g0) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (by nlinarith)]
    · rw [h]; simp
    · rw [Real.sign_of_pos h, Real.sign_of_pos (by positivity)]
  rw [e1, e2, e3, e4, e5]
  set s := Real.sign (gi - g0) with hs
  have hsu : s * (gi - g0) = |gi - g0| := by
    rw [hs]
    rcases lt_trichotomy (gi - g0) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hs1 : |s| ≤ 1 := by
    rw [hs]
    rcases lt_trichotomy (gi - g0) 0 with h | h | h
    · rw [Real.sign_of_neg h]; simp
    · rw [h]; simp
    · rw [Real.sign_of_pos h]; simp
  have hz : 0 ≤ |gij - gj| - s * (gij - gj) := by
    have : |s * (gij - gj)| ≤ |gij - gj| := by
      rw [abs_mul]; nlinarith [abs_nonneg (gij - gj)]
    linarith [le_abs_self (s * (gij - gj))]
  have hv : 0 ≤ |a' - a| * |gj - g0| - s * (a' - a) * (gj - g0) := by
    have : |s * (a' - a) * (gj - g0)| ≤ |a' - a| * |gj - g0| := by
      rw [abs_mul, abs_mul]
      have hP : 0 ≤ |a' - a| * |gj - g0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_right hs1 hP
      linarith
    linarith [le_abs_self (s * (a' - a) * (gj - g0))]
  rw [← hsu]
  have hid : c / 2 * (a' / 2 * |gij - gj| - a / 2 * (s * (gi - g0)))
        - s * (a / 2 * (a' * c / a / 2 * (gij - gi) - c / 2 * (gj - g0)))
        - ((1 / 2 * (a' * c / a - c)) * (a / 2 * (s * (gi - g0)))
            - 1 / 2 * |a' - a| * (c / 2 * |gj - g0|))
      = c * a' / 4 * (|gij - gj| - s * (gij - gj)) +
        c / 4 * (|a' - a| * |gj - g0| - s * (a' - a) * (gj - g0)) := by
    field_simp
    ring
  have := mul_nonneg (by positivity : 0 ≤ c * a' / 4) hz
  have := mul_nonneg (by positivity : 0 ≤ c / 4) hv
  linarith

end DiscIsoCurvature.Cube.Dev.L65
end

section
namespace DiscIsoCurvature.Cube.Dev.L65
open Common

theorem key_diag (a a'' g0 gi : ℝ) (ha : 0 < a) (h : a'' * a = 1) :
    a / 2 * (|a'' / 2 * (g0 - gi)| - |a / 2 * (gi - g0)|)
      - Real.sign (a / 2 * (gi - g0)) * (a / 2 * (a'' / 2 * (g0 - gi) - a / 2 * (gi - g0)))
    = a'' * |a / 2 * (gi - g0)| := by
  have ha'' : a'' = 1 / a := by field_simp; linarith
  have hpos : 0 < a'' := by rw [ha'']; positivity
  subst ha''
  rcases lt_trichotomy (gi - g0) 0 with h1 | h1 | h1
  · have h2 : a / 2 * (gi - g0) < 0 := by nlinarith
    rw [Real.sign_of_neg h2, abs_of_neg h2, abs_of_pos (by nlinarith : 0 < 1 / a / 2 * (g0 - gi))]
    field_simp; ring
  · have : gi = g0 := by linarith
    subst this; simp
  · have h2 : 0 < a / 2 * (gi - g0) := by positivity
    rw [Real.sign_of_pos h2, abs_of_pos h2, abs_of_neg (by nlinarith : 1 / a / 2 * (g0 - gi) < 0)]
    field_simp; ring

end DiscIsoCurvature.Cube.Dev.L65

namespace DiscIsoCurvature.Cube

theorem chk_lemma_6_5 {n : ℕ} (μ : BoolCube n → ℝ) (hμ : IsFullDist μ) (g : BoolCube n → ℝ)
    (x : BoolCube n) (i : Fin n) :
    ((matD μ x + Matrix.diagonal ((matM μ x).mulVec (fun _ => 1))
        - Matrix.transpose ((matM μ x).map (fun a => |a|))).mulVec
        (fun j => absDelta (wStar μ) (qStar μ) j g x)) i ≤
      gen (qStar μ) (absDelta (wStar μ) (qStar μ) i g) x
        - Real.sign (delta (wStar μ) (qStar μ) i g x)
            * delta (wStar μ) (qStar μ) i (gen (qStar μ) g) x := by
  have hμ' : ∀ x, 0 < μ x := hμ.1
  have hw := Dev.Common.wStar_pos μ hμ'
  set A : ℝ := delta (wStar μ) (qStar μ) i g x with hA
  -- the per-coordinate terms
  let T : Fin n → ℝ := fun j =>
    qStar μ j x * (absDelta (wStar μ) (qStar μ) i g (flip x j) - absDelta (wStar μ) (qStar μ) i g x)
      - Real.sign A * (wStar μ i x / 2 *
          (qStar μ j (flip x i) * (g (flip (flip x i) j) - g (flip x i))
            - qStar μ j x * (g (flip x j) - g x)))
  have hL : gen (qStar μ) (absDelta (wStar μ) (qStar μ) i g) x
        - Real.sign A * delta (wStar μ) (qStar μ) i (gen (qStar μ) g) x = ∑ j, T j := by
    rw [Dev.Common.delta_eq μ hμ']
    simp only [gen, T]
    rw [Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hL]
  -- RHS as a sum
  let R : Fin n → ℝ := fun j =>
    (if i = j then matD μ x i i * absDelta (wStar μ) (qStar μ) i g x else 0)
      + matM μ x i j * absDelta (wStar μ) (qStar μ) i g x
      - |matM μ x j i| * absDelta (wStar μ) (qStar μ) j g x
  have hR : ((matD μ x + Matrix.diagonal ((matM μ x).mulVec (fun _ => 1))
        - Matrix.transpose ((matM μ x).map (fun a => |a|))).mulVec
        (fun j => absDelta (wStar μ) (qStar μ) j g x)) i = ∑ j, R j := by
    simp only [Matrix.mulVec, dotProduct, R, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply, matD, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_mul]
  rw [hR]
  apply Finset.sum_le_sum
  intro j _
  have hAdef : A = wStar μ i x / 2 * (g (flip x i) - g x) := Dev.Common.delta_eq μ hμ' i g x
  by_cases hji : j = i
  · subst hji
    have hM : matM μ x j j = 0 := by simp [matM]
    have hD : matD μ x j j = wStar μ j (flip x j) := by
      simp [matD, wStar, Dev.Common.flip_flip]
    have hk := Dev.L65.key_diag (wStar μ j x) (wStar μ j (flip x j)) (g x) (g (flip x j))
      (hw j x) (Dev.Common.wStar_flip μ hμ' j x)
    simp only [R, T, hM, hD, if_true, zero_mul, add_zero, sub_zero, abs_zero]
    unfold absDelta
    rw [Dev.Common.delta_eq μ hμ', Dev.Common.delta_eq μ hμ', Dev.Common.qStar_eq,
      Dev.Common.qStar_eq, Dev.Common.flip_flip, ← hAdef]
    rw [hAdef]
    linarith [hk]
  · have hij : i ≠ j := fun h => hji h.symm
    have hrel := Dev.Common.wStar_comm μ hμ' hij x
    have hk := Dev.L65.key (wStar μ i x) (wStar μ j x) (wStar μ i (flip x j))
      (wStar μ j (flip x i)) (g x) (g (flip x i)) (g (flip x j)) (g (flip (flip x i) j))
      (hw i x) (hw j x) (hw i (flip x j)) (hw j (flip x i)) hrel
    have hMij : matM μ x i j = 1 / 2 * (wStar μ j (flip x i) - wStar μ j x) := by
      simp [matM, hij, wStar]
    have hMji : matM μ x j i = 1 / 2 * (wStar μ i (flip x j) - wStar μ i x) := by
      simp [matM, hji, wStar]
    simp only [R, T, hij, if_false, zero_add]
    unfold absDelta
    rw [hMij, hMji, Dev.Common.delta_eq μ hμ', Dev.Common.delta_eq μ hμ', Dev.Common.delta_eq μ hμ',
      Dev.Common.qStar_eq, Dev.Common.qStar_eq, ← Dev.Common.flip_comm x hij, hAdef]
    linarith [hk]

end DiscIsoCurvature.Cube
end

theorem solution : type_of% @DiscIsoCurvature.Cube.chk_lemma_6_5 := @DiscIsoCurvature.Cube.chk_lemma_6_5
