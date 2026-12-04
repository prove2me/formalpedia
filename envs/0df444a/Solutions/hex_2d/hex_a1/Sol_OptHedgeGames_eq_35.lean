-- Prove2me | solution 1 for OptHedgeGames.eq_35
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T09:17:39.347486+00:00
-- url     : https://prove2.me/submissions/0ff0f820-f222-44d0-b05c-b32d07c21018

import Mathlib
import Definitions.hex_e7.hex_95.Def_OptHedgeGames_TwoPlayerRun

namespace OHGAux
open OptHedgeGames
open scoped Matrix

/-! ### Elementary facts on `exp` -/

lemma exp_sub_one_le (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have h2 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have e : (-u + 1) * Real.exp u = Real.exp u - u * Real.exp u := by ring
  rw [e] at h2
  linarith

lemma exp_mul_one_sub_le (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * (-x + 1) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have e : Real.exp x * (1 - x) = Real.exp x * (-x + 1) := by ring
  rw [e]
  exact h2

lemma abs_exp_sub_le (M x y : ℝ) (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
    intro a b hab hb
    have h1 := exp_sub_one_le (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp b ≤ Real.exp M := Real.exp_le_exp.mpr hb
    have h4 : 0 < Real.exp a := Real.exp_pos a
    have h5 : Real.exp a * (Real.exp (b - a) - 1) ≤ Real.exp a * ((b - a) * Real.exp (b - a)) :=
      mul_le_mul_of_nonneg_left h1 h4.le
    have h6 : (b - a) * Real.exp b ≤ (b - a) * Real.exp M :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h7 : Real.exp a * ((b - a) * Real.exp (b - a)) = (b - a) * Real.exp b := by
      rw [h2]
      ring
    have h8 : Real.exp a * (Real.exp (b - a) - 1) = Real.exp b - Real.exp a := by
      rw [h2]
      ring
    have h9 : (b - a) * Real.exp M = Real.exp M * (b - a) := by ring
    linarith
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key x y h hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key y x h hx

/-! ### Weighted Cauchy–Schwarz -/

lemma wcs {n : ℕ} (w f g : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (f i * g i)) ^ 2 ≤ (∑ i, w i * f i ^ 2) * (∑ i, w i * g i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i) * f i)
    (fun i => Real.sqrt (w i) * g i)
  have e1 : ∀ i, Real.sqrt (w i) * f i * (Real.sqrt (w i) * g i) = w i * (f i * g i) := by
    intro i
    have h1 := Real.mul_self_sqrt (hw i)
    calc Real.sqrt (w i) * f i * (Real.sqrt (w i) * g i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (f i * g i) := by ring
      _ = w i * (f i * g i) := by rw [h1]
  have e2 : ∀ i, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have e3 : ∀ i, (Real.sqrt (w i) * g i) ^ 2 = w i * g i ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2, e3] at h
  exact h

lemma wmean_sq_le {n : ℕ} (p f : Fin n → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    (∑ a, p a * f a) ^ 2 ≤ ∑ a, p a * f a ^ 2 := by
  have h := wcs p f (fun _ => (1 : ℝ)) hp
  simp only [mul_one, one_pow, hs] at h
  exact h

/-! ### `tilt` -/

lemma tilt_apply {n : ℕ} (p z : Fin n → ℝ) (a : Fin n) :
    tilt p z a = p a * Real.exp (z a) / ∑ c, p c * Real.exp (z c) := rfl

lemma Z_pos {n : ℕ} (hn : 1 ≤ n) (p z : Fin n → ℝ) (hp : ∀ a, 0 < p a) :
    0 < ∑ c, p c * Real.exp (z c) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun c _ => mul_pos (hp c) (Real.exp_pos _)) hne

lemma Z_lower {n : ℕ} (p z : Fin n → ℝ) (M : ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hM : ∀ a, |z a| ≤ M) : Real.exp (-M) ≤ ∑ c, p c * Real.exp (z c) := by
  calc Real.exp (-M) = ∑ c, p c * Real.exp (-M) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ c, p c * Real.exp (z c) := Finset.sum_le_sum (fun c _ =>
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by have := abs_le.mp (hM c); linarith)) (hp c))

lemma tilt_pos {n : ℕ} (hn : 1 ≤ n) (p z : Fin n → ℝ) (hp : ∀ a, 0 < p a) (a : Fin n) :
    0 < tilt p z a := by
  rw [tilt_apply]
  exact div_pos (mul_pos (hp a) (Real.exp_pos _)) (Z_pos hn p z hp)

lemma tilt_sum {n : ℕ} (hn : 1 ≤ n) (p z : Fin n → ℝ) (hp : ∀ a, 0 < p a) :
    ∑ a, tilt p z a = 1 := by
  simp only [tilt_apply]
  rw [← Finset.sum_div]
  exact div_self (Z_pos hn p z hp).ne'

/-! ### `var` and `vnorm` -/

lemma var_nonneg {n : ℕ} (p v : Fin n → ℝ) (hp : ∀ a, 0 ≤ p a) : 0 ≤ var p v :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (hp a) (sq_nonneg _))

lemma vnorm_nonneg {n : ℕ} (p v : Fin n → ℝ) : 0 ≤ vnorm p v := Real.sqrt_nonneg _

lemma moment_eq {n : ℕ} (p w : Fin n → ℝ) (hs : ∑ a, p a = 1) (c : ℝ) :
    ∑ a, p a * (w a - c) ^ 2 = var p w + (∑ x, p x * w x - c) ^ 2 := by
  have hvar : var p w = ∑ a, p a * (w a - ∑ x, p x * w x) ^ 2 := rfl
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ x, p x * w x := ⟨_, rfl⟩
  rw [hvar, ← hμ]
  have h : ∀ a, p a * (w a - c) ^ 2 = p a * (w a - μ) ^ 2 + (2 * (μ - c)) * (p a * w a) +
      ((μ - c) ^ 2 - 2 * (μ - c) * μ) * p a := fun a => by ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hs, ← hμ]
  ring

lemma var_le_moment {n : ℕ} (p w : Fin n → ℝ) (hs : ∑ a, p a = 1) (c : ℝ) :
    var p w ≤ ∑ a, p a * (w a - c) ^ 2 := by
  rw [moment_eq p w hs c]
  nlinarith [sq_nonneg (∑ x, p x * w x - c)]

lemma var_smul {n : ℕ} (p v : Fin n → ℝ) (c : ℝ) :
    var p (fun a => c * v a) = c ^ 2 * var p v := by
  have hm : ∑ x, p x * (c * v x) = c * ∑ x, p x * v x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  show ∑ a, p a * (c * v a - ∑ x, p x * (c * v x)) ^ 2 =
    c ^ 2 * ∑ a, p a * (v a - ∑ x, p x * v x) ^ 2
  rw [hm, show c ^ 2 * ∑ a, p a * (v a - ∑ x, p x * v x) ^ 2 =
    ∑ a, c ^ 2 * (p a * (v a - ∑ x, p x * v x) ^ 2) from Finset.mul_sum _ _ _]
  exact Finset.sum_congr rfl (fun a _ => by ring)

lemma vnorm_smul {n : ℕ} (p v : Fin n → ℝ) (c : ℝ) :
    vnorm p (fun a => c * v a) = |c| * vnorm p v := by
  show Real.sqrt (var p (fun a => c * v a)) = |c| * Real.sqrt (var p v)
  rw [var_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vnorm_add_le {n : ℕ} (p u v : Fin n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    vnorm p (fun a => u a + v a) ≤ vnorm p u + vnorm p v := by
  have hvu : 0 ≤ var p u := var_nonneg p u hp
  have hvv : 0 ≤ var p v := var_nonneg p v hp
  have hcs : (∑ a, p a * ((u a - ∑ c, p c * u c) * (v a - ∑ c, p c * v c))) ^ 2 ≤
      var p u * var p v :=
    wcs p (fun a => u a - ∑ c, p c * u c) (fun a => v a - ∑ c, p c * v c) hp
  have hcov : ∑ a, p a * ((u a - ∑ c, p c * u c) * (v a - ∑ c, p c * v c)) ≤
      Real.sqrt (var p u) * Real.sqrt (var p v) := by
    have h := Real.abs_le_sqrt hcs
    rw [Real.sqrt_mul hvu] at h
    exact le_trans (le_abs_self _) h
  have hexp : var p (fun a => u a + v a) = var p u +
      2 * (∑ a, p a * ((u a - ∑ c, p c * u c) * (v a - ∑ c, p c * v c))) + var p v := by
    have hm : ∑ x, p x * (u x + v x) = ∑ x, p x * u x + ∑ x, p x * v x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    show ∑ a, p a * (u a + v a - ∑ x, p x * (u x + v x)) ^ 2 =
      ∑ a, p a * (u a - ∑ x, p x * u x) ^ 2 +
        2 * (∑ a, p a * ((u a - ∑ c, p c * u c) * (v a - ∑ c, p c * v c))) +
        ∑ a, p a * (v a - ∑ x, p x * v x) ^ 2
    have hR : ∑ a, (p a * (u a - ∑ x, p x * u x) ^ 2 +
        2 * (p a * ((u a - ∑ c, p c * u c) * (v a - ∑ c, p c * v c))) +
        p a * (v a - ∑ x, p x * v x) ^ 2) =
      ∑ a, p a * (u a - ∑ x, p x * u x) ^ 2 +
        2 * (∑ a, p a * ((u a - ∑ c, p c * u c) * (v a - ∑ c, p c * v c))) +
        ∑ a, p a * (v a - ∑ x, p x * v x) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hm, ← hR]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  have hA := Real.sqrt_nonneg (var p u)
  have hB := Real.sqrt_nonneg (var p v)
  have hsqA := Real.sq_sqrt hvu
  have hsqB := Real.sq_sqrt hvv
  have hle : var p (fun a => u a + v a) ≤ (Real.sqrt (var p u) + Real.sqrt (var p v)) ^ 2 := by
    rw [hexp]
    nlinarith
  calc vnorm p (fun a => u a + v a) = Real.sqrt (var p (fun a => u a + v a)) := rfl
    _ ≤ Real.sqrt ((Real.sqrt (var p u) + Real.sqrt (var p v)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (var p u) + Real.sqrt (var p v) := Real.sqrt_sq (add_nonneg hA hB)

/-! ### The two key estimates on `tilt` -/

/-- ℓ¹ movement of an exponential tilt is controlled by the standard deviation of the tilt. -/
lemma movement {n : ℕ} (hn : 1 ≤ n) (p z : Fin n → ℝ) (M : ℝ) (hp : ∀ a, 0 < p a)
    (hs : ∑ a, p a = 1) (hM : ∀ a, |z a| ≤ M) :
    ∑ a, |tilt p z a - p a| ≤ Real.sqrt 2 * Real.exp (2 * M) * vnorm p z := by
  have hp0 : ∀ a, 0 ≤ p a := fun a => (hp a).le
  have hZpos := Z_pos hn p z hp
  have hZlow := Z_lower p z M hp0 hs hM
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ c, p c * Real.exp (z c) := ⟨_, rfl⟩
  rw [← hZ] at hZpos hZlow
  have hterm : ∀ a, |tilt p z a - p a| = p a * |Real.exp (z a) - Z| / Z := by
    intro a
    have e : tilt p z a - p a = p a * (Real.exp (z a) - Z) / Z := by
      rw [tilt_apply, ← hZ, eq_div_iff hZpos.ne', sub_mul, div_mul_cancel₀ _ hZpos.ne']
      ring
    rw [e, abs_div, abs_mul, abs_of_pos (hp a), abs_of_pos hZpos]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_div]
  have hT : ∀ a, |Real.exp (z a) - Z| ≤ Real.exp M * ∑ c, p c * |z a - z c| := by
    intro a
    have e : Real.exp (z a) - Z = ∑ c, p c * (Real.exp (z a) - Real.exp (z c)) := by
      have h1 : ∀ c, p c * (Real.exp (z a) - Real.exp (z c)) =
          p c * Real.exp (z a) - p c * Real.exp (z c) := fun c => by ring
      rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
        one_mul, hZ]
    rw [e, Finset.mul_sum]
    calc |∑ c, p c * (Real.exp (z a) - Real.exp (z c))|
        ≤ ∑ c, |p c * (Real.exp (z a) - Real.exp (z c))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, Real.exp M * (p c * |z a - z c|) := Finset.sum_le_sum (fun c _ => by
          rw [abs_mul, abs_of_pos (hp c)]
          have h := abs_exp_sub_le M (z a) (z c) (le_trans (le_abs_self _) (hM a))
            (le_trans (le_abs_self _) (hM c))
          calc p c * |Real.exp (z a) - Real.exp (z c)|
              ≤ p c * (Real.exp M * |z a - z c|) := mul_le_mul_of_nonneg_left h (hp0 c)
            _ = Real.exp M * (p c * |z a - z c|) := by ring)
  have hS : ∑ a, p a * ∑ c, p c * |z a - z c| ≤ Real.sqrt 2 * vnorm p z := by
    have h1 : ∀ a, (∑ c, p c * |z a - z c|) ^ 2 ≤ var p z + (∑ x, p x * z x - z a) ^ 2 := by
      intro a
      have h : (∑ c, p c * |z a - z c|) ^ 2 ≤ ∑ c, p c * |z a - z c| ^ 2 :=
        wmean_sq_le p (fun c => |z a - z c|) hp0 hs
      have h3 : ∑ c, p c * |z a - z c| ^ 2 = ∑ c, p c * (z c - z a) ^ 2 :=
        Finset.sum_congr rfl (fun c _ => by rw [sq_abs]; ring)
      rw [h3, moment_eq p z hs (z a)] at h
      exact h
    have h4 : (∑ a, p a * ∑ c, p c * |z a - z c|) ^ 2 ≤ 2 * var p z := by
      have h : (∑ a, p a * ∑ c, p c * |z a - z c|) ^ 2 ≤
          ∑ a, p a * (∑ c, p c * |z a - z c|) ^ 2 :=
        wmean_sq_le p (fun a => ∑ c, p c * |z a - z c|) hp0 hs
      have h5 : ∑ a, p a * (∑ c, p c * |z a - z c|) ^ 2 ≤
          ∑ a, p a * (var p z + (∑ x, p x * z x - z a) ^ 2) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hp0 a))
      have h6 : ∑ a, p a * (var p z + (∑ x, p x * z x - z a) ^ 2) = 2 * var p z := by
        have h7 : ∀ a, p a * (var p z + (∑ x, p x * z x - z a) ^ 2) =
            var p z * p a + p a * (z a - ∑ x, p x * z x) ^ 2 := fun a => by ring
        have h8 : ∑ a, p a * (z a - ∑ x, p x * z x) ^ 2 = var p z := rfl
        rw [Finset.sum_congr rfl (fun a _ => h7 a), Finset.sum_add_distrib, ← Finset.mul_sum, hs,
          h8]
        ring
      linarith
    have h7 := Real.abs_le_sqrt h4
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h7
    exact le_trans (le_abs_self _) h7
  have hD : ∑ a, p a * |Real.exp (z a) - Z| ≤ Real.exp M * (Real.sqrt 2 * vnorm p z) := by
    calc ∑ a, p a * |Real.exp (z a) - Z|
        ≤ ∑ a, p a * (Real.exp M * ∑ c, p c * |z a - z c|) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hT a) (hp0 a))
      _ = Real.exp M * ∑ a, p a * ∑ c, p c * |z a - z c| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => by ring)
      _ ≤ Real.exp M * (Real.sqrt 2 * vnorm p z) :=
          mul_le_mul_of_nonneg_left hS (Real.exp_pos M).le
  rw [div_le_iff₀ hZpos]
  have hK : 0 ≤ Real.exp M * (Real.sqrt 2 * vnorm p z) :=
    mul_nonneg (Real.exp_pos M).le (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg p z))
  have hEE : Real.exp M * Real.exp (-M) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2M : Real.exp (2 * M) = Real.exp M * Real.exp M := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2M]
  calc ∑ a, p a * |Real.exp (z a) - Z| ≤ Real.exp M * (Real.sqrt 2 * vnorm p z) := hD
    _ = Real.exp M * (Real.sqrt 2 * vnorm p z) * (Real.exp M * Real.exp (-M)) := by
        rw [hEE, mul_one]
    _ ≤ Real.exp M * (Real.sqrt 2 * vnorm p z) * (Real.exp M * Z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZlow (Real.exp_pos M).le) hK
    _ = Real.sqrt 2 * (Real.exp M * Real.exp M) * vnorm p z * Z := by ring

/-- Change of measure: tilting changes a variance by at most a factor `exp (2M)`. -/
lemma var_tilt_le {n : ℕ} (hn : 1 ≤ n) (q z w : Fin n → ℝ) (M : ℝ) (hq : ∀ a, 0 < q a)
    (hs : ∑ a, q a = 1) (hM : ∀ a, |z a| ≤ M) :
    var (tilt q z) w ≤ Real.exp (2 * M) * var q w := by
  have hZpos := Z_pos hn q z hq
  have hZlow := Z_lower q z M (fun a => (hq a).le) hs hM
  have h1 := var_le_moment (tilt q z) w (tilt_sum hn q z hq) (∑ c, q c * w c)
  have h2 : ∀ a, tilt q z a ≤ Real.exp (2 * M) * q a := by
    intro a
    rw [tilt_apply, div_le_iff₀ hZpos]
    have hza : Real.exp (z a) ≤ Real.exp M :=
      Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hM a))
    have hEE : Real.exp (2 * M) * Real.exp (-M) = Real.exp M := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc q a * Real.exp (z a) ≤ q a * Real.exp M := mul_le_mul_of_nonneg_left hza (hq a).le
      _ = Real.exp (2 * M) * q a * Real.exp (-M) := by
          rw [← hEE]
          ring
      _ ≤ Real.exp (2 * M) * q a * ∑ c, q c * Real.exp (z c) :=
          mul_le_mul_of_nonneg_left hZlow (mul_nonneg (Real.exp_pos _).le (hq a).le)
  calc var (tilt q z) w ≤ ∑ a, tilt q z a * (w a - ∑ c, q c * w c) ^ 2 := h1
    _ ≤ ∑ a, (Real.exp (2 * M) * q a) * (w a - ∑ c, q c * w c) ^ 2 :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _))
    _ = Real.exp (2 * M) * var q w := by
        show _ = Real.exp (2 * M) * ∑ a, q a * (w a - ∑ c, q c * w c) ^ 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by ring)

lemma z_bound (η : ℝ) (hη : 0 < η) (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |-η * (2 * x - y)| ≤ 2 * η := by
  rw [abs_mul, abs_neg, abs_of_pos hη]
  have h : |2 * x - y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  nlinarith

/-- The one-step estimate in abstract form. -/
lemma core {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 100)
    (p : Fin n → ℝ) (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (ℓ ℓ' : Fin n → ℝ) (hℓ : ∀ a, 0 ≤ ℓ a ∧ ℓ a ≤ 1) (hℓ' : ∀ a, 0 ≤ ℓ' a ∧ ℓ' a ≤ 1)
    (V' : ℝ) (hV' : vnorm p ℓ' ≤ Real.exp (2 * η) * V') (hV'0 : 0 ≤ V') :
    ∑ a, |tilt p (fun a => -η * (2 * ℓ a - ℓ' a)) a - p a| ≤ 3 * η * (vnorm p ℓ + V') := by
  have hp0 : ∀ a, 0 ≤ p a := fun a => (hp a).le
  have hM : ∀ a, |-η * (2 * ℓ a - ℓ' a)| ≤ 2 * η := fun a => z_bound η hη _ _ (hℓ a) (hℓ' a)
  have hmv := movement hn p (fun a => -η * (2 * ℓ a - ℓ' a)) (2 * η) hp hs hM
  have hz : vnorm p (fun a => -η * (2 * ℓ a - ℓ' a)) = η * vnorm p (fun a => 2 * ℓ a - ℓ' a) := by
    have h := vnorm_smul p (fun a => 2 * ℓ a - ℓ' a) (-η)
    rw [abs_neg, abs_of_pos hη] at h
    exact h
  have hsum : vnorm p (fun a => 2 * ℓ a - ℓ' a) ≤ 2 * vnorm p ℓ + vnorm p ℓ' := by
    have h1 := vnorm_add_le p (fun a => 2 * ℓ a) (fun a => -1 * ℓ' a) hp0
    have h2 : vnorm p (fun a => 2 * ℓ a) = 2 * vnorm p ℓ := by
      have h := vnorm_smul p ℓ 2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      exact h
    have h3 : vnorm p (fun a => -1 * ℓ' a) = vnorm p ℓ' := by
      have h := vnorm_smul p ℓ' (-1)
      rw [abs_neg, abs_one, one_mul] at h
      exact h
    have h4 : (fun a => 2 * ℓ a - ℓ' a) = (fun a => 2 * ℓ a + -1 * ℓ' a) := by
      funext a
      ring
    rw [h4]
    linarith [h1, h2, h3]
  rw [hz] at hmv
  have ha : 0 ≤ vnorm p ℓ := vnorm_nonneg p ℓ
  have hs2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hE4p : 0 < Real.exp (2 * (2 * η)) := Real.exp_pos _
  have hE2p : 0 < Real.exp (2 * η) := Real.exp_pos _
  have hE4 : Real.exp (2 * (2 * η)) ≤ 25 / 24 := by
    have h := exp_mul_one_sub_le (2 * (2 * η))
    nlinarith
  have hE2 : Real.exp (2 * η) ≤ 50 / 49 := by
    have h := exp_mul_one_sub_le (2 * η)
    nlinarith
  have hc : Real.sqrt 2 * Real.exp (2 * (2 * η)) ≤ 3 / 2 := by
    have h := mul_le_mul hs2 hE4 hE4p.le (by norm_num : (0 : ℝ) ≤ 1415 / 1000)
    linarith
  have hcn : 0 ≤ Real.sqrt 2 * Real.exp (2 * (2 * η)) := mul_nonneg hs2n hE4p.le
  have hcE : Real.sqrt 2 * Real.exp (2 * (2 * η)) * Real.exp (2 * η) ≤ 3 := by
    have h := mul_le_mul hc hE2 hE2p.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  have hstep : η * vnorm p (fun a => 2 * ℓ a - ℓ' a) ≤
      η * (2 * vnorm p ℓ + Real.exp (2 * η) * V') :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  have t0 := mul_le_mul_of_nonneg_left hstep hcn
  have t1 : Real.sqrt 2 * Real.exp (2 * (2 * η)) * (η * vnorm p ℓ) ≤ 3 / 2 * (η * vnorm p ℓ) :=
    mul_le_mul_of_nonneg_right hc (mul_nonneg hη.le ha)
  have t2 : Real.sqrt 2 * Real.exp (2 * (2 * η)) * Real.exp (2 * η) * (η * V') ≤ 3 * (η * V') :=
    mul_le_mul_of_nonneg_right hcE (mul_nonneg hη.le hV'0)
  have e1 : Real.sqrt 2 * Real.exp (2 * (2 * η)) * (η * (2 * vnorm p ℓ + Real.exp (2 * η) * V')) =
      2 * (Real.sqrt 2 * Real.exp (2 * (2 * η)) * (η * vnorm p ℓ)) +
        Real.sqrt 2 * Real.exp (2 * (2 * η)) * Real.exp (2 * η) * (η * V') := by ring
  have e2 : 3 * η * (vnorm p ℓ + V') = 2 * (3 / 2 * (η * vnorm p ℓ)) + 3 * (η * V') := by ring
  rw [e1] at t0
  rw [e2]
  linarith

/-! ### The run -/

lemma state_succ {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) :
    G.state η (k + 1) =
      ⟨tilt (G.state η k).x1
          (fun a => -η * (2 * (G.A *ᵥ (G.state η k).x2) a - (G.state η k).prev1 a)),
        tilt (G.state η k).x2
          (fun b => -η * (2 * (G.Bᵀ *ᵥ (G.state η k).x1) b - (G.state η k).prev2 b)),
        G.A *ᵥ (G.state η k).x2, G.Bᵀ *ᵥ (G.state η k).x1⟩ := rfl

lemma x1_succ {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) : G.x1 η (k + 1) = (G.state η k).x1 := by
  unfold Game.x1
  rw [Nat.add_sub_cancel]

lemma x2_succ {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) : G.x2 η (k + 1) = (G.state η k).x2 := by
  unfold Game.x2
  rw [Nat.add_sub_cancel]

lemma l1_succ {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) :
    G.l1 η (k + 1) = G.A *ᵥ G.x2 η (k + 1) := rfl

lemma l2_succ {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) :
    G.l2 η (k + 1) = G.Bᵀ *ᵥ G.x1 η (k + 1) := rfl

lemma mulVec_apply' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : Fin n) :
    (A *ᵥ x) a = ∑ b, A a b * x b := rfl

lemma uniform_pos {n : ℕ} (hn : 1 ≤ n) (a : Fin n) : 0 < uniform n a := by
  have h : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact one_div_pos.mpr h

lemma uniform_sum {n : ℕ} (hn : 1 ≤ n) : ∑ a : Fin n, uniform n a = 1 := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  show ∑ _a : Fin n, (1 / (n : ℝ)) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel h

lemma state_dist {n : ℕ} (hn : 1 ≤ n) (G : Game n) (η : ℝ) (k : ℕ) :
    ((∀ a, 0 < (G.state η k).x1 a) ∧ ∑ a, (G.state η k).x1 a = 1) ∧
      ((∀ a, 0 < (G.state η k).x2 a) ∧ ∑ a, (G.state η k).x2 a = 1) := by
  induction k with
  | zero => exact ⟨⟨uniform_pos hn, uniform_sum hn⟩, ⟨uniform_pos hn, uniform_sum hn⟩⟩
  | succ k ih =>
    rw [state_succ]
    exact ⟨⟨tilt_pos hn _ _ ih.1.1, tilt_sum hn _ _ ih.1.1⟩,
      ⟨tilt_pos hn _ _ ih.2.1, tilt_sum hn _ _ ih.2.1⟩⟩

lemma x1_dist {n : ℕ} (hn : 1 ≤ n) (G : Game n) (η : ℝ) (k : ℕ) :
    (∀ a, 0 < G.x1 η (k + 1) a) ∧ ∑ a, G.x1 η (k + 1) a = 1 := by
  rw [x1_succ]
  exact (state_dist hn G η k).1

lemma prev1_eq {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) : (G.state η k).prev1 = G.l1 η k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [l1_succ, x2_succ, state_succ]

lemma l1_mem {n : ℕ} (hn : 1 ≤ n) (G : Game n) (η : ℝ) (k : ℕ) (a : Fin n) :
    0 ≤ G.l1 η k a ∧ G.l1 η k a ≤ 1 := by
  cases k with
  | zero =>
    have h : G.l1 η 0 = 0 := rfl
    rw [h]
    exact ⟨le_refl _, zero_le_one⟩
  | succ k =>
    rw [l1_succ, x2_succ, mulVec_apply']
    have hd := (state_dist hn G η k).2
    constructor
    · exact Finset.sum_nonneg (fun b _ => mul_nonneg (G.A_mem a b).1 (hd.1 b).le)
    · calc ∑ b, G.A a b * (G.state η k).x2 b ≤ ∑ b, (G.state η k).x2 b :=
            Finset.sum_le_sum (fun b _ => mul_le_of_le_one_left (hd.1 b).le (G.A_mem a b).2)
        _ = 1 := hd.2

lemma x1_rec {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) :
    G.x1 η (k + 1 + 1) =
      tilt (G.x1 η (k + 1)) (fun a => -η * (2 * G.l1 η (k + 1) a - G.l1 η k a)) := by
  rw [x1_succ G η (k + 1), x1_succ G η k, l1_succ G η k, x2_succ G η k, ← prev1_eq G η k,
    state_succ G η k]

lemma v_nonneg {n : ℕ} (G : Game n) (η : ℝ) (k : ℕ) : 0 ≤ G.v η k := by
  cases k with
  | zero => exact le_refl _
  | succ k => exact Real.sqrt_nonneg _

lemma prevVar {n : ℕ} (hn : 1 ≤ n) (G : Game n) (η : ℝ) (hη : 0 < η) (u : ℕ) :
    vnorm (G.x1 η (u + 1)) (G.l1 η u) ≤ Real.exp (2 * η) * G.v η u := by
  cases u with
  | zero =>
    have h1 : G.l1 η 0 = 0 := rfl
    have h2 : G.v η 0 = 0 := rfl
    rw [h1, h2, mul_zero]
    have h3 : vnorm (G.x1 η (0 + 1)) (0 : Fin n → ℝ) = 0 := by simp [vnorm, var]
    exact h3.le
  | succ w =>
    rw [x1_rec G η w]
    have hd := x1_dist hn G η w
    have hM : ∀ a, |-η * (2 * G.l1 η (w + 1) a - G.l1 η w a)| ≤ 2 * η :=
      fun a => z_bound η hη _ _ (l1_mem hn G η (w + 1) a) (l1_mem hn G η w a)
    have hv := var_tilt_le hn (G.x1 η (w + 1))
      (fun a => -η * (2 * G.l1 η (w + 1) a - G.l1 η w a)) (G.l1 η (w + 1)) (2 * η) hd.1 hd.2 hM
    have hE : Real.exp (2 * (2 * η)) = Real.exp (2 * η) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hE] at hv
    have hv2 : G.v η (w + 1) = Real.sqrt (var (G.x1 η (w + 1)) (G.l1 η (w + 1))) := rfl
    rw [hv2]
    calc vnorm (tilt (G.x1 η (w + 1)) (fun a => -η * (2 * G.l1 η (w + 1) a - G.l1 η w a)))
          (G.l1 η (w + 1))
        ≤ Real.sqrt (Real.exp (2 * η) ^ 2 * var (G.x1 η (w + 1)) (G.l1 η (w + 1))) :=
          Real.sqrt_le_sqrt hv
      _ = Real.exp (2 * η) * Real.sqrt (var (G.x1 η (w + 1)) (G.l1 η (w + 1))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

lemma part1 {n : ℕ} (G : Game n) (x y : Fin n → ℝ) :
    ‖G.Bᵀ *ᵥ x - G.Bᵀ *ᵥ y‖ ≤ l1Norm (x - y) := by
  have hnn : 0 ≤ l1Norm (x - y) := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro b
  rw [Real.norm_eq_abs, Pi.sub_apply, mulVec_apply', mulVec_apply', ← Finset.sum_sub_distrib]
  calc |∑ a, (G.Bᵀ b a * x a - G.Bᵀ b a * y a)|
      ≤ ∑ a, |G.Bᵀ b a * x a - G.Bᵀ b a * y a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |(x - y) a| := Finset.sum_le_sum (fun a _ => by
        rw [← mul_sub, abs_mul, Pi.sub_apply, Matrix.transpose_apply]
        have h := G.B_mem a b
        rw [abs_of_nonneg h.1]
        exact mul_le_of_le_one_left (abs_nonneg _) h.2)
    _ = l1Norm (x - y) := rfl

end OHGAux

open OptHedgeGames

theorem solution {n : ℕ} (hn : 1 ≤ n) (G : Game n) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 100)
    (t : ℕ) (ht : 1 ≤ t) :
    ‖G.l2 η (t + 1) - G.l2 η t‖ ≤ l1Norm (G.x1 η (t + 1) - G.x1 η t) ∧
      l1Norm (G.x1 η (t + 1) - G.x1 η t) ≤ 3 * η * (G.v η t + G.v η (t - 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [OHGAux.l2_succ G η (u + 1), OHGAux.l2_succ G η u]
    exact OHGAux.part1 G _ _
  · rw [Nat.add_sub_cancel, OHGAux.x1_rec G η u]
    have hd := OHGAux.x1_dist hn G η u
    exact OHGAux.core hn η hη hη' (G.x1 η (u + 1)) hd.1 hd.2 (G.l1 η (u + 1)) (G.l1 η u)
      (OHGAux.l1_mem hn G η (u + 1)) (OHGAux.l1_mem hn G η u) (G.v η u)
      (OHGAux.prevVar hn G η hη u) (OHGAux.v_nonneg G η u)
