-- Prove2me | solution 1 for OpaqueQueue.Equilibrium.consistency_eq_8
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:15:53.736487+00:00
-- url     : https://prove2.me/submissions/5850f281-3f6d-4d66-923d-74574759e60c

import Mathlib
import Definitions.hex_5b.hex_71.Def_OpaqueQueue_Equilibrium_Model

open OpaqueQueue.Equilibrium Real

namespace Opq8SolB

noncomputable def E (P : Params) (n : ℕ) : ℝ := Real.exp (v P n / P.θ)
noncomputable def L (P : Params) (n : ℕ) (y : ℝ) : ℝ := y * E P n + 1 - y
noncomputable def ph (P : Params) (n : ℕ) (y : ℝ) : ℝ := (E P n - 1) / L P n y
noncomputable def M (P : Params) : ℝ := max 1 (E P 0)

lemma M_one (P : Params) : (1:ℝ) ≤ M P := le_max_left _ _

variable (P : Params) (hS : P.Standing)
include hS

lemma E_pos (n : ℕ) : 0 < E P n := Real.exp_pos _

lemma E_le (n : ℕ) : E P n ≤ M P := by
  have hθ := hS.2.2.2.2
  have hμ := hS.2.1
  have hC := hS.2.2.1
  refine le_trans ?_ (le_max_right _ _)
  unfold E
  apply Real.exp_le_exp.2
  apply div_le_div_of_nonneg_right _ hθ.le
  unfold v
  have : 0 ≤ P.C / P.mu * (n : ℝ) := by positivity
  simp; linarith

lemma L_ge (n : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) : 1 - y ≤ L P n y := by
  unfold L; have := E_pos P hS n; nlinarith

lemma L_le (n : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) : L P n y ≤ M P := by
  unfold L
  have h1 := E_le P hS n
  have h2 : (1:ℝ) ≤ M P := le_max_left _ _
  nlinarith

lemma ph_bound (n : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) : |ph P n y| ≤ M P / (1 - y) := by
  unfold ph
  have hL := L_ge P hS n y hy0 hy1
  have hLpos : 0 < L P n y := lt_of_lt_of_le (by linarith) hL
  rw [abs_div, abs_of_pos hLpos]
  have hE : |E P n - 1| ≤ M P := by
    have h1 := E_le P hS n
    have h2 : (1:ℝ) ≤ M P := le_max_left _ _
    have h3 := E_pos P hS n
    rw [abs_le]; constructor <;> linarith
  calc |E P n - 1| / L P n y ≤ M P / L P n y := div_le_div_of_nonneg_right hE hLpos.le
    _ ≤ M P / (1 - y) := div_le_div_of_nonneg_left (by linarith [M_one P])
        (by linarith) hL

lemma log_bound (n : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    |Real.log (L P n y)| ≤ Real.log (M P) - Real.log (1 - y) := by
  have hL := L_ge P hS n y hy0 hy1
  have hL2 := L_le P hS n y hy0 hy1
  have h1y : 0 < 1 - y := by linarith
  have hM1 : (1:ℝ) ≤ M P := le_max_left _ _
  have a1 := Real.log_le_log h1y hL
  have a2 := Real.log_le_log (by linarith) hL2
  have a3 : Real.log (1 - y) ≤ 0 := Real.log_nonpos h1y.le (by linarith)
  have a4 : 0 ≤ Real.log (M P) := Real.log_nonneg hM1
  rw [abs_le]; constructor <;> linarith

lemma summable_bdd (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hgs : Summable g) (f : ℕ → ℝ) (K : ℝ)
    (hf : ∀ n, |f n| ≤ K) : Summable (fun n => g n * f n) := by
  refine Summable.of_norm_bounded (g := fun n => g n * K) (hgs.mul_right K) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 n)]
  exact mul_le_mul_of_nonneg_left (hf n) (hg0 n)

end Opq8SolB

open Opq8SolB in
theorem solution (P : Params) (hS : P.Standing) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hgs : Summable g) (hg1 : ∑' n, g n = 1)
    (hgm : Summable (fun n : ℕ => (n : ℝ) * g n)) (x : ℝ) (hx : IsOptimal P g x) :
    x = ∑' n, joinProb P x n * g n := by
  obtain ⟨⟨hx0, hx1⟩, hopt⟩ := hx
  have hθ : 0 < P.θ := hS.2.2.2.2
  have hjp : ∀ n, joinProb P x n = x * E P n / L P n x := by
    intro n; unfold joinProb L E; congr 1; ring
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · subst h0
    simp [joinProb]
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · subst h1
    have : ∀ n, joinProb P 1 n = 1 := by
      intro n; rw [hjp]; unfold L
      have := E_pos P hS n
      rw [show (1:ℝ) * E P n + 1 - 1 = E P n by ring, one_mul, div_self this.ne']
    simp [this, hg1]
  -- interior case
  have hobj : ∀ y, obj P g y = P.θ * ∑' n, g n * Real.log (L P n y) := by
    intro y; unfold obj L E; rfl
  set Sx := ∑' n, g n * ph P n x with hSx
  -- difference bound: for y in (0,1), obj y - obj x ≥ θ (y - x) S(y)
  have hdiff : ∀ y, 0 < y → y < 1 →
      P.θ * ((y - x) * ∑' n, g n * ph P n y) ≤ obj P g y - obj P g x := by
    intro y hy0 hy1
    rw [hobj, hobj, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    have sy := summable_bdd P hS g hg0 hgs _ _ (fun n => log_bound P hS n y hy0 hy1)
    have sx := summable_bdd P hS g hg0 hgs _ _ (fun n => log_bound P hS n x h0 h1)
    have sp := summable_bdd P hS g hg0 hgs _ _ (fun n => ph_bound P hS n y hy0 hy1)
    rw [← sy.tsum_sub sx, ← tsum_mul_left]
    refine (sp.mul_left (y - x)).tsum_le_tsum (fun n => ?_) (sy.sub sx)
    have hLy : 0 < L P n y := lt_of_lt_of_le (by linarith) (L_ge P hS n y hy0 hy1)
    have hLx : 0 < L P n x := lt_of_lt_of_le (by linarith) (L_ge P hS n x h0 h1)
    have key : (y - x) * ph P n y ≤ Real.log (L P n y) - Real.log (L P n x) := by
      have := Real.log_le_sub_one_of_pos (div_pos hLx hLy)
      rw [Real.log_div hLx.ne' hLy.ne'] at this
      have e : (y - x) * ph P n y = 1 - L P n x / L P n y := by
        unfold ph; field_simp; unfold L; ring
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_left key (hg0 n)
    linarith
  -- S(y) = S(x) - (y - x) T
  have hSy : ∀ y, 0 < y → y < 1 → ∃ T, |T| ≤ M P / (1 - x) * (M P / (1 - y)) ∧
      ∑' n, g n * ph P n y = Sx - (y - x) * T := by
    intro y hy0 hy1
    refine ⟨∑' n, g n * (ph P n x * ph P n y), ?_, ?_⟩
    · have hb : ∀ n, |ph P n x * ph P n y| ≤ M P / (1 - x) * (M P / (1 - y)) := by
        intro n; rw [abs_mul]
        exact mul_le_mul (ph_bound P hS n x h0 h1) (ph_bound P hS n y hy0 hy1) (abs_nonneg _)
          (div_nonneg (by linarith [M_one P]) (by linarith))
      have st := summable_bdd P hS g hg0 hgs _ _ hb
      calc |∑' n, g n * (ph P n x * ph P n y)| ≤ ∑' n, |g n * (ph P n x * ph P n y)| := by
            have := norm_tsum_le_tsum_norm st.norm
            simpa [Real.norm_eq_abs] using this
        _ ≤ ∑' n, g n * (M P / (1 - x) * (M P / (1 - y))) := by
            refine st.abs.tsum_le_tsum (fun n => ?_) (hgs.mul_right _)
            rw [abs_mul, abs_of_nonneg (hg0 n)]
            exact mul_le_mul_of_nonneg_left (hb n) (hg0 n)
        _ = M P / (1 - x) * (M P / (1 - y)) := by rw [tsum_mul_right, hg1, one_mul]
    · have sx := summable_bdd P hS g hg0 hgs _ _ (fun n => ph_bound P hS n x h0 h1)
      have hb : ∀ n, |ph P n x * ph P n y| ≤ M P / (1 - x) * (M P / (1 - y)) := by
        intro n; rw [abs_mul]
        exact mul_le_mul (ph_bound P hS n x h0 h1) (ph_bound P hS n y hy0 hy1) (abs_nonneg _)
          (div_nonneg (by linarith [M_one P]) (by linarith))
      have st := summable_bdd P hS g hg0 hgs _ _ hb
      rw [hSx, ← tsum_mul_left, ← sx.tsum_sub (st.mul_left _)]
      congr 1; funext n
      have hLy : 0 < L P n y := lt_of_lt_of_le (by linarith) (L_ge P hS n y hy0 hy1)
      have hLx : 0 < L P n x := lt_of_lt_of_le (by linarith) (L_ge P hS n x h0 h1)
      unfold ph
      field_simp
      unfold L; ring
  -- S(x) = 0
  set K := M P / (1 - x) * (M P / (1 - (1 + x) / 2)) with hK
  have hKpos : 0 < K := by
    have : (1:ℝ) ≤ M P := le_max_left _ _
    rw [hK]; apply mul_pos <;> apply div_pos <;> linarith
  have hSle : ∀ h, 0 < h → h ≤ (1 - x) / 2 → Sx ≤ h * K := by
    intro h hh hh2
    have hy0 : 0 < x + h := by linarith
    have hy1 : x + h < 1 := by linarith
    obtain ⟨T, hT, hTe⟩ := hSy (x + h) hy0 hy1
    have hd := hdiff (x + h) hy0 hy1
    have hle := hopt (x + h) ⟨hy0.le, hy1.le⟩
    rw [hTe] at hd
    have hneg : h * (Sx - h * T) ≤ 0 := by
      have : P.θ * ((x + h - x) * (Sx - (x + h - x) * T)) ≤ 0 := by linarith
      have e : x + h - x = h := by ring
      rw [e] at this
      by_contra hc; push Not at hc
      have := mul_pos hθ hc; linarith
    have hS' : Sx ≤ h * T := by
      by_contra hc; push Not at hc
      have := mul_pos hh (sub_pos.2 hc); linarith
    have hTb : T ≤ K := by
      have := (abs_le.1 hT).2
      refine le_trans this ?_
      rw [hK]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith [M_one P])
        (by linarith))
      apply div_le_div_of_nonneg_left (by linarith [M_one P]) (by linarith)
      linarith
    nlinarith
  have hSge : ∀ h, 0 < h → h ≤ x / 2 → -(h * K) ≤ Sx := by
    intro h hh hh2
    have hy0 : 0 < x - h := by linarith
    have hy1 : x - h < 1 := by linarith
    obtain ⟨T, hT, hTe⟩ := hSy (x - h) hy0 hy1
    have hd := hdiff (x - h) hy0 hy1
    have hle := hopt (x - h) ⟨hy0.le, hy1.le⟩
    rw [hTe] at hd
    have e : x - h - x = -h := by ring
    rw [e] at hd
    have hpos : 0 ≤ h * (Sx + h * T) := by
      have h3 : P.θ * (-h * (Sx - -h * T)) ≤ 0 := by linarith
      have h4 : -h * (Sx - -h * T) ≤ 0 := by
        by_contra hc; push Not at hc
        have := mul_pos hθ hc; linarith
      nlinarith
    have hS' : -(h * T) ≤ Sx := by
      by_contra hc; push Not at hc
      have := mul_pos hh (show 0 < -(Sx + h * T) by linarith); nlinarith
    have hTb : T ≤ K := by
      have := (abs_le.1 hT).2
      refine le_trans this ?_
      rw [hK]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith [M_one P])
        (by linarith))
      apply div_le_div_of_nonneg_left (by linarith [M_one P]) (by linarith)
      linarith
    nlinarith
  have hS0 : Sx = 0 := by
    apply le_antisymm
    · by_contra hc; push Not at hc
      set h := min ((1 - x) / 2) (Sx / (2 * K))
      have hh : 0 < h := lt_min (by linarith) (div_pos hc (by linarith))
      have := hSle h hh (min_le_left _ _)
      have h2 : h * K ≤ Sx / 2 := by
        have := min_le_right ((1 - x) / 2) (Sx / (2 * K))
        calc h * K ≤ Sx / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
          _ = Sx / 2 := by field_simp
      linarith
    · by_contra hc; push Not at hc
      set h := min (x / 2) (-Sx / (2 * K))
      have hh : 0 < h := lt_min (by linarith) (div_pos (by linarith) (by linarith))
      have := hSge h hh (min_le_left _ _)
      have h2 : h * K ≤ -Sx / 2 := by
        have := min_le_right (x / 2) (-Sx / (2 * K))
        calc h * K ≤ -Sx / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
          _ = -Sx / 2 := by field_simp
      linarith
  -- conclude
  have sx := summable_bdd P hS g hg0 hgs _ _ (fun n => ph_bound P hS n x h0 h1)
  have hterm : ∀ n, joinProb P x n * g n = x * g n + (x * (1 - x)) * (g n * ph P n x) := by
    intro n
    have hLx : 0 < L P n x := lt_of_lt_of_le (by linarith) (L_ge P hS n x h0 h1)
    rw [hjp]; unfold ph
    field_simp
    unfold L; ring
  simp_rw [hterm]
  rw [(hgs.mul_left x).tsum_add (sx.mul_left _), tsum_mul_left, tsum_mul_left, hg1, ← hSx, hS0]
  ring
