-- Prove2me | solution 1 for RGGThreshold.rbt_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:23:02.118251+00:00
-- url     : https://prove2.me/submissions/e93b4a79-06e8-4de2-a5aa-068298bafdd6

import Mathlib
import Definitions.hex_2c.hex_44.Def_RGGThreshold_rbt
import Theorems.hex_45.hex_9b.Thm_RGGThreshold_rbp_coord
import Theorems.hex_99.hex_9c.Thm_RGGThreshold_rbf52_geo

open MeasureTheory ProbabilityTheory Set RGGThreshold

namespace RBPmain

lemma ipUpTo_comm {n : ℕ} (s : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    ipUpTo s W i j = ipUpTo s W j i := by
  unfold ipUpTo
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

lemma ipUpTo_self_nonneg {n : ℕ} (s : ℕ) (W : Fin n → Fin n → ℝ) (i : Fin n) :
    0 ≤ ipUpTo s W i i := by
  unfold ipUpTo
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]

lemma marg {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ u, f (u i) ∂(Measure.pi μ) = ∫ x, f x ∂(μ i) := by
  rw [← (measurePreserving_eval μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

lemma enlarge (X L Y Z : ℝ) (hX : 0 ≤ X) (hL : 1 ≤ L) (hY : 0 ≤ Y) (hZ : 0 < Z) :
    X * Y / Z ≤ X * L * Y / Z := by
  apply div_le_div_of_nonneg_right _ hZ.le
  have := mul_le_mul_of_nonneg_left hL hX
  rw [mul_one] at this
  exact mul_le_mul_of_nonneg_right this hY

end RBPmain

open RBPmain in
theorem solution : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    (∀ i : Fin n, v < i → sphMarg (d - v.val) (agreeI τ H v t i) ≠ 0) ∧
    ∀ i : Fin n, v < i →
      |∫ u, xtr d t v u i ∂(starLaw n d τ H v t) -
          (lam p H v i / Real.sqrt d + lam p H v i * (zp p - lam p H v i) * ipUpTo v.val (tW t) i v)| ≤
        C * Real.log n ^ B * Real.log d ^ B * n / (d * Real.sqrt d) ∧
      |∫ u, xtr d t v u i ^ 2 ∂(starLaw n d τ H v t) - (1 + zp p * lam p H v i) / d| ≤
        C * Real.log n ^ B * Real.log d ^ B * Real.sqrt n / (d * Real.sqrt d) ∧
      ∫ u, xtr d t v u i ^ 4 ∂(starLaw n d τ H v t) ≤ C * Real.log n ^ B / (d : ℝ) ^ 2 := by
  intro K hK
  obtain ⟨C0, B0, N0, hC0, hco⟩ := rbp_coord
  refine ⟨C0, B0, max N0 20, hC0, ?_⟩
  intro n hn p hp hp3 d hd1 hd2 τ hτ H hH v hv t hproj
  have hnN : N0 ≤ n := le_of_max_le_left hn
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; have := Real.exp_one_lt_d9; linarith
  have hp' : 1 / (n : ℝ) ≤ p := by
    have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : 1 ≤ Real.log n ^ B0 := one_le_pow₀ hlog1
    have h3 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B0 :=
      le_mul_of_one_le_right (by positivity) h2
    rw [one_div]; linarith
  have hd : (n : ℝ) ^ 2 ≤ d := by
    have h1 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (12 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1; linarith
  have hdn : (n : ℝ) ≤ d := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ n) hn0.le; nlinarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hε' : (n : ℝ) / d + 10 * Real.sqrt (n * Real.log n) / d < 1 := by
    have hl : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
    have hs : Real.sqrt (n * Real.log n) ≤ n := by
      rw [Real.sqrt_le_left hn0.le]
      have := mul_le_mul_of_nonneg_left hl hn0.le; nlinarith
    rw [← add_div, div_lt_one hd0]
    have : 20 * (n : ℝ) ≤ n * n := mul_le_mul_of_nonneg_right hn20 hn0.le
    nlinarith
  obtain ⟨hp1, hp2⟩ := hproj
  have hvn : (v.val : ℝ) ≤ n := by exact_mod_cast v.isLt.le
  have hlt : ∀ i : Fin n, v.val ≤ i.val → ipUpTo v.val (tW t) i i < 1 := by
    intro i hi
    have h1 := (abs_le.1 (hp1 i (by omega))).2
    have h2 : (v.val : ℝ) / d ≤ n / d := div_le_div_of_nonneg_right hvn hd0.le
    linarith
  have key : ∀ i : Fin n, v < i →
      sphMarg (d - v.val) (agreeI τ H v t i) ≠ 0 ∧
      |(∫ x, (if |x * rres t i v.val| ≤ 10 * Real.sqrt (Real.log d / d) then x * rres t i v.val
          else 0) ∂(ProbabilityTheory.cond (sphMarg (d - v.val)) (agreeI τ H v t i))) -
        (lam p H v i / Real.sqrt d + lam p H v i * (zp p - lam p H v i) *
          ipUpTo v.val (tW t) i v)| ≤ C0 * Real.log n ^ B0 * n / (d * Real.sqrt d) ∧
      |(∫ x, (if |x * rres t i v.val| ≤ 10 * Real.sqrt (Real.log d / d) then x * rres t i v.val
          else 0) ^ 2 ∂(ProbabilityTheory.cond (sphMarg (d - v.val)) (agreeI τ H v t i))) -
        (1 + zp p * lam p H v i) / d| ≤ C0 * Real.log n ^ B0 * Real.sqrt n / (d * Real.sqrt d) ∧
      (∫ x, (if |x * rres t i v.val| ≤ 10 * Real.sqrt (Real.log d / d) then x * rres t i v.val
          else 0) ^ 4 ∂(ProbabilityTheory.cond (sphMarg (d - v.val)) (agreeI τ H v t i))) ≤
        C0 * Real.log n ^ B0 / (d : ℝ) ^ 2 := by
    intro i hvi
    have hvi' : v.val ≤ i.val := le_of_lt hvi
    obtain ⟨hρ, hρ2⟩ := rbf52_geo t i v.val hvi' (hlt i hvi')
    obtain ⟨hρv, hρv2⟩ := rbf52_geo t v v.val le_rfl (hlt v le_rfl)
    have hρ1 : rres t i v.val ≤ 1 := by
      have h : rres t i v.val ^ 2 ≤ 1 := by
        rw [hρ2]; linarith [ipUpTo_self_nonneg v.val (tW t) i]
      exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).1 h)
    have h1 : |rres t i v.val ^ 2 - (1 - (v.val : ℝ) / d)| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
      rw [hρ2, show 1 - ipUpTo v.val (tW t) i i - (1 - (v.val : ℝ) / d) =
        -(ipUpTo v.val (tW t) i i - (v.val : ℝ) / d) by ring, abs_neg]
      exact hp1 i (by omega)
    have h2 : |rres t v v.val ^ 2 - (1 - (v.val : ℝ) / d)| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
      rw [hρv2, show 1 - ipUpTo v.val (tW t) v v - (1 - (v.val : ℝ) / d) =
        -(ipUpTo v.val (tW t) v v - (v.val : ℝ) / d) by ring, abs_neg]
      exact hp1 v (by omega)
    have hc : |ipUpTo v.val (tW t) i v| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
      rw [ipUpTo_comm]; exact hp2 v i (by omega) hvi
    have hne : v ≠ i := ne_of_lt hvi
    exact hco n hnN p hp' hp3 d hd τ hτ v.val v.isLt (rres t i v.val) (rres t v v.val)
      (ipUpTo v.val (tW t) i v) hρ hρ1 hρv h1 h2 hc (H.Adj v i) (lam p H v i)
      (fun hE => by simp [lam, hne, hE]) (fun hE => by simp [lam, hne, hE])
  refine ⟨fun i hvi => (key i hvi).1, fun i hvi => ?_⟩
  obtain ⟨-, k1, k2, k4⟩ := key i hvi
  have hprob : ∀ j, IsProbabilityMeasure (if v < j then ProbabilityTheory.cond (sphMarg (d - v.val))
      (agreeI τ H v t j) else Measure.dirac (0 : ℝ)) := by
    intro j; split_ifs with h
    · exact cond_isProbabilityMeasure (key j h).1
    · infer_instance
  have hm : ∀ f : ℝ → ℝ, Measurable f → ∫ u, f (u i) ∂(starLaw n d τ H v t) =
      ∫ x, f x ∂(ProbabilityTheory.cond (sphMarg (d - v.val)) (agreeI τ H v t i)) := by
    intro f hf; unfold starLaw; rw [marg _ i f hf, if_pos hvi]
  have hg : Measurable (fun x : ℝ => if |x * rres t i v.val| ≤ 10 * Real.sqrt (Real.log d / d)
      then x * rres t i v.val else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have e1 := hm _ hg
  have e2 := hm _ (hg.pow_const 2)
  have e4 := hm _ (hg.pow_const 4)
  have x1 : (fun u : Fin n → ℝ => xtr d t v u i) = fun u => if |u i * rres t i v.val| ≤
      10 * Real.sqrt (Real.log d / d) then u i * rres t i v.val else 0 := rfl
  have hlogd : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hd0]; have := Real.exp_one_lt_d9; linarith
  have hL : 1 ≤ Real.log d ^ B0 := one_le_pow₀ hlogd
  have hX : 0 ≤ C0 * Real.log n ^ B0 := by positivity
  have hZ : 0 < (d : ℝ) * Real.sqrt d := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [show (∫ u, xtr d t v u i ∂(starLaw n d τ H v t)) = _ from e1]
    exact k1.trans (enlarge _ _ _ _ hX hL (by positivity) hZ)
  · rw [show (∫ u, xtr d t v u i ^ 2 ∂(starLaw n d τ H v t)) = _ from e2]
    exact k2.trans (enlarge _ _ _ _ hX hL (by positivity) hZ)
  · rw [show (∫ u, xtr d t v u i ^ 4 ∂(starLaw n d τ H v t)) = _ from e4]
    exact k4
