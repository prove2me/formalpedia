-- Prove2me | solution 1 for Arxiv2507_18491.reaction_exponentials_decay
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:16:54.443538+00:00
-- url     : https://prove2.me/submissions/18eb16c3-ff15-4c5d-b1b2-cc7ee70048fb

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_decay
open Arxiv2507_18491

lemma vkz_large (k krho : ℝ) (h : k ^ 2 < krho ^ 2) :
    vkz k krho = Complex.I * ((Real.sqrt (krho ^ 2 - k ^ 2) : ℝ) : ℂ) := by
  unfold vkz; rw [if_neg (not_le.2 h)]

lemma tend_s (k : ℝ) : Tendsto (fun x : ℝ => Real.sqrt (x ^ 2 - k ^ 2) - x) atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => k ^ 2 / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := k ^ 2)).div_atTop tendsto_id
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_ge_atTop (|k| + 1)] with x hx
  have hx0 : 0 < x := by linarith [abs_nonneg k]
  have hk2 : k ^ 2 ≤ x ^ 2 := by
    have : |k| ≤ x := by linarith
    nlinarith [sq_abs k, abs_nonneg k]
  set s := Real.sqrt (x ^ 2 - k ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = x ^ 2 - k ^ 2 := Real.mul_self_sqrt (by linarith)
  have hsx : s ≤ x := by
    rw [show x = Real.sqrt (x ^ 2) from (Real.sqrt_sq hx0.le).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), le_div_iff₀ hx0]
  nlinarith

lemma tend_ratio (k1 k2 X Y : ℝ) :
    Tendsto (fun x : ℝ => (Real.sqrt (x ^ 2 - k1 ^ 2) - x) * X - (Real.sqrt (x ^ 2 - k2 ^ 2) - x) * Y)
      atTop (𝓝 0) := by
  have := ((tend_s k1).mul_const X).sub ((tend_s k2).mul_const Y)
  simpa using this

/-- The key asymptotic equivalence. -/
lemma key (k1 k2 X Y : ℝ) :
    Asymptotics.IsEquivalent atTop
      (fun krho : ℝ => Complex.exp (Complex.I * (vkz k1 krho * X - vkz k2 krho * Y)))
      (fun krho : ℝ => ((Real.exp (-(krho * (X - Y))) : ℝ) : ℂ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h1 : Tendsto (fun x : ℝ => Complex.exp
      (((-((Real.sqrt (x ^ 2 - k1 ^ 2) - x) * X - (Real.sqrt (x ^ 2 - k2 ^ 2) - x) * Y)) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have := ((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto 0).comp
      (by simpa using (tend_ratio k1 k2 X Y).neg)
    simp only [Function.comp_apply, Complex.ofReal_zero, Complex.exp_zero] at this
    refine this.congr (fun x => ?_)
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  apply h1.congr'
  filter_upwards [eventually_gt_atTop (max |k1| |k2|)] with x hx
  have hk1 : k1 ^ 2 < x ^ 2 := by
    have : |k1| < x := lt_of_le_of_lt (le_max_left _ _) hx
    nlinarith [sq_abs k1, abs_nonneg k1]
  have hk2 : k2 ^ 2 < x ^ 2 := by
    have : |k2| < x := lt_of_le_of_lt (le_max_right _ _) hx
    nlinarith [sq_abs k2, abs_nonneg k2]
  simp only [Pi.div_apply, vkz_large _ _ hk1, vkz_large _ _ hk2]
  rw [Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma finish (k1 k2 X Y : ℝ) (f : ℝ → ℂ)
    (hf : ∀ krho, f krho = Complex.exp (Complex.I * (vkz k1 krho * X - vkz k2 krho * Y)))
    (D : ℝ) (hD : D = X - Y) (hpos : 0 < X - Y) :
    0 < D ∧ Asymptotics.IsEquivalent atTop f (fun krho => ((Real.exp (-(krho * D)) : ℝ) : ℂ)) := by
  refine ⟨hD ▸ hpos, ?_⟩
  have hf' : f = fun krho => Complex.exp (Complex.I * (vkz k1 krho * X - vkz k2 krho * Y)) :=
    funext hf
  rw [hf', hD]
  exact key k1 k2 X Y

lemma mono {L : ℕ} {d : ℕ → ℝ} (hd : IsInterfaces L d) {i j : ℕ} (hij : i ≤ j) (hj : j < L) :
    d j ≤ d i := by
  rcases hij.lt_or_eq with h | h
  · exact (hd i j h hj).le
  · rw [h]

end Sol_FMM_decay

open Arxiv2507_18491 Sol_FMM_decay in
theorem solution (omega : ℝ) (epsL muL : ℕ → ℝ) (homega : 0 < omega)
    (heps : ∀ j, 0 < epsL j) (hmu : ∀ j, 0 < muL j) (L : ℕ) (d : ℕ → ℝ)
    (hd : IsInterfaces L d) (l l' : ℕ) (a b : Dir) (hab : CompDefined L l l' a b)
    (z z' : ℝ) (hz : InLayer L d l z) (hz' : InLayer L d l' z') :
    0 < vertDist d l l' a b z z' ∧
    Asymptotics.IsEquivalent atTop
      (fun krho : ℝ => Zfun (waveNum omega epsL muL) d l l' a b krho z z')
      (fun krho : ℝ => ((Real.exp (-(krho * vertDist d l l' a b z z')) : ℝ) : ℂ)) := by
  set K := waveNum omega epsL muL
  obtain ⟨hlL, hz1, hz2⟩ := hz
  obtain ⟨hlL', hz1', hz2'⟩ := hz'
  cases a <;> cases b <;> simp only [CompDefined] at hab
  · -- false false
    by_cases h : l ≤ l'
    · have h1 : 1 ≤ l ∧ l' + 1 ≤ L := by omega
      have e1 : z < d (l - 1) := hz1.resolve_left (by omega)
      have e2 : d l' < z' := hz2'.resolve_left (by omega)
      have e3 : d l' ≤ d (l - 1) := mono hd (by omega) (by omega)
      refine finish (K l) (K l') (Arxiv2507_18491.refl d (l - 1) z) (Arxiv2507_18491.refl d l' z')
        _ (fun krho => by simp only [Zfun, h, if_true]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        exact abs_of_pos (by simp only [Arxiv2507_18491.refl]; linarith)
      · simp only [Arxiv2507_18491.refl]; linarith
    · have e1 : z < d (l - 1) := hz1.resolve_left (by omega)
      have e2 : d l' < z' := hz2'.resolve_left (by omega)
      have e3 : d (l - 1) ≤ d l' := mono hd (by omega) (by omega)
      refine finish (K l') (K l) z' z
        _ (fun krho => by simp only [Zfun, h, if_false]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        rw [abs_sub_comm]; exact abs_of_pos (by linarith)
      · linarith
  · -- false true
    by_cases h : l < l'
    · have e1 : z < d (l - 1) := hz1.resolve_left (by omega)
      have e2 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
      have e3 : d (l' - 1) ≤ d (l - 1) := mono hd (by omega) (by omega)
      refine finish (K l) (K l') (Arxiv2507_18491.refl d (l - 1) z) z'
        _ (fun krho => by simp only [Zfun, h, if_true]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        exact abs_of_pos (by simp only [Arxiv2507_18491.refl]; linarith)
      · simp only [Arxiv2507_18491.refl]; linarith
    · have e1 : z < d (l - 1) := hz1.resolve_left (by omega)
      have e2 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
      have e3 : d (l - 1) ≤ d (l' - 1) := mono hd (by omega) (by omega)
      refine finish (K l') (K l) (Arxiv2507_18491.refl d (l' - 1) z') z
        _ (fun krho => by simp only [Zfun, h, if_false]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        rw [abs_sub_comm]; exact abs_of_pos (by simp only [Arxiv2507_18491.refl]; linarith)
      · simp only [Arxiv2507_18491.refl]; linarith
  · -- true false
    by_cases h : l ≤ l'
    · have e1 : d l < z := hz2.resolve_left (by omega)
      have e2 : d l' < z' := hz2'.resolve_left (by omega)
      have e3 : d l' ≤ d l := mono hd (by omega) (by omega)
      refine finish (K l) (K l') z (Arxiv2507_18491.refl d l' z')
        _ (fun krho => by simp only [Zfun, h, if_true]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        exact abs_of_pos (by simp only [Arxiv2507_18491.refl]; linarith)
      · simp only [Arxiv2507_18491.refl]; linarith
    · have e1 : d l < z := hz2.resolve_left (by omega)
      have e2 : d l' < z' := hz2'.resolve_left (by omega)
      have e3 : d l ≤ d l' := mono hd (by omega) (by omega)
      refine finish (K l') (K l) z' (Arxiv2507_18491.refl d l z)
        _ (fun krho => by simp only [Zfun, h, if_false]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        rw [abs_sub_comm]; exact abs_of_pos (by simp only [Arxiv2507_18491.refl]; linarith)
      · simp only [Arxiv2507_18491.refl]; linarith
  · -- true true
    by_cases h : l < l'
    · have e1 : d l < z := hz2.resolve_left (by omega)
      have e2 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
      have e3 : d (l' - 1) ≤ d l := mono hd (by omega) (by omega)
      refine finish (K l) (K l') z z'
        _ (fun krho => by simp only [Zfun, h, if_true]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        exact abs_of_pos (by linarith)
      · linarith
    · have e1 : d l < z := hz2.resolve_left (by omega)
      have e2 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
      have e3 : d l ≤ d (l' - 1) := mono hd (by omega) (by omega)
      refine finish (K l') (K l) (Arxiv2507_18491.refl d (l' - 1) z') (Arxiv2507_18491.refl d l z)
        _ (fun krho => by simp only [Zfun, h, if_false]) _ ?_ ?_
      · simp only [vertDist, effZ, polZ, h, if_true, if_false, Bool.false_eq_true]
        rw [abs_sub_comm]; exact abs_of_pos (by simp only [Arxiv2507_18491.refl]; linarith)
      · simp only [Arxiv2507_18491.refl]; linarith
