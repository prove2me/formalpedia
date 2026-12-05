-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.deterministicGouBVUpperEnvelopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:22.20547+00:00
-- url     : https://prove2.me/submissions/b198dd0b-736d-46c0-b4f8-799d182acebc

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
theorem solution (f : ℝ → ℝ) (r d y t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (hf0 : f 0 = 0)
    (hfup : ∀ s u : ℝ, 0 ≤ s → s ≤ u → f u - f s ≤ d*(u-s))
    (hI : IntervalIntegrable (fun s => r*Real.exp (r*s)*f s) volume 0 t) :
    Real.exp (-r*t) *
      (y + (Real.exp (r*t)*f t - ∫ s in (0 : ℝ)..t, r*Real.exp (r*s)*f s)) ≤
      Real.exp (-r*t)*y + (d/r)*(1-Real.exp (-r*t)) := by
  let g := fun s => d*s-f s
  let W := fun s => r*Real.exp (r*s)
  have hWc : Continuous W := by unfold W; fun_prop
  have hWn (s : ℝ) : 0 ≤ W s := mul_nonneg hr.le (Real.exp_nonneg _)
  have hg0 : 0 ≤ g t := by
    have h := hfup 0 t le_rfl ht
    dsimp [g]
    rw [hf0,sub_zero,sub_zero] at h
    linarith
  have hIlin : IntervalIntegrable (fun s => W s*(d*s)) volume 0 t :=
    (hWc.mul (continuous_const.mul continuous_id)).intervalIntegrable ..
  have hIg : IntervalIntegrable (fun s => W s*g s) volume 0 t := by
    simpa only [g,mul_sub] using hIlin.sub hI
  have hW : (∫ s in (0 : ℝ)..t, W s) = Real.exp (r*t) - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s : ℝ => Real.exp (r*s))
      (f' := W) (fun s _ => by
        have h := (((hasDerivAt_id s).const_mul r).exp)
        simpa only [id_eq,mul_one,W,mul_comm] using h)
      (hWc.intervalIntegrable (μ := volume) _ _)
    simpa only [mul_zero,Real.exp_zero] using h
  have hG₁ : (∫ s in (0 : ℝ)..t, W s*g s) ≤ Real.exp (r*t)*g t := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, W s * g t := by
        apply intervalIntegral.integral_mono_on ht hIg
          ((hWc.mul continuous_const).intervalIntegrable ..)
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (hWn s)
        have hh := hfup s t hs.1 hs.2
        dsimp [g]
        nlinarith
      _ = (Real.exp (r*t)-1)*g t := by rw [intervalIntegral.integral_mul_const,hW]
      _ ≤ Real.exp (r*t)*g t := by nlinarith
  have hLin : (∫ s in (0 : ℝ)..t, W s*(d*s)) =
      d*(Real.exp (r*t)*(t-1/r) + 1/r) := by
    let L := fun u : ℝ => d*Real.exp (r*u)*(u-1/r)
    have hD (s : ℝ) : HasDerivAt L (W s*(d*s)) s := by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (r*u)) (Real.exp (r*s)*r) s := by
        simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul r).exp)
      have h2 := (h1.const_mul d).mul ((hasDerivAt_id s).sub_const (1/r))
      have h3 :
          (d*Real.exp (r*s))*1 + (d*(Real.exp (r*s)*r))*(s-1/r) = W s*(d*s) := by
        dsimp [W]
        field_simp [hr.ne']
        <;> ring
      rw [← h3]
      simpa only [L, id_eq, add_comm, Pi.mul_def] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) hIlin]
    simp [L]
    ring
  have hSub : (∫ s in (0 : ℝ)..t, W s*g s) =
      (∫ s in (0 : ℝ)..t, W s*(d*s)) - (∫ s in (0 : ℝ)..t, W s*f s) := by
    simp_rw [g, mul_sub]
    exact intervalIntegral.integral_sub hIlin hI
  rw [hSub,hLin] at hG₁
  have hbase : Real.exp (r*t)*f t - (∫ s in (0 : ℝ)..t, W s*f s) ≤
      (d/r)*(Real.exp (r*t)-1) := by
    dsimp [g] at hG₁
    have hR : d*(Real.exp (r*t)*(t-1/r)+1/r)-Real.exp (r*t)*(d*t-f t) =
        Real.exp (r*t)*f t - (d/r)*(Real.exp (r*t)-1) := by ring
    linarith [hG₁,hR]
  have hCancel : Real.exp (-r*t)*Real.exp (r*t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_left (add_le_add (le_refl y) hbase) (Real.exp_nonneg (-r*t))
  change _ ≤ _
  unfold W at hm
  calc
    _ ≤ Real.exp (-r*t)*(y+(d/r)*(Real.exp (r*t)-1)) := hm
    _ = Real.exp (-r*t)*y + (d/r)*(Real.exp (-r*t)*Real.exp (r*t)-Real.exp (-r*t)) := by ring
    _ = _ := by rw [hCancel]
