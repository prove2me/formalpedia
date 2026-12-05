-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.contDiffOnIoiIffPrimitivePerturbationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:41:24.034883+00:00
-- url     : https://prove2.me/submissions/358578fb-fafd-454c-bcef-6ee4403f57b8


import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory intervalIntegral
open scoped ContDiff

private theorem intervalPrimitiveContDiffSuccOnPositiveV1
    (F : ℝ → ℝ) (n : ℕ)
    (hFmeas : Measurable F)
    (hFI : ∀ x > 0, IntervalIntegrable F volume 0 x)
    (hF : ContDiffOn ℝ n F (Ioi (0 : ℝ))) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1)
      (fun x : ℝ => ∫ s in (0 : ℝ)..x, F s) (Ioi (0 : ℝ)) := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, F s) (F x) x := by
    exact integral_hasDerivAt_right (hFI x hx)
      hFmeas.stronglyMeasurable.stronglyMeasurableAtFilter
      (hF.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx))
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp
  · exact hF.congr (fun x hx => (hd x hx).deriv)

theorem solution
    (F U : ℝ → ℝ) (d b : ℝ) (hd : d ≠ 0)
    (hFmeas : Measurable F)
    (hFI : ∀ x > 0, IntervalIntegrable F volume 0 x)
    (hFcont : ContinuousOn F (Ioi (0 : ℝ)))
    (hU : ∀ x > 0, U x = d * (F x + b * ∫ s in (0 : ℝ)..x, F s))
    (n : ℕ) :
    ContDiffOn ℝ n F (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n U (Ioi (0 : ℝ)) := by
  let J : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, F s
  have hp (m : ℕ) (hm : ContDiffOn ℝ m F (Ioi (0 : ℝ))) :
      ContDiffOn ℝ ((m : ℕ∞ω) + 1) J (Ioi (0 : ℝ)) :=
    intervalPrimitiveContDiffSuccOnPositiveV1 F m hFmeas hFI hm
  constructor
  · intro hFn
    have hJn : ContDiffOn ℝ n J (Ioi (0 : ℝ)) :=
      (hp n hFn).of_le (le_add_of_nonneg_right (by simp))
    have hSmooth : ContDiffOn ℝ n (fun x => d * (F x + b * J x)) (Ioi (0 : ℝ)) :=
      ContDiffOn.mul contDiffOn_const (hFn.add (ContDiffOn.mul contDiffOn_const hJn))
    exact hSmooth.congr hU
  · induction n with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, contDiffOn_zero] using hFcont
    | succ n ih =>
      intro hUn
      have hUn' : ContDiffOn ℝ n U (Ioi (0 : ℝ)) :=
        hUn.of_le (by exact_mod_cast Nat.le_succ n)
      have hJn : ContDiffOn ℝ (n + 1 : ℕ) J (Ioi (0 : ℝ)) := by
        exact_mod_cast (hp n (ih hUn'))
      have hSmooth : ContDiffOn ℝ (n + 1 : ℕ)
          (fun x => d⁻¹ * U x - b * J x) (Ioi (0 : ℝ)) :=
        (ContDiffOn.mul contDiffOn_const hUn).sub (ContDiffOn.mul contDiffOn_const hJn)
      refine hSmooth.congr ?_
      intro x hx
      rw [hU x hx, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, add_sub_cancel_right]
