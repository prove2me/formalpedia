-- Prove2me | Definitions.hex_dc.hex_f3.Def_RNotes_PartIII_Chapter06_EtaSPhase
-- name    : RNotes_PartIII_Chapter06_EtaSPhase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:29.035879+00:00
-- url     : https://prove2.me/theorems/dcf37042-d2f3-5928-be13-e3a9d2821282
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaSPhase
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaSPhase` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaSPhase of the rnote repository at 70aab5fc.

import Definitions.hex_53.hex_25.Def_RNotes_PartIII_Chapter06_EtaPhaseLift
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaSPhase
open Complex Set

/-- The principal analytic square-root multiplier on the upper half plane. -/
noncomputable def sFactor (z : ℂ) : ℂ := (-I * z) ^ (1 / 2 : ℂ)

theorem sFactor_sq (z : ℂ) : sFactor z ^ 2 = -I * z := by
  simpa [sFactor, one_div] using Complex.cpow_nat_inv_pow (-I * z) (n := 2) (by decide)

theorem sFactor_twentyfourth (z : ℂ) : sFactor z ^ 24 = z ^ 12 := by
  rw [show (24 : ℕ) = 2 * 12 by decide, pow_mul, sFactor_sq, mul_pow]
  have hI : (-I : ℂ) ^ 12 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul]
    norm_num [neg_pow, Complex.I_pow_four]
  rw [hI, one_mul]

theorem sFactor_I : sFactor I = 1 := by
  simp [sFactor]

theorem sFactor_ne_zero {z : ℂ} (hz : 0 < z.im) : sFactor z ≠ 0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  apply mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
  intro h
  simpa [h] using hz

theorem sFactor_continuousOn : ContinuousOn sFactor {z : ℂ | 0 < z.im} := by
  apply ContinuousOn.cpow_const (continuous_const.mul continuous_id).continuousOn
  intro z hz
  left
  simpa using hz

theorem inversion_continuousOn :
    ContinuousOn (fun z : ℂ => -1 / z) {z : ℂ | 0 < z.im} := by
  apply continuousOn_const.div continuousOn_id
  intro z hz h
  change z = 0 at h
  simpa [h] using hz

theorem inversion_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  simpa [div_eq_mul_inv, Complex.inv_im] using
    div_pos hz (Complex.normSq_pos.mpr hz0)

/-- The eta S phase is determined without evaluating eta(i): the S-fixed point i
and the principal multiplier's value 1 suffice. -/
theorem S_of_twentyfourth (f : ℂ → ℂ)
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hfn : ∀ z, 0 < z.im → f z ≠ 0)
    (hS : ∀ z, 0 < z.im → f (-1 / z) ^ 24 = z ^ 12 * f z ^ 24)
    {z : ℂ} (hz : 0 < z.im) : f (-1 / z) = sFactor z * f z := by
  have hcomp : ContinuousOn (fun z : ℂ => f (-1 / z)) {z : ℂ | 0 < z.im} :=
    hf.comp inversion_continuousOn (fun _ hw => inversion_im_pos hw)
  have heq := EtaPhaseLift.normalized_twentyfourth_eqOn
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z : ℂ => f (-1 / z)) (fun z => sFactor z * f z)
    hcomp (sFactor_continuousOn.mul hf)
    (fun w hw => mul_ne_zero (sFactor_ne_zero hw) (hfn w hw))
    (fun w hw => by rw [mul_pow, sFactor_twentyfourth]; exact hS w hw)
    (x₀ := I) (by simp)
    (by change f (-1 / I) = sFactor I * f I; rw [sFactor_I, one_mul]; congr 1; norm_num)
  exact heq hz

end RNotes.PartIII.Chapter06.EtaSPhase


