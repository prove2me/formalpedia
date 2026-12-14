-- Prove2me | Definitions.hex_62.hex_19.Def_RNotes_P2M_PartI_theorem_15_10_2_a_aux
-- name    : RNotes_P2M_PartI_theorem_15_10_2_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T09:14:52.335672+00:00
-- url     : https://prove2.me/theorems/621999b1-95b4-516c-91a8-b8719e69ce9d
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_15_10_2_a_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_15_10_2_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_15_10_2_a_aux of the rnote repository at d8d674d3.

import Definitions.hex_e5.hex_e9.Def_RNotes_P2M_PartI_theorem_15_10_2_b_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter15.Entry_15_8_1

namespace RamanujanLostNotebook.PartI

/-- The decreasing angle substitution for Theorem 15.10.2(a). -/
noncomputable def A0 (t : ℝ) : ℝ := Real.arcsin (Real.sqrt (1 / (4 * v6 t + 1)))

/-- The partial integral for Theorem 15.10.2(a). -/
noncomputable def G6A (t : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ φ in A0 t..(Real.pi/2), ell6 φ

lemma A0_zero : A0 0 = Real.pi / 2 := by
  have h : v6 0 = 0 := by simp [v6, ch15V6]
  unfold A0
  rw [h]
  norm_num

lemma G6A_zero : G6A 0 = 0 := by
  simp [G6A, A0_zero]

lemma A0_contOn {q : ℝ} (hq1 : q < 1) : ContinuousOn A0 (Set.Icc 0 q) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have hv := v6_continuousAt ht.1 (ht.2.trans_lt hq1)
  have hU : ContinuousAt (fun u => 4 * v6 u + 1) t :=
    (continuousAt_const.mul hv).add continuousAt_const
  have hUpos : 0 < 4 * v6 t + 1 := by
    have hv0 : 0 ≤ v6 t := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simp [v6, ch15V6]
      · exact (v6_pos htpos (ht.2.trans_lt hq1)).le
    linarith
  have hdiv : ContinuousAt (fun u => 1 / (4 * v6 u + 1)) t :=
    continuousAt_const.div hU hUpos.ne'
  have hsqrt : ContinuousAt (fun u => Real.sqrt (1 / (4 * v6 u + 1))) t :=
    Real.continuous_sqrt.continuousAt.comp hdiv
  have hsin : ContinuousAt (fun u => Real.arcsin (Real.sqrt (1 / (4 * v6 u + 1)))) t :=
    Real.continuous_arcsin.continuousAt.comp hsqrt
  exact hsin

lemma G6A_contOn {q : ℝ} (hq1 : q < 1) : ContinuousOn G6A (Set.Icc 0 q) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have hAat : ContinuousAt A0 t := by
    have hv := v6_continuousAt ht.1 (ht.2.trans_lt hq1)
    have hU : ContinuousAt (fun u => 4 * v6 u + 1) t :=
      (continuousAt_const.mul hv).add continuousAt_const
    have hUpos : 0 < 4 * v6 t + 1 := by
      have hv0 : 0 ≤ v6 t := by
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · simp [v6, ch15V6]
        · exact (v6_pos htpos (ht.2.trans_lt hq1)).le
      linarith
    have hdiv : ContinuousAt (fun u => 1 / (4 * v6 u + 1)) t :=
      continuousAt_const.div hU hUpos.ne'
    have hsqrt : ContinuousAt (fun u => Real.sqrt (1 / (4 * v6 u + 1))) t :=
      Real.continuous_sqrt.continuousAt.comp hdiv
    exact Real.continuous_arcsin.continuousAt.comp hsqrt
  have hΦ : ContinuousAt (fun u => ∫ φ in (Real.pi/2)..u, ell6 φ) (A0 t) :=
    (g_cont.integral_hasStrictDerivAt (Real.pi/2) (A0 t)).hasDerivAt.continuousAt
  have hcomp : ContinuousAt (fun u => ∫ φ in (Real.pi/2)..A0 u, ell6 φ) t :=
    hΦ.comp hAat
  have hG : ContinuousAt G6A t := by
    have h := hcomp.const_mul (-(1/2 : ℝ))
    have h' : (fun u => -(1/2 : ℝ) * ∫ φ in (Real.pi/2)..A0 u, ell6 φ) = G6A := by
      funext u
      rw [G6A, intervalIntegral.integral_symm]
      ring
    rwa [h'] at h
  exact hG

/-- Derivative of the decreasing angle substitution. -/
lemma A0_deriv {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt A0 (-P6 t / Real.sqrt t * Real.sqrt (1+16*v6 t) / Real.sqrt (1+4*v6 t)) t := by
  have hv := v6_pos ht ht1
  have hd := v6_hasDerivAt_radical ht ht1
  have hU : 0 < 4 * v6 t + 1 := by linarith
  have hg : HasDerivAt (fun u : ℝ => 1/(4*u+1)) (-4/(4*v6 t+1)^2) (v6 t) := by
    have h : HasDerivAt (fun u : ℝ => 4*u+1) 4 (v6 t) := by
      have h1 : HasDerivAt (fun u : ℝ => 4*u) 4 (v6 t) := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id (v6 t)).const_mul (4:ℝ)
      exact h1.add_const 1
    have hne : 4*v6 t+1 ≠ 0 := by linarith
    have hinv : HasDerivAt (fun u : ℝ => (4*u+1)⁻¹) (-4/(4*v6 t+1)^2) (v6 t) :=
      h.inv hne
    simpa only [one_div] using hinv
  have hgpos : 0 < 1/(4*v6 t+1) := by positivity
  have hsqrt : HasDerivAt (fun u => Real.sqrt (1/(4*u+1)))
      (1/(2*Real.sqrt (1/(4*v6 t+1))) * (-4/(4*v6 t+1)^2)) (v6 t) := by
    have h := hg.sqrt hgpos.ne'
    have e : 1/(2*Real.sqrt (1/(4*v6 t+1))) * (-4/(4*v6 t+1)^2)
        = -4/(4*v6 t+1)^2 / (2*Real.sqrt (1/(4*v6 t+1))) := by ring
    rw [e]; exact h
  have hy1 : Real.sqrt (1/(4*v6 t+1)) ≠ 1 := by
    have : Real.sqrt (1/(4*v6 t+1)) < 1 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
      simpa using (div_lt_one (by linarith : (0:ℝ) < 4*v6 t+1)).mpr
        (by linarith : (1:ℝ) < 4*v6 t+1)
    linarith
  have hy2 : Real.sqrt (1/(4*v6 t+1)) ≠ -1 := by
    have : 0 < Real.sqrt (1/(4*v6 t+1)) := Real.sqrt_pos.2 hgpos
    linarith
  have harcsin : HasDerivAt (fun u => Real.arcsin u)
      (1/Real.sqrt (1 - (Real.sqrt (1/(4*v6 t+1)))^2)) (Real.sqrt (1/(4*v6 t+1))) :=
    Real.hasDerivAt_arcsin hy2 hy1
  have houter : HasDerivAt (fun u => Real.arcsin (Real.sqrt (1/(4*u+1))))
      ((1/Real.sqrt (1 - (Real.sqrt (1/(4*v6 t+1)))^2)) *
        (1/(2*Real.sqrt (1/(4*v6 t+1))) * (-4/(4*v6 t+1)^2))) (v6 t) := by
    have h := harcsin.comp (v6 t) hsqrt
    simpa [Function.comp_def] using h
  have hcomp := houter.comp t hd
  have hval : (1/Real.sqrt (1 - (Real.sqrt (1/(4*v6 t+1)))^2)) *
      (1/(2*Real.sqrt (1/(4*v6 t+1))) * (-4/(4*v6 t+1)^2)) *
      (P6 t / Real.sqrt t * Real.sqrt (v6 t * (1+4*v6 t) * (1+16*v6 t))) =
      -P6 t / Real.sqrt t * Real.sqrt (1+16*v6 t) / Real.sqrt (1+4*v6 t) := by
    have hysq : (Real.sqrt (1/(4*v6 t+1)))^2 = 1/(4*v6 t+1) := Real.sq_sqrt (by positivity)
    have hrad : Real.sqrt (1 - (Real.sqrt (1/(4*v6 t+1)))^2) =
        2*Real.sqrt (v6 t) / Real.sqrt (4*v6 t+1) := by
      rw [hysq]
      have he : 1 - 1/(4*v6 t+1) = 4*v6 t/(4*v6 t+1) := by field_simp; ring
      rw [he, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      rw [show Real.sqrt 4 = 2 by norm_num]
    have hsqrt_y : Real.sqrt (1/(4*v6 t+1)) = 1/Real.sqrt (4*v6 t+1) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_one]
    have houter_val : (1/Real.sqrt (1 - (Real.sqrt (1/(4*v6 t+1)))^2)) *
        (1/(2*Real.sqrt (1/(4*v6 t+1))) * (-4/(4*v6 t+1)^2)) =
        -1/(Real.sqrt (v6 t) * (4*v6 t+1)) := by
      rw [hrad, hsqrt_y]
      have hspos : 0 < Real.sqrt (v6 t) := Real.sqrt_pos.2 hv
      have hUpos : 0 < Real.sqrt (4*v6 t+1) := Real.sqrt_pos.2 hU
      have hs2 : Real.sqrt (4*v6 t+1) ^ 2 = 4*v6 t+1 := Real.sq_sqrt hU.le
      generalize Real.sqrt (4*v6 t+1) = s at hs2 hUpos ⊢
      rw [← hs2]
      field_simp
      ring
    rw [houter_val]
    have hrad2 : Real.sqrt (v6 t * (1+4*v6 t) * (1+16*v6 t)) =
        Real.sqrt (v6 t) * Real.sqrt (1+4*v6 t) * Real.sqrt (1+16*v6 t) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hv.le]
    rw [hrad2]
    have hspos : 0 < Real.sqrt (v6 t) := Real.sqrt_pos.2 hv
    have hUpos : 0 < Real.sqrt (1+4*v6 t) := Real.sqrt_pos.2 (by linarith)
    have hVpos : 0 < Real.sqrt (1+16*v6 t) := Real.sqrt_pos.2 (by linarith)
    have htpos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have ha2 : Real.sqrt (1+4*v6 t) ^ 2 = 4*v6 t+1 := by
      rw [Real.sq_sqrt (by linarith)]; ring
    generalize Real.sqrt (1+4*v6 t) = a at ha2 hUpos ⊢
    rw [← ha2]
    field_simp
  rwa [hval] at hcomp

/-- The derivative of the partial integral for Theorem 15.10.2(a). -/
lemma G6A_deriv {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt G6A (P6 t / Real.sqrt t) t := by
  have hv := v6_pos ht ht1
  have hA := A0_deriv ht ht1
  have hΦ : HasDerivAt (fun u => ∫ φ in (Real.pi/2)..u, ell6 φ) (ell6 (A0 t)) (A0 t) :=
    (g_cont.integral_hasStrictDerivAt (Real.pi/2) (A0 t)).hasDerivAt
  have hcomp : HasDerivAt (fun u => ∫ φ in (Real.pi/2)..A0 u, ell6 φ)
      (ell6 (A0 t) * (-P6 t / Real.sqrt t * Real.sqrt (1+16*v6 t) / Real.sqrt (1+4*v6 t))) t :=
    hΦ.comp t hA
  have hG : HasDerivAt G6A (-(1/2 : ℝ) *
      (ell6 (A0 t) * (-P6 t / Real.sqrt t * Real.sqrt (1+16*v6 t) / Real.sqrt (1+4*v6 t)))) t := by
    have h := hcomp.const_mul (-(1/2 : ℝ))
    have h' : (fun u => -(1/2 : ℝ) * ∫ φ in (Real.pi/2)..A0 u, ell6 φ) = G6A := by
      funext u
      rw [G6A, intervalIntegral.integral_symm]
      ring
    rwa [h'] at h
  convert hG using 1
  have hsin : Real.sin (A0 t) ^ 2 = 1/(4*v6 t+1) := by
    unfold A0
    rw [Real.sin_arcsin]
    · rw [Real.sq_sqrt (by positivity)]
    · have : 0 ≤ Real.sqrt (1/(4*v6 t+1)) := Real.sqrt_nonneg _
      linarith
    · have : Real.sqrt (1/(4*v6 t+1)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact (div_le_one (by positivity)).mpr (by linarith [hv])
      linarith
  have hell : ell6 (A0 t) = 2 * Real.sqrt (1+4*v6 t) / Real.sqrt (1+16*v6 t) := by
    unfold ell6
    rw [hsin]
    have e : 1 - (3/4:ℝ) * (1/(4*v6 t+1)) =
        (Real.sqrt (1+16*v6 t) / (2 * Real.sqrt (1+4*v6 t)))^2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      norm_num
      field_simp
      ring
    rw [e, Real.sqrt_sq (div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)).le]
    field_simp
  rw [hell]
  have hapos : 0 < Real.sqrt (1+4*v6 t) := Real.sqrt_pos.2 (by positivity)
  have hcpos : 0 < Real.sqrt (1+16*v6 t) := Real.sqrt_pos.2 (by positivity)
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  field_simp [hapos.ne', hcpos.ne', hspos.ne']

end RamanujanLostNotebook.PartI
end


