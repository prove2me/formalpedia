-- Prove2me | Definitions.hex_db.hex_41.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ScalingDeriv
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ScalingDeriv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:36:05.635778+00:00
-- url     : https://prove2.me/theorems/db412aa2-36b3-5ecf-a727-69dc5ee24f58
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ScalingDeriv
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ScalingDeriv` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ScalingDeriv of the rnote repository at 10f18208.

import Definitions.hex_79.hex_e2.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_RegularizedQuotient

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Differentiating the common theta scaling law at a zero. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology

theorem scaling_deriv_at_zero212 (f : ℂ → ℂ) (Q k x : ℂ)
    (hQ0 : Q ≠ 0) (hk0 : k ≠ 0) (hx0 : x ≠ 0)
    (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hscale : ∀ w : ℂ, w ≠ 0 → f (Q * w) = f w / (w ^ 2 * k))
    (hfx : f x = 0) :
    deriv f (Q * x) = deriv f x / (Q * x ^ 2 * k) := by
  have hdx := (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hx0)).hasDerivAt
  have hdQ := (hf.differentiableAt
    (isOpen_compl_singleton.mem_nhds (mul_ne_zero hQ0 hx0))).hasDerivAt
  have hl := hdQ.comp x ((hasDerivAt_id x).const_mul Q)
  have hden := ((hasDerivAt_id x).pow 2).mul_const k
  have hd0 : x ^ 2 * k ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) hk0
  have hr : HasDerivAt (fun w : ℂ => f w / (w ^ 2 * k))
      (deriv f x / (x ^ 2 * k)) x := by
    convert hdx.div hden hd0 using 1 <;> (try rfl)
    rw [hfx]
    simp only [Pi.pow_apply, id]
    field_simp [hx0, hk0]
    <;> ring
  have he : (fun w : ℂ => f (Q * w)) =ᶠ[𝓝 x]
      (fun w : ℂ => f w / (w ^ 2 * k)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with w hw
    exact hscale w hw
  have hh := hl.deriv.symm.trans (he.deriv_eq.trans hr.deriv)
  simp only [mul_one] at hh
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hQ0 (pow_ne_zero 2 hx0)) hk0)).mpr
  have hh' := (eq_div_iff hd0).mp hh
  convert hh' using 1 <;> (try rfl) <;> ring

theorem regularizedQuotient_scaling212 (f g : ℂ → ℂ) (Q k x : ℂ)
    (hQ0 : Q ≠ 0) (hk0 : k ≠ 0) (hx0 : x ≠ 0)
    (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (hfscale : ∀ w : ℂ, w ≠ 0 → f (Q * w) = f w / (w ^ 2 * k))
    (hgscale : ∀ w : ℂ, w ≠ 0 → g (Q * w) = g w / (w ^ 2 * k))
    (hzeros : g x = 0 → f x = 0 ∧ deriv g x ≠ 0) :
    regularizedQuotient212 f g (Q * x) = regularizedQuotient212 f g x := by
  have hd : x ^ 2 * k ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) hk0
  have hQd : Q * x ^ 2 * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQ0 (pow_ne_zero 2 hx0)) hk0
  by_cases hgz : g x = 0
  · obtain ⟨hfz, hgd⟩ := hzeros hgz
    have hgQ : g (Q * x) = 0 := by rw [hgscale x hx0, hgz, zero_div]
    simp only [regularizedQuotient212, if_pos hgz, if_pos hgQ]
    rw [scaling_deriv_at_zero212 f Q k x hQ0 hk0 hx0 hf hfscale hfz,
      scaling_deriv_at_zero212 g Q k x hQ0 hk0 hx0 hg hgscale hgz]
    field_simp [hQd, hgd] <;> ring
  · have hgQ : g (Q * x) ≠ 0 := by rw [hgscale x hx0]; exact div_ne_zero hgz hd
    simp only [regularizedQuotient212, if_neg hgz, if_neg hgQ]
    rw [hfscale x hx0, hgscale x hx0]
    field_simp [hd, hgz] <;> ring

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


