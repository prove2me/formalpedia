-- Prove2me | Definitions.hex_ea.hex_02.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_PeriodHelpers
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_PeriodHelpers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:01.632213+00:00
-- url     : https://prove2.me/theorems/ea02110d-bfac-54fd-ac33-6fb866bc6b71
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_PeriodHelpers
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_PeriodHelpers` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_PeriodHelpers of the rnote repository at 70aab5fc.

import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED SOURCE CANDIDATE; NOT RUN.
Source APIs inspected at Mathlib v4.28.0 =
8f9d9cff6bd728b17a24e163c9402775d9e6a365.
These small helpers do not assert or assume the target coefficient vanishing.
The lead must elaborate and audit them before integration.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open UpperHalfPlane

noncomputable def eta24 (z : ℂ) : ℂ := ModularForm.eta z ^ 24

theorem eta24_ne_zero_candidate {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : eta24 z ≠ 0 := by
  exact pow_ne_zero 24 (ModularForm.eta_ne_zero hz)

theorem eta24_differentiableAt_candidate {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : DifferentiableAt ℂ eta24 z := by
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24

/-- The pinned Poincare theorem gives a primitive on the whole upper half-plane,
not merely on a disk. -/
theorem exists_upperHalfPlane_primitive_candidate (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    ∃ F : ℂ → ℂ, ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z := by
  have hc : Convex ℝ upperHalfPlaneSet := convex_halfSpace_im_gt 0
  obtain ⟨F, hF⟩ := hc.exists_forall_hasDerivWithinAt hf
  exact ⟨F, fun z hz =>
    (hF z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)⟩

/-- Pure period algebra. In the application S and T are the two Mobius maps
on the upper half-plane; only their action identities are needed, not a PSL quotient. -/
theorem period_constants_vanish_candidate {α : Type*}
    (S T : α → α) (F : α → ℂ) (cS cT : ℂ) (z : α)
    (hSS : S (S z) = z)
    (hST : S (T (S (T (S (T z))))) = z)
    (hS : ∀ w, F (S w) = F w + cS)
    (hT : ∀ w, F (T w) = F w + cT) : cS = 0 ∧ cT = 0 := by
  have h2 := congrArg F hSS
  have h3 := congrArg F hST
  simp only [hS, hT] at h2 h3
  constructor
  · linear_combination (1 / 2 : ℂ) * h2
  · linear_combination (1 / 3 : ℂ) * h3 - (1 / 2 : ℂ) * h2

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


