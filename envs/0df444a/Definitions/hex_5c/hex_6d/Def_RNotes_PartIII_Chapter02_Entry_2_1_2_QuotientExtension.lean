-- Prove2me | Definitions.hex_5c.hex_6d.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QuotientExtension
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_QuotientExtension
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:59.92979+00:00
-- url     : https://prove2.me/theorems/5c6dd216-17e5-527c-bf96-c0ad529fa672
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_QuotientExtension
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_QuotientExtension` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_QuotientExtension of the rnote repository at 10f18208.

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Local division at a simple zero, for the explicit
theta-addition numerator and denominator. Mathlib pin 8f9d9cff6bd728b17a24e163c9402775d9e6a365. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology

theorem simple_quotient_extension212 (f g : ℂ → ℂ) (s : Set ℂ) (c : ℂ)
    (hs : IsOpen s) (hc : c ∈ s) (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) (hf0 : f c = 0) (hg0 : g c = 0)
    (hgd : deriv g c ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h c ∧
      h =ᶠ[𝓝[≠] c] (fun z => f z / g z) := by
  let h : ℂ → ℂ := fun z => dslope f c z / dslope g c z
  have hfc : DifferentiableAt ℂ (dslope f c) c :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hc)).mpr hf).differentiableAt
      (hs.mem_nhds hc)
  have hgc : DifferentiableAt ℂ (dslope g c) c :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hc)).mpr hg).differentiableAt
      (hs.mem_nhds hc)
  refine ⟨h, hfc.div hgc (by simpa only [dslope_same] using hgd), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz
  dsimp [h]
  rw [dslope_of_ne _ hz, dslope_of_ne _ hz,
    slope_def_field, slope_def_field, hf0, hg0, sub_zero, sub_zero]
  by_cases hg' : g z = 0
  · simp [hg']
  · field_simp [hzc, hg']

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


