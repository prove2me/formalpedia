-- Prove2me | Definitions.hex_79.hex_e2.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_RegularizedQuotient
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_RegularizedQuotient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:35:29.427747+00:00
-- url     : https://prove2.me/theorems/79e2361f-0185-58e1-9410-e60733377ab7
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_RegularizedQuotient
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_RegularizedQuotient` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_RegularizedQuotient of the rnote repository at 10f18208.

import Definitions.hex_5c.hex_6d.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QuotientExtension

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Canonical filling of simple removable quotient poles.
The hypotheses are local zero/multiplicity facts, not a periodicity or addition assertion. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology

noncomputable def regularizedQuotient212 (f g : ℂ → ℂ) (x : ℂ) : ℂ :=
  if g x = 0 then deriv f x / deriv g x else f x / g x

theorem regularizedQuotient_differentiableOn212 (f g : ℂ → ℂ) (s : Set ℂ)
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (hzeros : ∀ c ∈ s, g c = 0 → f c = 0 ∧ deriv g c ≠ 0) :
    DifferentiableOn ℂ (regularizedQuotient212 f g) s := by
  intro c hc
  have hfc := hf.differentiableAt (hs.mem_nhds hc)
  have hgc := hg.differentiableAt (hs.mem_nhds hc)
  by_cases hgz : g c = 0
  · obtain ⟨hfz, hgd⟩ := hzeros c hc hgz
    have hdf := ((Complex.differentiableOn_dslope (hs.mem_nhds hc)).mpr hf).differentiableAt (hs.mem_nhds hc)
    have hdg := ((Complex.differentiableOn_dslope (hs.mem_nhds hc)).mpr hg).differentiableAt (hs.mem_nhds hc)
    have hdg0 : dslope g c c ≠ 0 := by simpa only [dslope_same] using hgd
    have hdn : ∀ᶠ z in 𝓝 c, dslope g c z ≠ 0 :=
      hdg.continuousAt.tendsto.eventually (isOpen_compl_singleton.mem_nhds hdg0)
    have he : regularizedQuotient212 f g =ᶠ[𝓝 c]
        (fun z => dslope f c z / dslope g c z) := by
      filter_upwards [hdn] with z hz
      by_cases hzc : z = c
      · subst z
        simp only [regularizedQuotient212, hgz, if_pos, dslope_same]
      · have hzden : z - c ≠ 0 := sub_ne_zero.mpr hzc
        have hgn : g z ≠ 0 := by
          intro h
          apply hz
          rw [dslope_of_ne _ hzc, slope_def_field, h, hgz, sub_self, zero_div]
        simp only [regularizedQuotient212, if_neg hgn,
          dslope_of_ne _ hzc, slope_def_field, hfz, hgz, sub_zero]
        field_simp [hzden, hgn] <;> ring
    exact ((hdf.div hdg hdg0).congr_of_eventuallyEq he).differentiableWithinAt
  · have he : regularizedQuotient212 f g =ᶠ[𝓝 c] (fun z => f z / g z) := by
      filter_upwards [hgc.continuousAt.tendsto.eventually
        (isOpen_compl_singleton.mem_nhds hgz)] with z hz
      have hz' : g z ≠ 0 := by simpa using hz
      simp only [regularizedQuotient212, if_neg hz']
    exact ((hfc.div hgc hgz).congr_of_eventuallyEq he).differentiableWithinAt

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


