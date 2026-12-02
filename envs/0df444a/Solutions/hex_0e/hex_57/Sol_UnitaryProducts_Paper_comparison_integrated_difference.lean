-- Prove2me | solution 1 for UnitaryProducts.Paper.comparison_integrated_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:56.762955+00:00
-- url     : https://prove2.me/submissions/74cbc21c-18cc-41af-b810-b2a0b908c886

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_df.hex_4d.Thm_UnitaryProducts_Paper_comparison_of_primitive
public import Theorems.hex_3e.hex_a7.Thm_UnitaryProducts_Prose_regulated_sub
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {K G U V : ℝ → 𝕄} {T : ℝ} (hT : 0 ≤ T)
    (hKr : IsRegulated K 0 T) (hGr : IsRegulated G 0 T)
    (hU : IsEvolution K U 0 T) (hV : IsEvolution G V 0 T) :
    let Y := fun t ↦ ∫ s in 0..t, K s - G s
    star (U T) * (1 - I • Y T) * V T - 1 =
      ∫ t in 0..T, star (U t) * (K t * Y t - Y t * G t) * V t := by
  intro Y
  have hRr := Prose.regulated_sub hKr hGr
  have hi := (hRr : Regulated _ 0 T).intervalIntegrable hT
  refine comparison_of_primitive hT K G U V Y _ (hRr.countable_not_continuousWithinAt hT)
    hKr hGr hU hV
    ((intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).mono Icc_subset_uIcc)
    (by simp [Y]) (fun t ht hn ↦ ?_)
  exact intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self ht))))
    ⟨Ioc 0 T, Ioc_mem_nhds ht.1 ht.2, hi.1.aestronglyMeasurable⟩
    ((not_not.mp (fun hc ↦ hn ⟨Ioo_subset_Icc_self ht, hc⟩)).continuousAt (Icc_mem_nhds ht.1 ht.2))
end UnitaryProducts.Paper
