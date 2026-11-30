-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_open_cell_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:06:16.829089+00:00
-- url     : https://prove2.me/submissions/baa6450d-b848-42ac-be58-ad1fd9923a48

import Mathlib
import Theorems.hex_f9.hex_21.Thm_AvramDividend_Classical_dividendMeasure_Ioc_rightLimit
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (a b : ℝ≥0) (hab : a < b) :
    (dividendMeasure D ω (Ioo (a : ℝ) (b : ℝ))).toReal =
      D b ω - rightLimit D a ω := by 
  let μ := dividendMeasure D ω
  have h := dividendMeasure_Ioc_rightLimit D hD ω a b
  have hs := dividendMeasure_singleton_eq_rightLimit_sub D hD ω b
  have hset : Ioo (a : ℝ) (b : ℝ) ∪ {(b : ℝ)} = Ioc (a : ℝ) (b : ℝ) := by
    ext t
    simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro (h | rfl)
      · exact ⟨h.1,h.2.le⟩
      · exact ⟨NNReal.coe_lt_coe.mpr hab, le_rfl⟩
    · intro h
      rcases lt_or_eq_of_le h.2 with hlt | he
      · exact Or.inl ⟨h.1,hlt⟩
      · exact Or.inr he
  have hd : Disjoint (Ioo (a : ℝ) (b : ℝ)) ({(b : ℝ)} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]
    simp
  have hu := measure_union (μ := μ) hd (measurableSet_singleton (b : ℝ))
  rw [hset] at hu
  have hfin : μ (Ioo (a : ℝ) (b : ℝ)) ≠ ⊤ := by
    apply ne_of_lt
    apply measure_lt_top_of_subset Ioo_subset_Ioc_self
    exact h.trans_ne ENNReal.ofReal_ne_top
  have hfin2 : μ {(b : ℝ)} ≠ ⊤ := hs.trans_ne ENNReal.ofReal_ne_top
  have he := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add hfin hfin2] at he
  change (μ (Ioc (a : ℝ) (b : ℝ))).toReal = _ at he
  rw [show μ (Ioc (a : ℝ) (b : ℝ)) = _ from h, show μ {(b : ℝ)} = _ from hs] at he
  have hba := avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω hab.le
  have hb := dividendStrategy_le_rightLimit D hD ω b
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hba), ENNReal.toReal_ofReal (sub_nonneg.mpr hb)] at he
  linarith
