-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_cell_description
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:23.304959+00:00
-- url     : https://prove2.me/submissions/e32007e8-65c8-46e8-889a-c866c5948003

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Theorems.hex_71.hex_b1.Thm_UnitaryProducts_PaperProof_rounded_cell_iff
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Set Real
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {E : Type*} (H : ℝ → E) (T : ℝ) (j : ℤ) :
    clock ⁻¹' {j} ∩ Icc 0 T =
      {t : ℝ | -(1 / 2 : ℝ) ≤ t - j ∧ t - j < 1 / 2} ∩ Icc 0 T ∧
    ∀ t ∈ clock ⁻¹' {j} ∩ Icc 0 T, H ((clock t : ℝ) / T) = H ((j : ℝ) / T) := by
  constructor
  · ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_setOf_eq,
      rounded_cell_iff]
  · intro t ht
    have hclock : clock t = j := ht.1
    rw [hclock]
end UnitaryProducts.PaperProof
