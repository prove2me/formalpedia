-- Prove2me | solution 1 for UnitaryProducts.Prose.sharp_evolution_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:14.121843+00:00
-- url     : https://prove2.me/submissions/bf704a98-afc6-4557-ab59-1810e46ee0ae

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Theorems.hex_4a.hex_9a.Thm_UnitaryProducts_Prose_localSteps_hasDerivAt_sharpEvolution
public import Theorems.hex_b4.hex_42.Thm_UnitaryProducts_Prose_localSteps_isHermitian_sharpFamily
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {T : ℝ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) :
    U T = evol (Matrix.diagonal ![(1 : ℂ), -1]) (T / 3) := by
  obtain ⟨hUc, hU0, -, S, hS, hUd⟩ := hU
  have hV := localSteps_hasDerivAt_sharpEvolution hT.ne'
  have heq := UnitaryProducts.evolution_eq_of_solves_off_countable (T := T) S ∅ hS
    countable_empty (fun t _ ↦ localSteps_isHermitian_sharpFamily (t / T)) hUc
    (fun t _ ↦ (hV t).continuousAt.continuousWithinAt) hU0
    (by simp [UnitaryProducts.evol_zero])
    (fun t ht htS ↦ hUd t (Ioo_subset_Icc_self ht) htS)
    (fun t _ _ ↦ (hV t).hasDerivWithinAt) ⟨hT.le, le_rfl⟩
  rw [heq]
  congr 1
  field_simp
end UnitaryProducts.Prose
