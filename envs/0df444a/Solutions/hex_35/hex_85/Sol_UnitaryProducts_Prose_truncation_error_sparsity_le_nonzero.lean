-- Prove2me | solution 1 for UnitaryProducts.Prose.truncation_error_sparsity_le_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:44.340991+00:00
-- url     : https://prove2.me/submissions/f1c456de-72f8-49a4-9da4-62766f98085b

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_5d.hex_33.Thm_UnitaryProducts_Prose_truncation_changed_count_le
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
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (H : ℝ → 𝕄) (k : ℕ) :
    (⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card) ≤
    (⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ H s i j ≠ 0).card) := by
  classical
  have hb (s : Icc (0 : ℝ) 1) : BddAbove (Set.range fun i : Fin d ↦
      (Finset.univ.filter fun j ↦ H s i j ≠ 0).card) := (Set.finite_range _).bddAbove
  have hbpath : BddAbove (Set.range fun s : Icc (0 : ℝ) 1 ↦
      ⨆ i : Fin d, (Finset.univ.filter fun j ↦ H s i j ≠ 0).card) := by
    refine ⟨d, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact ciSup_le' fun i ↦ (Finset.card_filter_le _ _).trans (by simp)
  exact ciSup_mono hbpath fun s ↦
    ciSup_mono (hb s) (fun i ↦ truncation_changed_count_le k (H s) i)
end UnitaryProducts.Prose
