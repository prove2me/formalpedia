-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_uniform_coefficient_equivalents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:10.092104+00:00
-- url     : https://prove2.me/submissions/cd74c945-a681-4dcd-b5f5-90fa0fddc8d4

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Theorems.hex_b1.hex_dc.Thm_UnitaryProducts_PaperProof_walk_uniform_coefficient_limits
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkJRSFirst (2 * π - θ))
      (fun θ ↦ 2 / θ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkUniformSecond (2 * π - θ))
      (fun θ ↦ 1 / θ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkUniformSquare (2 * π - θ))
      (fun θ ↦ (4 + π / 2) / θ ^ 3) := by
  have convert_limit (f : ℝ → ℝ) (p : ℕ) (c : ℝ) (hc : c ≠ 0)
      (h : Tendsto (fun θ ↦ f θ * θ ^ p) (𝓝[>] 0) (𝓝 c)) :
      Asymptotics.IsEquivalent (𝓝[>] 0) f (fun θ ↦ c / θ ^ p) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have hh := h.div_const c
    rw [div_self hc] at hh
    simpa only [Pi.div_def, div_div_eq_mul_div] using hh
  obtain ⟨h1, h2, h3⟩ := walk_uniform_coefficient_limits
  exact ⟨convert_limit _ 2 2 (by norm_num) h1,
    convert_limit _ 2 1 one_ne_zero h2,
    convert_limit _ 3 _ (by positivity) h3⟩
end UnitaryProducts.PaperProof
