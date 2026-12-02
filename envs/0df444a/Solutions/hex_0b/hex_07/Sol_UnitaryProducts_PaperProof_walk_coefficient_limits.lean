-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_coefficient_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:40.619843+00:00
-- url     : https://prove2.me/submissions/6d76168e-79d2-493d-be9e-fc1c59218fe2

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Theorems.hex_21.hex_4d.Thm_UnitaryProducts_PaperProof_scalar_edge_limits
public import Theorems.hex_1b.hex_2b.Thm_UnitaryProducts_PaperProof_walk_square_leading_terms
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
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Tendsto (fun θ ↦ uniform_c0 (2 * π - θ) * walkLogSlope (2 * π - θ) * θ ^ 2)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ walkUniformSecond (2 * π - θ) * θ ^ 2)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ walk_square (2 * π - θ) * θ ^ 3)
      (𝓝[>] 0) (𝓝 (8 / π + 5 * π / 2 + 2)) := by
  obtain ⟨hS, hN, _, hC, _⟩ := scalar_edge_limits
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_⟩
  · have h := hC.mul hS
    rw [show (1 / (2 * π)) * (2 * π) = 1 by field_simp] at h
    convert h using 1
    exact funext fun θ ↦ by ring
  · have h := ((hid.div_const 24).add hN).mul hS
    rw [show (0 / 24 + 1 / (2 * π)) * (2 * π) = 1 by field_simp; ring] at h
    convert h using 1
    exact funext fun θ ↦ by dsimp [walkUniformSecond]; ring
  · obtain ⟨h1, h2, h3, h4⟩ := walk_square_leading_terms
    have h := ((h1.add h2).add h3).add h4
    rw [show 8 / π + π / 2 + 2 + 2 * π = 8 / π + 5 * π / 2 + 2 by ring] at h
    convert h using 1
    exact funext fun θ ↦ by dsimp [walk_square]; ring
end UnitaryProducts.PaperProof
