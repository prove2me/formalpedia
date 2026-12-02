-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_square_leading_terms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:42.078287+00:00
-- url     : https://prove2.me/submissions/958765fd-a972-4cb2-9bd0-9cff4d75fa88

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Theorems.hex_21.hex_4d.Thm_UnitaryProducts_PaperProof_scalar_edge_limits
public import Theorems.hex_2b.hex_71.Thm_UnitaryProducts_PaperProof_tendsto_gap_div_cos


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
    Tendsto (fun θ ↦ θ ^ 3 * ((1 / 24 + frameBound (2 * π - θ)) /
      Real.cos ((2 * π - θ) / 4) ^ 2)) (𝓝[>] 0) (𝓝 (8 / π)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * (uniform_c1 (2 * π - θ) *
      walkLogSlope (2 * π - θ) ^ 2)) (𝓝[>] 0) (𝓝 (π / 2)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * (2 * frameLip (2 * π - θ) *
      walkLogSlope (2 * π - θ))) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun θ ↦ θ ^ 3 * ((frameBound (2 * π - θ) - frameBound 0) *
      walkLogSlope (2 * π - θ) ^ 2)) (𝓝[>] 0) (𝓝 (2 * π)) := by
  obtain ⟨hS, hN, hD, _, hC⟩ := scalar_edge_limits
  have hR := tendsto_gap_div_cos
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((hid.div_const 24).add hN).mul (hR.pow 2)
    rw [show (0 / 24 + 1 / (2 * π)) * 4 ^ 2 = 8 / π by ring] at h
    convert h using 1
    exact funext fun θ ↦ by ring
  · have h := hC.mul (hS.pow 2)
    rw [show (1 / (8 * π)) * (2 * π) ^ 2 = π / 2 by field_simp; ring] at h
    convert h using 1
    exact funext fun θ ↦ by ring
  · have h := (hD.const_mul 2).mul hS
    rw [show 2 * (1 / (2 * π)) * (2 * π) = 2 by field_simp] at h
    convert h using 1
    exact funext fun θ ↦ by ring
  · have h := (hN.sub (hid.mul_const (frameBound 0))).mul (hS.pow 2)
    rw [show (1 / (2 * π) - 0 * frameBound 0) * (2 * π) ^ 2 = 2 * π by
      field_simp; ring] at h
    convert h using 1
    exact funext fun θ ↦ by ring
end UnitaryProducts.PaperProof
