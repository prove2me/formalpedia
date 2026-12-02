-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalar_edge_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:24.398861+00:00
-- url     : https://prove2.me/submissions/64018242-b677-4944-a77a-3abb8f049e10

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Theorems.hex_21.hex_c4.Thm_UnitaryProducts_PaperProof_uniform_c0_c1_div_frame_limits
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_cf.hex_b6.Thm_UnitaryProducts_Paper_walk_constant_limit
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed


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
    Tendsto (fun θ ↦ θ * walkLogSlope (2 * π - θ)) (𝓝[>] 0) (𝓝 (2 * π)) ∧
    Tendsto (fun θ ↦ θ * frameBound (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ ^ 2 * frameLip (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ * uniform_c0 (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ * uniform_c1 (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (8 * π))) := by
  obtain ⟨_, _, hS, _, hN, hD, _, _, _⟩ := walk_constant_limit
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hS.congr'
    filter_upwards [hev] with θ hθ
    rw [walkLogSlope_closed (by linarith [hθ.2, pi_pos]) (by linarith [hθ.1])]
  · apply hN.congr'
    filter_upwards [hev] with θ hθ
    rw [(paper_series_eq (by linarith [hθ.2, pi_pos] : 0 ≤ 2 * π - θ)
      (by linarith [hθ.1] : 2 * π - θ < 2 * π)).1]
  · apply hD.congr'
    filter_upwards [hev] with θ hθ
    rw [(paper_series_eq (by linarith [hθ.2, pi_pos] : 0 ≤ 2 * π - θ)
      (by linarith [hθ.1] : 2 * π - θ < 2 * π)).2]
  · apply uniform_c0_c1_div_frame_limits.1.congr'
    filter_upwards [hev] with θ hθ
    have hw0 : 0 ≤ 2 * π - θ := by linarith [hθ.2, pi_pos]
    have hw : 2 * π - θ < 2 * π := by linarith [hθ.1]
    rw [(paper_series_eq hw0 hw).1,
      (paper_series_eq (by positivity : 0 ≤ (2 * π - θ) / 2)
        (by linarith : (2 * π - θ) / 2 < 2 * π)).1]
    rfl
  · apply uniform_c0_c1_div_frame_limits.2.1.congr'
    filter_upwards [hev] with θ hθ
    have hw0 : 0 ≤ 2 * π - θ := by linarith [hθ.2, pi_pos]
    have hw : 2 * π - θ < 2 * π := by linarith [hθ.1]
    rw [(paper_series_eq hw0 hw).1,
      (paper_series_eq (by positivity : 0 ≤ (2 * π - θ) / 2)
        (by linarith : (2 * π - θ) / 2 < 2 * π)).1]
    rfl
end UnitaryProducts.PaperProof
