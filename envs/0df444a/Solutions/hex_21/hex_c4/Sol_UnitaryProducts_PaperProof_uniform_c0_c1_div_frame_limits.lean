-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_c0_c1_div_frame_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:37.311423+00:00
-- url     : https://prove2.me/submissions/7b5d4db4-e7a8-4c89-a80a-f7a7b4faf458

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Theorems.hex_cf.hex_b6.Thm_UnitaryProducts_Paper_walk_constant_limit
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
    let N : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let c₀ := fun w ↦ N w - N (w / 2) / 2
    let c₁ := fun w ↦ c₀ w / 4 + 1 / 64
    Tendsto (fun θ ↦ θ * c₀ (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ * c₁ (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (8 * π))) ∧
    Tendsto (fun θ ↦ c₀ (2 * π - θ) / N (2 * π - θ)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ c₁ (2 * π - θ) / N (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  intro N c₀ c₁
  obtain ⟨_, _, _, _, hN, _, _, hC, _⟩ := walk_constant_limit
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₀ : Tendsto (fun θ ↦ θ * c₀ (2 * π - θ))
      (𝓝[>] 0) (𝓝 (1 / (2 * π))) := by
    have hh := hC.sub (hid.div_const 24)
    simp only [zero_div, sub_zero] at hh
    simpa only [c₀, N, mul_add, mul_one_div, add_sub_cancel_right] using hh
  have h₁ : Tendsto (fun θ ↦ θ * c₁ (2 * π - θ))
      (𝓝[>] 0) (𝓝 (1 / (8 * π))) := by
    have hh := (h₀.div_const 4).add (hid.div_const 64)
    rw [show (1 / (2 * π) / 4 + 0 / 64 : ℝ) = 1 / (8 * π) by ring] at hh
    simpa only [c₁, mul_add, ← mul_div_assoc, mul_one] using hh
  refine ⟨h₀, h₁, ?_, ?_⟩
  · have hh := h₀.div hN (show (1 / (2 * π) : ℝ) ≠ 0 by positivity)
    rw [div_self (show (1 / (2 * π) : ℝ) ≠ 0 by positivity)] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ using mul_div_mul_left _ _ (ne_of_gt hθ)
  · have hh := h₁.div hN (show (1 / (2 * π) : ℝ) ≠ 0 by positivity)
    rw [show (1 / (8 * π)) / (1 / (2 * π)) = (1 / 4 : ℝ) by field_simp; ring] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ using mul_div_mul_left _ _ (ne_of_gt hθ)
end UnitaryProducts.PaperProof
