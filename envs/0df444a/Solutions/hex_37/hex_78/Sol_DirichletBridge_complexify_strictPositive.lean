-- Prove2me | solution 1 for DirichletBridge.complexify_strictPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:53.503587+00:00
-- url     : https://prove2.me/submissions/2a9aa950-2176-4a92-83e4-38c8d37eaa8a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_01.hex_d2.Thm_DirichletBridge_complexDomainL2_inner_re_im

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (hT : ∀ f : DomainL2 Ω, f ≠ 0 → 0 < ⟪T f, f⟫_ℝ)
    (f : ComplexDomainL2 Ω) (hf : f ≠ 0) :
    0 < (⟪complexify Ω T f, f⟫_ℂ).re := by
  have hr : 0 ≤ ⟪T (reL2 Ω f), reL2 Ω f⟫_ℝ := by
    by_cases hzero : reL2 Ω f = 0
    · simp [hzero]
    · exact (hT _ hzero).le
  have hi : 0 ≤ ⟪T (imL2 Ω f), imL2 Ω f⟫_ℝ := by
    by_cases hzero : imL2 Ω f = 0
    · simp [hzero]
    · exact (hT _ hzero).le
  have hne : reL2 Ω f ≠ 0 ∨ imL2 Ω f ≠ 0 := by
    by_cases hre : reL2 Ω f = 0
    · right
      intro him
      apply hf
      apply reL2_imL2_ext Ω
      · simpa using hre
      · simpa using him
    · exact Or.inl hre
  simp only [complexDomainL2_inner_re_im, reL2_complexify, imL2_complexify,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  rcases hne with hre | him
  · exact add_pos_of_pos_of_nonneg (hT _ hre) hi
  · exact add_pos_of_nonneg_of_pos hr (hT _ him)
end DirichletBridge
