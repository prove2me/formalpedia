-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspDecay.exists_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:08.974378+00:00
-- url     : https://prove2.me/submissions/af20b62a-3ec3-40a2-a13b-9de6c733174b

import Mathlib
import Definitions.hex_76.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBoundOfIsBigO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Asymptotics CongruenceSubgroup ModularFormClass
open scoped Real MatrixGroups Modular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspDecay
namespace GlobalTheory.CompanionTheory.CuspDecay
theorem _root_.solution {f : ℍ → ℂ} {e C : ℝ}
    (hO : f =O[atImInfty] fun τ ↦ Real.exp (-2 * π * τ.im))
    (hC : ∀ τ : ℍ, ‖f τ‖ ≤ C / τ.im ^ e) :
    ∃ D : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → ‖f τ‖ ≤ D * Real.exp (-τ.im) := by
  obtain ⟨D, hD⟩ := hO.bound
  rw [atImInfty, eventually_comap, eventually_atTop] at hD
  obtain ⟨A₀, hA⟩ := hD
  set A := max A₀ 1 with hAdef
  have hA1 : 1 ≤ A := le_max_right _ _
  refine ⟨|D| + |C| * A ^ |e| * Real.exp A, fun τ hτ ↦ ?_⟩
  have hy : 0 < τ.im := τ.im_pos
  have hE : 0 < Real.exp (-τ.im) := Real.exp_pos _
  have hAe : 0 ≤ |C| * A ^ |e| * Real.exp A := by positivity
  rcases le_total A τ.im with h1 | h1
  · have h2 := hA τ.im ((le_max_left _ _).trans h1) τ rfl
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have h3 : Real.exp (-2 * π * τ.im) ≤ Real.exp (-τ.im) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    calc ‖f τ‖ ≤ D * Real.exp (-2 * π * τ.im) := h2
      _ ≤ |D| * Real.exp (-2 * π * τ.im) :=
        mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le
      _ ≤ |D| * Real.exp (-τ.im) := mul_le_mul_of_nonneg_left h3 (abs_nonneg D)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE.le
  · have h2 : (τ.im ^ e)⁻¹ ≤ A ^ |e| := by
      rw [← Real.rpow_neg hy.le]
      calc τ.im ^ (-e) ≤ τ.im ^ |e| := Real.rpow_le_rpow_of_exponent_le hτ (neg_le_abs e)
        _ ≤ A ^ |e| := Real.rpow_le_rpow hy.le h1 (abs_nonneg e)
    have h3 : 1 ≤ Real.exp A * Real.exp (-τ.im) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hAp : 0 ≤ A ^ |e| := by positivity
    calc ‖f τ‖ ≤ C / τ.im ^ e := hC τ
      _ = C * (τ.im ^ e)⁻¹ := div_eq_mul_inv _ _
      _ ≤ |C| * (τ.im ^ e)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr (by positivity))
      _ ≤ |C| * A ^ |e| := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
      _ ≤ |C| * A ^ |e| * (Real.exp A * Real.exp (-τ.im)) :=
        le_mul_of_one_le_right (by positivity) h3
      _ = |C| * A ^ |e| * Real.exp A * Real.exp (-τ.im) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) hE.le
end GlobalTheory.CompanionTheory.CuspDecay
