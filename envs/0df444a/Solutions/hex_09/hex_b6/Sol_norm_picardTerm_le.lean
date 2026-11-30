-- Prove2me | solution 1 for norm_picardTerm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:21.918579+00:00
-- url     : https://prove2.me/submissions/0941040a-9c7f-42bc-9218-4f949c8a4f4c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_fa.hex_66.Thm_picardTerm_zero
public import Theorems.hex_e5.hex_0f.Thm_picardTerm_succ
public import Theorems.hex_b0.hex_d0.Thm_norm_integral_le_pow

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (n : ℕ) (t : ℝ) :
    ‖picardTerm C n t‖ ≤ ‖(1 : 𝔸)‖ * (M * |t|) ^ n / n.factorial := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  induction n generalizing t with
  | zero => simp [picardTerm_zero]
  | succ n ih =>
    rw [picardTerm_succ]
    have hb : ∀ s, ‖C s * picardTerm C n s‖ ≤
        (M * (‖(1 : 𝔸)‖ * M ^ n / n.factorial)) * |s| ^ n := by
      intro s
      calc ‖C s * picardTerm C n s‖ ≤ ‖C s‖ * ‖picardTerm C n s‖ := norm_mul_le _ _
        _ ≤ M * (‖(1 : 𝔸)‖ * (M * |s|) ^ n / n.factorial) :=
          mul_le_mul (hM s) (ih s) (norm_nonneg _) hM0
        _ = _ := by rw [mul_pow]; ring
    have := norm_integral_le_pow hb t
    calc _ ≤ _ := this
      _ = ‖(1 : 𝔸)‖ * (M * |t|) ^ (n + 1) / (n + 1).factorial := by
        rw [Nat.factorial_succ]
        push_cast
        have : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring
