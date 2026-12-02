-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_bound_scaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:32.735479+00:00
-- url     : https://prove2.me/submissions/6e4e3b20-feb6-4cf6-8828-ffc936d8e451

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_a5.hex_0f.Thm_UnitaryProducts_PaperProof_burgarth_generator_integrals
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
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
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) {T : ℕ} (hT : 0 < T) :
    let C := 3 * L / 4 + unitSupNorm Hd / 2
    C / T * (1 + (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) +
      (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖)) ≤
      C * (1 + 2 * unitSupNorm H) := by
  intro C
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := fun _ hs ↦ (hd _ hs).continuousWithinAt
  have hdc : ContinuousOn Hd (Icc (0 : ℝ) 1) := continuousOn_of_norm_sub_le hlip
  have hD0 : 0 ≤ unitSupNorm Hd := (norm_nonneg _).trans
    (norm_le_unitSupNorm hdc (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  have hL0 : 0 ≤ L := by
    have h := hlip 0 (by norm_num) 1 (by norm_num)
    simpa only [sub_zero, abs_one, mul_one] using (norm_nonneg _).trans h
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hi := burgarth_generator_integrals hc hT
  calc
    _ ≤ C / T * (1 + (T : ℝ) * unitSupNorm H + (T : ℝ) * unitSupNorm H) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hi.2.1) hi.2.2)
        (div_nonneg hC0 hTr.le)
    _ = C * (1 / T + 2 * unitSupNorm H) := by field_simp; ring
    _ ≤ C * (1 + 2 * unitSupNorm H) := mul_le_mul_of_nonneg_left
      (by linarith [one_div_le_one_div_of_le zero_lt_one hT1]) hC0
end UnitaryProducts.PaperProof
