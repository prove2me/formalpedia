-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_bound_bigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:49.648169+00:00
-- url     : https://prove2.me/submissions/4b5d4c33-e2ec-4221-a2a5-51e8585dc746

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_2c.hex_fa.Thm_UnitaryProducts_PaperProof_burgarth_bound_scaling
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
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    (fun T : ℕ ↦ (3 * L / 4 + unitSupNorm Hd / 2) / T *
      (1 + (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) +
        (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖))) =O[atTop]
          (fun _T : ℕ ↦ (1 : ℝ)) := by
  have hdc : ContinuousOn Hd (Icc (0 : ℝ) 1) := continuousOn_of_norm_sub_le hlip
  have hD0 : 0 ≤ unitSupNorm Hd := (norm_nonneg _).trans
    (norm_le_unitSupNorm hdc (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  have hL0 : 0 ≤ L := by
    have h := hlip 0 (by norm_num) 1 (by norm_num)
    simpa only [sub_zero, abs_one, mul_one] using (norm_nonneg _).trans h
  apply Asymptotics.IsBigO.of_bound
    ((3 * L / 4 + unitSupNorm Hd / 2) * (1 + 2 * unitSupNorm H))
  filter_upwards [eventually_ge_atTop 1] with T hT
  have ht : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  have hk0 : 0 ≤ ∫ t in (0 : ℝ)..T, ‖H (t / T)‖ :=
    intervalIntegral.integral_nonneg (Nat.cast_nonneg T) (fun _ _ ↦ norm_nonneg _)
  have hg0 : 0 ≤ ∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖ :=
    intervalIntegral.integral_nonneg (Nat.cast_nonneg T) (fun _ _ ↦ norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_one, mul_one]
  exact burgarth_bound_scaling hd hlip ht
end UnitaryProducts.PaperProof
