-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jump_sample_slope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:32.470074+00:00
-- url     : https://prove2.me/submissions/455ff11c-3456-4263-a638-d18af703cfb8

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_86.hex_c0.Thm_UnitaryProducts_PaperProof_jump_increment_eq_integral
public import Theorems.hex_ed.hex_a9.Thm_UnitaryProducts_PaperProof_jump_average_endpoint_errors
public import Theorems.hex_4c.hex_d7.Thm_UnitaryProducts_PaperProof_jump_average_norm_le
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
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
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    {h L : ℝ} (hlip : ∀ s ∈ J, ∀ t ∈ J, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hbd : ∀ s ∈ J, ‖Hd s‖ ≤ L) {j : ℕ} (hj : j < T) :
    let a := (j : ℝ) / T
    let b := ((j : ℝ) + 1) / T
    let D := (T : ℝ) • (H b - H a)
    D = (T : ℝ) • (∫ s in a..b, Hd s) ∧
      ‖Hd b - D‖ ≤ h / (2 * T) ∧ ‖D - Hd a‖ ≤ h / (2 * T) ∧ ‖D‖ ≤ L := by
  intro a b D
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have ha : a ∈ J := walkCubic_sample hj.le
  have hb : b ∈ J := by
    simpa only [b, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using walkCubic_sample hj
  have hab : a < b := (div_lt_div_iff_of_pos_right ht).mpr (by linarith)
  have hlen : b - a = 1 / T := by dsimp [a, b]; ring
  have hinv : 1 / (b - a) = (T : ℝ) := by rw [hlen]; simp
  have hc : ContinuousOn Hd J := continuousOn_of_norm_sub_le hlip
  have hsub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hmean := jump_increment_eq_integral hd hc ha hb hab.le
  have hD : D = (T : ℝ) • (∫ s in a..b, Hd s) := by
    change (T : ℝ) • (H b - H a) = _
    rw [hmean]
  have he := jump_average_endpoint_errors hab (hc.mono hsub)
    (fun s hs t ht ↦ hlip s (hsub hs) t (hsub ht))
  have hn := jump_average_norm_le hab (fun s hs ↦ hbd s (hsub hs))
  rw [hinv, ← hD] at he hn
  have hcst : h * (b - a) / 2 = h / (2 * T) := by rw [hlen]; ring
  rw [hcst] at he
  exact ⟨hD, he.1, he.2, hn⟩
end UnitaryProducts.PaperProof
