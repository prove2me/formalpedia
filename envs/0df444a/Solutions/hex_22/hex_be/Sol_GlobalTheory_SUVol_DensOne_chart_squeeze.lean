-- Prove2me | solution 1 for GlobalTheory.SUVol.DensOne.chart_squeeze
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:38.401398+00:00
-- url     : https://prove2.me/submissions/b3147e82-3769-4805-96fe-978108cac4bf

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Theorems.hex_8a.hex_2c.Thm_GlobalTheory_SUVol_DensOne_eventually_mem_image
import Theorems.hex_d9.hex_e9.Thm_GlobalTheory_SUVol_DensOne_norm_incl
import Theorems.hex_69.hex_3b.Thm_GlobalTheory_SUVol_DensOne_exists_approx
import Theorems.hex_f8.hex_1f.Thm_GlobalTheory_SUVol_DensOne_mem_grpBall_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.SUVol.DensOne
theorem _root_.solution (hG : G.det ≠ 0) {t : ℝ} (ht : 1 < t) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    chartExp Ψ G hG '' ball 0 (t⁻¹ * ε) ⊆ grpBall (realSU Ψ G) ε ∧
      grpBall (realSU Ψ G) ε ⊆ chartExp Ψ G hG '' ball 0 (t * ε) := by
  have ht0 : 0 < t := by linarith
  have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hti0 : 0 < t⁻¹ := inv_pos.2 ht0
  obtain ⟨δ1, hδ1, H1⟩ := exists_approx Ψ G hG (κ := t - 1) (by linarith)
  obtain ⟨δ2, hδ2, H2⟩ := exists_approx Ψ G hG (κ := 1 - t⁻¹) (by linarith)
  have hev := eventually_mem_image Ψ G hG (ball_mem_nhds (0 : realLie Ψ G) hδ2)
  rw [Filter.eventually_comap] at hev
  obtain ⟨ρ, hρ, hh⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT (lt_min (mul_pos ht0 hδ1) hρ)] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  rw [lt_min_iff] at hε1
  constructor
  · rintro _ ⟨X, hX, rfl⟩
    rw [mem_ball_zero_iff] at hX
    rw [mem_grpBall_iff Ψ G hε0]
    have hXδ : ‖X‖ < δ1 := by
      calc ‖X‖ < t⁻¹ * ε := hX
        _ < t⁻¹ * (t * δ1) := by gcongr; exact hε1.1
        _ = δ1 := by field_simp
    have h := H1 X hXδ
    have h2 : ‖matR Ψ G (chartExp Ψ G hG X) - 1‖ ≤ ‖incl Ψ G X‖ +
        ‖matR Ψ G (chartExp Ψ G hG X) - 1 - incl Ψ G X‖ := by
      calc _ = ‖incl Ψ G X + (matR Ψ G (chartExp Ψ G hG X) - 1 - incl Ψ G X)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_incl] at h2
    have h3 : t * ‖X‖ < ε := by
      calc t * ‖X‖ < t * (t⁻¹ * ε) := by gcongr
        _ = ε := by field_simp
    nlinarith
  · intro g hg
    rw [mem_grpBall_iff Ψ G hε0] at hg
    obtain ⟨X, hX, rfl⟩ := hh (y := matR Ψ G g) (by rw [dist_eq_norm]; linarith) g rfl
    rw [mem_ball_zero_iff] at hX
    refine ⟨X, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have h := H2 X hX
    have h2 : ‖incl Ψ G X‖ ≤ ‖matR Ψ G (chartExp Ψ G hG X) - 1‖ +
        ‖matR Ψ G (chartExp Ψ G hG X) - 1 - incl Ψ G X‖ := by
      calc ‖incl Ψ G X‖ = ‖(matR Ψ G (chartExp Ψ G hG X) - 1) -
            (matR Ψ G (chartExp Ψ G hG X) - 1 - incl Ψ G X)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_incl] at h2
    have h3 : t⁻¹ * ‖X‖ < ε := by linarith
    calc ‖X‖ = t * (t⁻¹ * ‖X‖) := by field_simp
      _ < t * ε := by gcongr
end GlobalTheory.SUVol.DensOne
