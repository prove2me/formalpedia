-- Prove2me | solution 1 for DeGiorgi.moserRegTestPow_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:10.245063+00:00
-- url     : https://prove2.me/submissions/13f75dc9-a592-4fdf-9ba5-aeeada656d57

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_85.hex_62.Thm_DeGiorgi_moserSmoothClip_contDiff
import Theorems.hex_c5.hex_90.Thm_DeGiorgi_moserSmoothClip_eq_zero_of_nonpos
import Theorems.hex_8e.hex_34.Thm_DeGiorgi_moserSmoothClip_eq_top_of_top_le
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (moserRegTestPow ε N p) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ε + moserSmoothClip ε N t) := by
    exact contDiff_const.add (moserSmoothClip_contDiff (ε := ε) (N := N) hε)
  have hbase_ne : ∀ t : ℝ, ε + moserSmoothClip ε N t ≠ 0 := by
    intro t
    have hclip_nonneg : 0 ≤ moserSmoothClip ε N t := by
      by_cases ht0 : t ≤ 0
      · rw [moserSmoothClip_eq_zero_of_nonpos (ε := ε) (N := N) hε hN ht0]
      · have ht0' : 0 < t := lt_of_not_ge ht0
        by_cases ht1 : N + 1 ≤ t
        · rw [moserSmoothClip_eq_top_of_top_le (ε := ε) (N := N) ht1]
          exact hN
        · have hσ₀_nonneg : 0 ≤ Real.smoothTransition (t / ε) := Real.smoothTransition.nonneg _
          have hσ₁_nonneg : 0 ≤ Real.smoothTransition (N + 1 - t) := Real.smoothTransition.nonneg _
          have hσ₁_le : Real.smoothTransition (N + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
          dsimp [moserSmoothClip]
          have hterm1_nonneg :
              0 ≤ t * Real.smoothTransition (t / ε) * Real.smoothTransition (N + 1 - t) := by
            positivity
          have hterm2_nonneg :
              0 ≤ N * (1 - Real.smoothTransition (N + 1 - t)) := by
            have : 0 ≤ 1 - Real.smoothTransition (N + 1 - t) := by linarith
            exact mul_nonneg hN this
          linarith
    linarith
  exact (hbase.rpow_const_of_ne hbase_ne).sub contDiff_const
end DeGiorgi
