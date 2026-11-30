-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.real_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:17.317132+00:00
-- url     : https://prove2.me/submissions/b39fccea-0c5b-4012-aaa5-51d00b2d476c

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}
namespace Formalism.MainNotions.GrowthW.ExpUp
theorem _root_.solution {N A : ℝ} {e m : ℕ} (hN : 1 ≤ N) (hA : 0 ≤ A) (he : 1 ≤ e) :
    N + 1 + (m : ℝ) * ((m : ℝ) ^ m * (1 + A * N ^ e) ^ (m + 1)) ≤
      (2 + (m : ℝ) ^ (m + 1) * (1 + A) ^ (m + 1)) * N ^ (e * (m + 1)) := by
  have hN0 : 0 ≤ N := by linarith
  have hNe : 1 ≤ N ^ e := one_le_pow₀ hN
  have h1 : 1 + A * N ^ e ≤ (1 + A) * N ^ e := by
    have : (1 + A) * N ^ e = N ^ e + A * N ^ e := by ring
    rw [this]; linarith
  have h0 : 0 ≤ 1 + A * N ^ e := by have := mul_nonneg hA (pow_nonneg hN0 e); linarith
  have h2 : (1 + A * N ^ e) ^ (m + 1) ≤ (1 + A) ^ (m + 1) * N ^ (e * (m + 1)) := by
    calc (1 + A * N ^ e) ^ (m + 1) ≤ ((1 + A) * N ^ e) ^ (m + 1) := pow_le_pow_left₀ h0 h1 _
      _ = (1 + A) ^ (m + 1) * N ^ (e * (m + 1)) := by rw [mul_pow, ← pow_mul]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (m + 1) := pow_nonneg (Nat.cast_nonneg _) _
  have key : (m : ℝ) * ((m : ℝ) ^ m * (1 + A * N ^ e) ^ (m + 1)) ≤
      (m : ℝ) ^ (m + 1) * ((1 + A) ^ (m + 1) * N ^ (e * (m + 1))) := by
    calc (m : ℝ) * ((m : ℝ) ^ m * (1 + A * N ^ e) ^ (m + 1))
        = (m : ℝ) ^ (m + 1) * (1 + A * N ^ e) ^ (m + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm0
  have hpos : e * (m + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hNE : N ≤ N ^ (e * (m + 1)) := le_self_pow₀ hN hpos
  have h1E : 1 ≤ N ^ (e * (m + 1)) := one_le_pow₀ hN
  have eq : (2 + (m : ℝ) ^ (m + 1) * (1 + A) ^ (m + 1)) * N ^ (e * (m + 1)) =
      2 * N ^ (e * (m + 1)) + (m : ℝ) ^ (m + 1) * ((1 + A) ^ (m + 1) * N ^ (e * (m + 1))) := by ring
  rw [eq]
  linarith
end Formalism.MainNotions.GrowthW.ExpUp
