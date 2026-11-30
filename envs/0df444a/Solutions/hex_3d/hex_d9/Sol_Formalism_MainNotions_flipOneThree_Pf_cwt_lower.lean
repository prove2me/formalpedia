-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cwt_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:13:30.422136+00:00
-- url     : https://prove2.me/submissions/9afdb019-b9d4-4d06-8445-178fe8e0bc9e

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Theorems.hex_f8.hex_e6.Thm_Formalism_CountingSumsFrames_weylDim_cwt
import Theorems.hex_94.hex_a8.Thm_Formalism_CountingSumsFrames_weylDim_hwt
import Theorems.hex_45.hex_d0.Thm_Formalism_CountingSumsFrames_weylDim_pos_of_antitone
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (m A c B : ℕ) (μ : Fin m → ℤ) (hμ : Antitone μ) (h0 : ∀ i, 0 ≤ μ i ∧ μ i ≤ c) :
    (weylDim m μ : ℝ) * (weylDim (m + 2) (hwt m A B) : ℝ) ≤ (weylDim (m + 2) (cwt m A c B μ) : ℝ) := by
  rw [weylDim_cwt, weylDim_hwt]
  have hw : (0 : ℝ) ≤ weylDim m μ := by exact_mod_cast (weylDim_pos_of_antitone m μ hμ).le
  have hj : ∀ j : Fin m, (0 : ℝ) < (m : ℝ) - ((j : ℕ) : ℝ) := fun j => by
    have : ((j : ℕ) : ℝ) < m := by exact_mod_cast j.isLt
    linarith
  have hμc : ∀ j, (0 : ℝ) ≤ μ j ∧ (μ j : ℝ) ≤ c := fun j =>
    ⟨by exact_mod_cast (h0 j).1, by exact_mod_cast (h0 j).2⟩
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : (∏ j : Fin m, ((A : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1)) ≤
      ∏ j : Fin m, ((A : ℝ) + c - (μ j : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) :=
    Finset.prod_le_prod (fun j _ => by positivity)
      (fun j _ => div_le_div_of_nonneg_right (by linarith [hμc j]) (by positivity))
  have h2 : (∏ j : Fin m, ((B : ℝ) + (m : ℝ) - ((j : ℕ) : ℝ)) / ((m : ℝ) - ((j : ℕ) : ℝ))) ≤
      ∏ j : Fin m, ((μ j : ℝ) + B + (m : ℝ) - ((j : ℕ) : ℝ)) / ((m : ℝ) - ((j : ℕ) : ℝ)) :=
    Finset.prod_le_prod (fun j _ => div_nonneg (by linarith [hj j]) (hj j).le)
      (fun j _ => div_le_div_of_nonneg_right (by linarith [hμc j]) (hj j).le)
  have h3 : ((A : ℝ) + B + m + 1) / ((m : ℝ) + 1) ≤ ((A : ℝ) + c + B + m + 1) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hP2 : (0 : ℝ) ≤ ∏ j : Fin m, ((B : ℝ) + (m : ℝ) - ((j : ℕ) : ℝ)) / ((m : ℝ) - ((j : ℕ) : ℝ)) :=
    Finset.prod_nonneg fun j _ => div_nonneg (by linarith [hj j]) (hj j).le
  have hQ1 : (0 : ℝ) ≤ ∏ j : Fin m, ((A : ℝ) + c - (μ j : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) :=
    Finset.prod_nonneg fun j _ => div_nonneg (by linarith [hμc j]) (by positivity)
  have hQ2 : (0 : ℝ) ≤ ∏ j : Fin m, ((μ j : ℝ) + B + (m : ℝ) - ((j : ℕ) : ℝ)) / ((m : ℝ) - ((j : ℕ) : ℝ)) :=
    Finset.prod_nonneg fun j _ => div_nonneg (by linarith [hj j, hμc j]) (hj j).le
  have hF : (0 : ℝ) ≤ ((A : ℝ) + B + m + 1) / ((m : ℝ) + 1) := by positivity
  have key := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 h2 hP2 hQ1) h3 hF (mul_nonneg hQ1 hQ2)) hw
  linarith
end Formalism.MainNotions.flipOneThree.Pf
