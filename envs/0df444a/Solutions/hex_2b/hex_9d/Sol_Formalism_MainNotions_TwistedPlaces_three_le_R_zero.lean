-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.three_le_R_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:07:58.663861+00:00
-- url     : https://prove2.me/submissions/55e37c60-2489-4b6f-8daf-33cc56cb0f3b

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : 3 ≤ LevelStarExponents.R0 L := by
  have h := P.radius_ge_sqrt_ratio
  have hk := P.k_ge_mx
  have hm := m_ge_one D
  have hl := log_x_ge_one L hC P hPar hL
  have hx := hL.x100
  have hs : 10 ≤ L.sc.x ^ ((1 : ℝ) / 2) := by
    have : (10 : ℝ) = (100 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have h9 : 9 ≤ (D.R.k : ℝ) / D.R.m := by
    rw [le_div_iff₀ (by linarith)]
    have hsl : 10 ≤ L.sc.x ^ ((1 : ℝ) / 2) * Real.log L.sc.x := by nlinarith
    have : (D.R.m : ℝ) * 10 ≤ (D.R.m : ℝ) * (L.sc.x ^ ((1 : ℝ) / 2) * Real.log L.sc.x) :=
      mul_le_mul_of_nonneg_left hsl (by linarith)
    have : (D.R.m : ℝ) * (L.sc.x ^ ((1 : ℝ) / 2) * Real.log L.sc.x) =
      (D.R.m : ℝ) * L.sc.x ^ ((1 : ℝ) / 2) * Real.log L.sc.x := by ring
    linarith
  have : (3 : ℝ) ≤ Real.sqrt ((D.R.k : ℝ) / D.R.m) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h9
  linarith
end Formalism.MainNotions.TwistedPlaces
