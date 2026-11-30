-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.band_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:05.895537+00:00
-- url     : https://prove2.me/submissions/cea39c05-87ab-4435-94a3-cca2a8431fd7

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_c1.hex_4c.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_sqrt
import Theorems.hex_e0.hex_a7.Thm_P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_w___d0ba1b55a598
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : C * (4 * L.etaSz + L.Sc + large₂ L) ≤ L.sc.w'' D.R.n / 8 := by
  have hx := x_pos L
  have hw := w''_nonneg L
  have ht := t_ge_one D
  have he : L.etaSz ≤ L.sc.w'' D.R.n / L.sc.x :=
    le_trans (le_mul_of_one_le_left L.etaSz_pos.le ht) P.teta
  have hk := k_ge_sqrt L hC P hPar hL
  have hs : 0 < L.sc.x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have hS : L.Sc ≤ L.sc.w'' D.R.n / L.sc.x ^ ((1 : ℝ) / 2) := by
    rw [le_div_iff₀ hs]; have := P.kS_le; have := L.Sc_pos; nlinarith
  have hLg := Lg_le_w'' L hC P hPar hL
  have hxs : L.sc.x ^ ((1 : ℝ) / 2) ≤ L.sc.x := by
    calc L.sc.x ^ ((1 : ℝ) / 2) ≤ L.sc.x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le (by norm_num)
      _ = L.sc.x := Real.rpow_one _
  have h1 : L.sc.w'' D.R.n / L.sc.x ≤ L.sc.w'' D.R.n / L.sc.x ^ ((1 : ℝ) / 2) :=
    div_le_div_of_nonneg_left hw hs hxs
  have hc := hL.c48
  have : 4 * L.etaSz + L.Sc + large₂ L ≤ 6 * (L.sc.w'' D.R.n / L.sc.x ^ ((1 : ℝ) / 2)) := by linarith
  have hq : 0 ≤ L.sc.w'' D.R.n / L.sc.x ^ ((1 : ℝ) / 2) := div_nonneg hw hs.le
  calc C * (4 * L.etaSz + L.Sc + large₂ L) ≤ C * (6 * (L.sc.w'' D.R.n / L.sc.x ^ ((1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left this hC.le
    _ = 6 * C * L.sc.w'' D.R.n / L.sc.x ^ ((1 : ℝ) / 2) := by ring
    _ ≤ L.sc.w'' D.R.n / 8 := by
        rw [div_le_div_iff₀ hs (by norm_num)]
        nlinarith
end Formalism.MainNotions.TwistedPlaces
