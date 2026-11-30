-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.winFacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:56:39.664777+00:00
-- url     : https://prove2.me/submissions/56afbfe8-aeba-4dd8-a4ce-abe41693afbe

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
import Definitions.hex_8e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFinalFacts
import Theorems.hex_22.hex_54.Thm_Formalism_MainNotions_flipOneThree_Pf_card_first_window
import Theorems.hex_75.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_card_second_window
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_02.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_base_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
private theorem natCast_sub_le_natCast_natSub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with hxy | hxy
  · rw [Nat.cast_sub hxy]
  · rw [Nat.sub_eq_zero_of_le hxy, Nat.cast_zero, sub_nonpos]
    exact_mod_cast hxy
end Formalism.MainNotions.flipOneThree.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Cst) (hK : K.Pos) (CH : ℝ) (hCH : K.TLP ≤ CH) (X : Dat) (h : X.Hyp K.C₀ CH) :
    WinFacts K X := by
  have B := base_of K hK CH hCH X h
  have hH := h
  unfold Dat.Hyp HypI at hH
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, h11, h12, h13, h14, _, h16, _, _, _, _, _, _, h23, h24⟩ := hH
  have hN : (X.TT.card : ℝ) = X.N := rfl
  have hk : (X.m : ℝ) + 1 = X.k := rfl
  rw [hN, hk] at h12 h16
  have har : 0 < X.ar := by
    have : 0 ≤ (X.p : ℝ) * X.b' := by positivity
    linarith [B.hpa]
  have hk0 : 0 < X.k := by linarith [B.hk5]
  have hY := B.hY
  have hY0 : 0 < X.Y := by linarith
  have h108 : (108 : ℝ) ≤ CH := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hCH
  have hYb : 0 ≤ X.Yb := by linarith
  have hLa := B.hLa1
  have hN0 : (0 : ℝ) ≤ X.N := by positivity
  refine ⟨har.le, by positivity, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [card_first_window]
    have e1 := Nat.lt_floor_add_one (X.ar + X.ar / (X.k * X.Y))
    have e2 := B.haa1
    have e3 := natCast_sub_le_natCast_natSub (X.ua + 1) X.a
    push_cast at e3
    have hkey : X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' ≤ X.ar / (X.k * X.Y) := by
      rw [le_div_iff₀ (by positivity)]
      have f1 : X.k * X.Y ^ 2 * X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * Real.log X.ar * X.b' ≤ X.ar := by
        rwa [le_div_iff₀ h9] at h16
      have hYl : 1 ≤ X.Y * Real.log X.ar := one_le_mul_of_one_le_of_one_le hY B.hlog1
      have hpos : 0 ≤ X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' * (X.k * X.Y) := by positivity
      have f2 := mul_le_mul_of_nonneg_left hYl hpos
      nlinarith
    have e4 : (X.ua : ℝ) = ⌊X.ar + X.ar / (X.k * X.Y)⌋₊ := rfl
    linarith
  · rw [card_second_window]
    have e1 := Nat.lt_floor_add_one X.bu
    have e2 := Nat.ceil_lt_add_one (show 0 ≤ X.bl by linarith)
    have e3 := natCast_sub_le_natCast_natSub (X.ub + 1) X.lb
    push_cast at e3
    have e4 : (X.ub : ℝ) = ⌊X.bu⌋₊ := rfl
    have e5 : (X.lb : ℝ) = ⌈X.bl⌉₊ := rfl
    linarith
end Formalism.MainNotions.flipOneThree.Pf
