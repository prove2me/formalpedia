-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.dle_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:22:22.248618+00:00
-- url     : https://prove2.me/submissions/056c230e-4345-4b77-8766-8082b52211ae

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Theorems.hex_a1.hex_ee.Thm_Formalism_MainNotions_flipOneThree_Pf_dle_abs
import Theorems.hex_14.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_logs_of
import Theorems.hex_e9.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_D0_eq_numSeg_mul_add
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} (hK : K.Pos) {CH : ℝ} (hCH : K.TLP ≤ CH) {X : Dat} (h : X.Hyp K.C₀ CH) (B : Base K CH X) :
    2 * X.D1 K + X.N * X.kap1c ≤ X.Dp := by
  obtain ⟨h1, h2, h3, h4⟩ := logs_of B
  have hD : CH * X.N * X.Y ^ 2 * ((X.N₁ : ℝ) ^ 5 + X.k ^ 3) * Real.logb X.p X.ar ≤ X.Dp :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlg0 : 0 ≤ lgA X.p X.a X.m := by linarith
  have hk : 0 ≤ X.k := by linarith [B.hk5]
  have hu : (X.u0c : ℝ) ≤ (X.k + 1) * lgA X.p X.a X.m + 1 := by
    unfold Dat.u0c
    have : (0 : ℝ) ≤ ((X.m : ℝ) + 2) * lgA X.p X.a X.m := by positivity
    have h5 := (Nat.ceil_lt_add_one this).le
    have e : X.k + 1 = (X.m : ℝ) + 2 := by unfold Dat.k; ring
    rw [e]
    exact h5
  have hk1 : (X.kap1c : ℝ) ≤ (X.k - 1) ^ 2 * lgA X.p X.a X.m + 1 := by
    unfold Dat.kap1c
    have : (0 : ℝ) ≤ kappaOneExponent X.p X.a X.m := by unfold kappaOneExponent; positivity
    have h5 := (Nat.ceil_lt_add_one this).le
    have e : (X.k - 1) ^ 2 * lgA X.p X.a X.m = kappaOneExponent X.p X.a X.m := by unfold Dat.k kappaOneExponent; ring
    rw [e]
    exact h5
  have := dle_abs K.CA CH X.N (numSeg X.TT) X.N₁ X.k X.Y (Real.logb X.p X.ar) (lgA X.p X.a X.m)
    (Real.logb X.p X.a) X.u0c X.kap1c X.Dp hK.2.2.1
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCH) B.hN2 (by positivity) B.hns B.hN1 B.sq_level_le_degree B.hNk
    B.hk5 B.hY B.hL1 hlg0 h2 h3 h4 hu hk1 hD
  unfold Dat.D1
  rw [D0_eq_numSeg_mul_add]
  exact this
end Formalism.MainNotions.flipOneThree.Pf
