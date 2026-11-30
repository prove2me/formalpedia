-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_exponent_sizes_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:45:00.510848+00:00
-- url     : https://prove2.me/submissions/e4c48924-9432-48a1-8efc-636f2506dc8c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_d9.hex_ea.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_k
import Theorems.hex_5d.hex_8b.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_at
import Theorems.hex_11.hex_a6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_rG
import Theorems.hex_86.hex_18.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_H_ev
import Theorems.hex_70.hex_06.Thm_Formalism_BasicNotions_Ranks_f_eq_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : CornerGLContinuity.FamilyCutSizes Fm := by
  obtain ⟨Ce, x0, hH⟩ := bt_H_ev Fm
  refine ⟨bt_C Fm.GK ((⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1 : ℕ) : ℝ) (max Fm.cX.Ce 0 + 1), max x0 (Fm.x1 + 1),
    fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  have H := hH x (le_trans (le_max_left _ _) hx) i
  have h9 : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Fm.L x i).sc.a → ((Fm.Gx x i).ep p : ℝ) ≤
      (max Fm.cX.Ce 0 + 1) * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a := by
    intro p hp hpa
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hlb1 : 1 ≤ Real.logb p (Fm.L x i).sc.a := by
      rw [Real.le_logb_iff_rpow_le hp1 (by linarith only [hp1, hpa]), Real.rpow_one]
      exact hpa
    have hf1 : (1 : ℝ) ≤ ((Fm.D x i).R.f : ℝ) := by
      have : 1 ≤ (Fm.D x i).R.f := by
        have := (Fm.D x i).R.ord_pos
        rw [Ranks.f_eq_ord]
        omega
      exact_mod_cast this
    have hk1 : (1 : ℝ) ≤ ((Fm.D x i).R.k : ℝ) ^ 2 := one_le_pow₀ (by linarith only [bt_k (Fm.D x i)])
    have h31 : 1 ≤ ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf1 hk1) hlb1
    have h3 : 0 ≤ ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a := by
      linarith only [h31]
    rw [(Fm.ex x hx1 i).ep_def p]
    have h4 : Fm.cX.Ce * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a ≤
        max Fm.cX.Ce 0 * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a := by
      have := mul_le_mul_of_nonneg_right (le_max_left Fm.cX.Ce 0) h3
      linarith only [this]
    have h5 : 0 ≤ max Fm.cX.Ce 0 * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 *
        Real.logb p (Fm.L x i).sc.a := by
      have := mul_nonneg (le_max_right Fm.cX.Ce 0) h3
      linarith only [this]
    have h6 : (max Fm.cX.Ce 0 + 1) * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a =
        max Fm.cX.Ce 0 * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a +
          ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a := by ring
    rcases le_total 0 (Fm.cX.Ce * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 *
        Real.logb p (Fm.L x i).sc.a) with hy | hy
    · have := Nat.ceil_lt_add_one hy
      linarith only [this, h4, h6, h31]
    · rw [Nat.ceil_eq_zero.2 hy, Nat.cast_zero]
      linarith only [h5, h6, h31]
  have := bt_at (Fm.Gx x i) Fm.GK Fm.GK_nonneg Ce _ (max Fm.cX.Ce 0 + 1) H
    (by have := le_max_right Fm.cX.Ce 0; linarith only [this]) h9
  rwa [bt_rG] at this
end Formalism.MainNotions.G.TopChoiceBounds
