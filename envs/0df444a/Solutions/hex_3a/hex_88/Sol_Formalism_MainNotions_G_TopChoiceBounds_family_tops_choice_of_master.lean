-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_tops_choice_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:00.059194+00:00
-- url     : https://prove2.me/submissions/bf7225e8-b7f4-44ae-9ae1-010539449dee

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
import Theorems.hex_c0.hex_a9.Thm_Formalism_MainNotions_G_TopChoiceBounds_tops_choice_holds
import Theorems.hex_9b.hex_d9.Thm_Formalism_MainNotions_G_TopChoiceBounds_window_length_le_ceil
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h31 : CornerGLContinuity.FamilyOrbitPositionsAndSizeBounds Fm) : CornerGLContinuity.FamilyBadPrimeBoundOfInertPrimesLarge Fm := by
  rintro ⟨xI, hI⟩
  obtain ⟨i₁⟩ := Fm.Ix_zero
  have he0 : 0 < eps := by rw [← Fm.L_eps 0 i₁]; exact (Fm.L 0 i₁).sc.eps_pos
  have he1 : eps < 1 / 52 := by rw [← Fm.L_eps 0 i₁]; exact (Fm.L 0 i₁).sc.eps_lt
  obtain ⟨x₀, hx₀⟩ := (h31 0 i₁).2.2 eps he0 he1
  refine ⟨((2 * ⌈620 / Fm.ez⌉₊ : ℕ) : ℝ) * 2 ^ (2 * ⌈620 / Fm.ez⌉₊) + 2 ^ (2 * ⌈620 / Fm.ez⌉₊) + 2, by positivity,
    max (max xI x₀) (max (Fm.x1 + 1) ((10 : ℝ) ^ (8 / eps))), ?_⟩
  intro x hx i
  have hxI : xI ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    linarith
  have hx10 : (10 : ℝ) ^ (8 / eps) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hsx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hse : (Fm.L x i).sc.eps = eps := Fm.L_eps x i
  have hsz := Fm.sizes x hx1 i
  have hxpos : 0 < x := by rw [← hsx]; exact lt_trans one_pos (Fm.L x i).sc.one_lt_alt
  have hx1' : 1 ≤ x := by rw [← hsx]; exact (Fm.L x i).sc.one_lt_alt.le
  apply tops_choice_holds (Fm.Gx x i) (2 * ⌈620 / Fm.ez⌉₊)
  · have := window_length_le_ceil (Fm.D x i) (Fm.L x i) (hI x hxI i) hsz.2.2.1
    rwa [Fm.L_ez] at this
  · refine le_trans hsz.1.2 ?_
    apply Real.rpow_le_rpow_of_exponent_le (Fm.L x i).sc.one_lt_alt.le
    unfold hG Formalism.MainNotions.szTh
    have := (Fm.L x i).sc.eps_pos
    linarith
  · unfold Scale.delta1
    rw [hsx, hse, Real.rpow_neg hxpos.le, one_div]
    apply inv_anti₀ (by norm_num)
    calc (10 : ℝ) = ((10 : ℝ) ^ (8 / eps)) ^ (eps / 8) := by
          rw [← Real.rpow_mul (by norm_num)]
          have : 8 / eps * (eps / 8) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ x ^ (eps / 8) := Real.rpow_le_rpow (by positivity) hx10 (by positivity)
  · intro n' hn'
    rw [hsx, hse] at hn'
    have := hx₀ x hxx₀ n' hn'
    have e : Gp (Fm.L x i).sc = goodG' (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (x ^ (-(eps / 8))) (2 + 8 * eps) x := by
      unfold Gp rG KG hG Scale.delta1
      rw [hsx, hse]
    rw [e]
    exact this
end Formalism.MainNotions.G.TopChoiceBounds
