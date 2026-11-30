-- Prove2me | solution 1 for LateralTheory.E.E8.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:07.215524+00:00
-- url     : https://prove2.me/submissions/aaece630-5f4c-48e5-a7f9-9784cd3992df

import Definitions.hex_44.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEEight
import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Theorems.hex_38.hex_e5.Thm_LateralTheory_E_E8_pd_one
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E8
namespace LateralTheory.E.E8
theorem _root_.solution (hA : CupUnitChernKummerLaws) (hP : EtalePrime) (hS : LeafStep) : LateralTheory.E.EtaleChapterEEight := by
  intro a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 b1 b2 b3 b4 b5 b7 c1 c2 c3 c4 c5 d1 d2 d3 e1 e2 e3 e4 e6
  have B : Base := ⟨a1, a2, a3, a4, a5, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b7,
    c1, c2, c3, c4, c5, d1, d2, d3, e1, e2, e3, e4, e6⟩
  intro q hq k _ _ hu X _ p _ d _
  change PD q X d
  have hq0 := hq.out
  clear hq
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq0
  | one => exact pd_one X d
  | prime l hl => exact hP B l hl k hu p d
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hq0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hq0
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hu' : IsUnit ((a : k) * (b : k)) := by simpa using hu
    exact hS B a b k hu p d (ha (isUnit_of_mul_isUnit_left hu') ha0) (hb (isUnit_of_mul_isUnit_right hu') hb0)
end LateralTheory.E.E8
