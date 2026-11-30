-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.extra_order_le_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:41.458131+00:00
-- url     : https://prove2.me/submissions/d1f03f24-8f13-4f45-ae8b-3e341ebea2af

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_be.hex_bc.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_geo
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_ec.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_top_degree_le_two_b
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_6e.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_base_exponent_le_a
import Theorems.hex_53.hex_de.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_le
import Theorems.hex_4e.hex_d2.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarseA_mul
import Theorems.hex_26.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_segHyp_of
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m) :
    Oplus X.p X.m (X.seg C0 CE1 CE2 j) b ≤ localOrderCap C0 X := by
  have H := segHyp_of St j
  have hp5 := H.p0
  have hp0 : (0 : ℝ) < X.p := by linarith
  have hb := St.bpos
  have hk0 : 0 < X.k := by linarith [St.k5]
  have hLa0 : 0 ≤ X.La C0 := by linarith [St.La1]
  have ha0 : (0 : ℝ) ≤ (X.a : ℝ) := Nat.cast_nonneg _
  have hgeo := H.geo
  have hcapS := cap_le X.p (X.seg C0 CE1 CE2 j) b (segS X.TT j)
  have hA0 := base_exponent_le_a X.p (by have := St.p5; omega) (X.seg C0 CE1 CE2 j) H.errorNonneg
  have hA0' : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) ≤ (X.a : ℝ) / (X.p : ℝ) ^ 2 := by
    refine hA0.trans ?_
    show (X.a : ℝ) / (X.p : ℝ) ^ (X.seg C0 CE1 CE2 j).G ≤ _
    exact div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_right₀ (by linarith) H.G2)
  have hsumA : (∑ i : Fin (segS X.TT j), if (i : ℕ) < segS X.TT j then
      (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) else 0) ≤ 3 * X.b' / X.p := by
    calc (∑ i : Fin (segS X.TT j), if (i : ℕ) < segS X.TT j then
          (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) else 0)
        ≤ ∑ i : Fin (segS X.TT j), 2 * X.b' *
            (1 / (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).G - (X.seg C0 CE1 CE2 j).d i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [if_pos i.2]
          have a1 := coarseA_mul X.p (X.seg C0 CE1 CE2 j) b i
          have a2 := H.top_degree_le_two_b i
          have a3 : (0 : ℝ) < (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).G - (X.seg C0 CE1 CE2 j).d i) := by positivity
          rw [mul_one_div, le_div_iff₀ a3]
          linarith
      _ = 2 * X.b' * ∑ i : Fin (segS X.TT j),
            1 / (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).G - (X.seg C0 CE1 CE2 j).d i) := by rw [Finset.mul_sum]
      _ ≤ 2 * X.b' * (5 / 4 / (X.p : ℝ)) := mul_le_mul_of_nonneg_left hgeo (by linarith)
      _ ≤ 3 * X.b' / X.p := by
          have : 2 * X.b' * (5 / 4 / (X.p : ℝ)) = 5 / 2 * X.b' / X.p := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) hp0.le
  have hsumP : (∑ i : Fin (segS X.TT j), 2 * ((X.seg C0 CE1 CE2 j).a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ)) ≤
      4 * (X.a : ℝ) / X.p := by
    calc (∑ i : Fin (segS X.TT j), 2 * ((X.seg C0 CE1 CE2 j).a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ))
        = 2 * (X.a : ℝ) * ∑ i : Fin (segS X.TT j),
            1 / (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).G - (X.seg C0 CE1 CE2 j).d i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold SegData.P
          push_cast
          rw [mul_one_div]
          rfl
      _ ≤ 2 * (X.a : ℝ) * (5 / 4 / (X.p : ℝ)) := mul_le_mul_of_nonneg_left hgeo (by linarith)
      _ ≤ 4 * (X.a : ℝ) / X.p := by
          have : 2 * (X.a : ℝ) * (5 / 4 / (X.p : ℝ)) = 5 / 2 * (X.a : ℝ) / X.p := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) hp0.le
  have hbP : ((X.seg C0 CE1 CE2 j).bPlus : ℝ) ≤ 2 * X.b' := by
    have a1 := H.bP
    have a2 := H.beLe
    have a3 := H.de6
    have a4 : X.b' * (1 + _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0) ≤ X.b' * 2 := mul_le_mul_of_nonneg_left (by linarith) hb.le
    linarith
  have hcoef : 0 ≤ X.La C0 / X.k + 4 / (X.p : ℝ) ^ 2 := by positivity
  unfold Oplus localOrderCap
  have a1 : ((X.seg C0 CE1 CE2 j).La / ((X.m : ℝ) + 1) + 4 / (X.p : ℝ) ^ 2) *
      (∑ i : Fin (segS X.TT j), 2 * ((X.seg C0 CE1 CE2 j).a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ)) ≤
      (X.La C0 / X.k + 4 / (X.p : ℝ) ^ 2) * (4 * (X.a : ℝ) / X.p) :=
    mul_le_mul_of_nonneg_left hsumP hcoef
  have a2 : (X.seg C0 CE1 CE2 j).La * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / ((X.m : ℝ) + 1) ≤
      2 * X.La C0 * X.b' / X.k := by
    show X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / X.k ≤ _
    refine div_le_div_of_nonneg_right ?_ hk0.le
    have := mul_le_mul_of_nonneg_left hbP hLa0
    linarith
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
