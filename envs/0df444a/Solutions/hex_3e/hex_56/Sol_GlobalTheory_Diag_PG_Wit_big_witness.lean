-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.big_witness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:12.001222+00:00
-- url     : https://prove2.me/submissions/c83da27a-2676-460f-9ccb-adc63e6e2d3a

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_d2.hex_8e.Thm_GlobalTheory_Diag_PG_Wit_place_rows
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_Diag_PG_Wit_rcd_rows
import Theorems.hex_1c.hex_c6.Thm_GlobalTheory_Diag_PG_Wit_rcd_datum
import Theorems.hex_34.hex_61.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pos
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_Diag_PG_Wit_gam_gt
import Theorems.hex_c3.hex_4d.Thm_GlobalTheory_Diag_PG_Wit_big_nums
import Theorems.hex_10.hex_74.Thm_GlobalTheory_Diag_PG_Wit_big_thresh
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_b6.hex_a2.Thm_GlobalTheory_Diag_PG_two_m_le_two_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution (D0 : D7) (R : Ranks) (Del h : ℕ) (hm : (R.m : ℝ) = P 119925) (hf : (R.f : ℝ) = P 489601)
    (hk : (R.k : ℝ) = P 1092000) (ht : R.t = 4 * R.k + 1) (hD : (Del : ℝ) = P 32000000) (hh : (h : ℝ) = P 24000000)
    (H : Host R) (A : Arith H) (Cg CT CG : ℝ) (hC : 0 < CG) (J : ℕ) (hJ : TopsCoset H J)
    (r1 : 2 ≤ H.rdE) (r2 : Real.log H.rdE ≤ P 600) (hd : 2 * P 1320000 < H.d)
    (hs : SplitLab H (P 240000) (1 / 200))
    (hg : ∀ i, ((R.k : ℝ) * bx (P 240000) (1 / 200)) ^ 8 ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ bx (P 240000) (1 / 200) ^ Cg)
    (hT : bx (P 240000) (1 / 200) ^ ((1 / 2 : ℝ) * (R.m : ℝ)) ≤ (A.T : ℝ) ∧
      (A.T : ℝ) ≤ bx (P 240000) (1 / 200) ^ (CT * (R.m : ℝ))) :
    ∃ D : D7, D.R = R ∧ HEq D.host H ∧ Glob D (P 240000) (1 / 200) 20 Cg CT ∧ Nodes D (P 240000) (1 / 200) ∧
      OneScaleDatum D (P 240000) (1 / 200) (2 * (R.m : ℝ) * h) J ∧ LiveLabels D (P 240000) (1 / 200) CG := by
  obtain ⟨N, n2, n3⟩ := big_nums R Del h hm hf hk ht hD hh
  have hG := gam_gt R hC (Real.rpow_pos_of_pos (twoPow_pos 240000) (1 / 200))
  have rn := n2 _ (Real.log_le_log (by norm_num) r1) r2
  let D := rcd H A (LocalGap.localGapOfRecord D0 H) N _ hG
  obtain ⟨s1, s2⟩ := rcd_rows H A (LocalGap.localGapOfRecord D0 H) N _ hG
  obtain ⟨-, -, g, c, f⟩ := place_rows D N rfl s1 s2
  obtain ⟨o, n, ev, di⟩ := rcd_datum H A (LocalGap.localGapOfRecord D0 H) N _ hG hJ (two_m_le_two_pow H rn.mf)
  have e : ((D.s.Del : ℚ) : ℝ) = (Del : ℝ) := by
    show (((Del : ℕ) : ℚ) : ℝ) = _
    push_cast; rfl
  refine ⟨D, rfl, HEq.rfl, ⟨?_, r1, hg, fun _ => hT, fun τ j hj => ?_, c, f⟩, n, ⟨o, hJ, ev, ?_, di⟩,
    ⟨hs, hC, fun u => Real.log_exp _⟩⟩
  · rw [e]; exact rn
  · rw [g τ j hj]; exact n3
  · unfold Thresholds
    rw [e]
    refine big_thresh R Del h hm hf hk ht hD hh ?_ hd
    have := (Real.log_le_iff_le_exp (by linarith)).1 r2
    show H.rdE / 2 ≤ _
    linarith
end GlobalTheory.Diag.PG.Wit
