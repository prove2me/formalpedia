-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.coarse_witness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:15.847958+00:00
-- url     : https://prove2.me/submissions/d6812bf0-efa7-4a92-b663-e33ba53a540e

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_1c.hex_c6.Thm_GlobalTheory_Diag_PG_Wit_rcd_datum
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_34.hex_61.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pos
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_of_mul_eq
import Theorems.hex_e8.hex_96.Thm_GlobalTheory_Diag_PG_Wit_one_le_P
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_Diag_PG_Wit_gam_gt
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_Diag_PG_Wit_small_host_tops_coset
import Theorems.hex_fc.hex_e5.Thm_GlobalTheory_Diag_PG_Wit_small_host_dead_labels
import Theorems.hex_26.hex_47.Thm_GlobalTheory_Diag_PG_Wit_floor_le_six
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_Diag_PG_Wit_num_coarse
import Theorems.hex_80.hex_7b.Thm_GlobalTheory_Diag_PG_Wit_small_host_root_discriminant_le
import Theorems.hex_03.hex_23.Thm_GlobalTheory_Diag_PG_Wit_thresh_coarse
import Theorems.hex_78.hex_ac.Thm_GlobalTheory_Diag_PG_SplitLab_of_one
import Theorems.hex_5d.hex_8c.Thm_GlobalTheory_Diag_PG_TopsCoset_card_eq
import Theorems.hex_63.hex_6c.Thm_GlobalTheory_Diag_PG_labels_iff
import Theorems.hex_f7.hex_93.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_o_141199d5c6d3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
private theorem small_host_split_clause {x eps : ℝ} (hx : 1 ≤ x) (he : 0 ≤ eps) (h : ⌊x ^ (eps / 5)⌋₊ ≤ 6) : SplitLab H1 x eps := by
  have h1 : 1 ≤ x ^ (eps / 100) := Real.one_le_rpow hx (by positivity)
  refine SplitLab.of_one h ?_ ?_
  · rw [exampleRanks_o]; exact_mod_cast h1
  · show ((2 ^ (2 + 2) : ℕ) : ℝ) ≤ 4 * ((4 : ℕ) : ℝ) * _
    push_cast; linarith
end GlobalTheory.Diag.PG.Wit
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution (D0 : D7) (CG : ℝ) (hC : 0 < CG) : ∃ D : D7, D.host.TT.card = 2 ∧ D.R.f = 8 ∧
    OneScaleDatum D (P 1) 12 36 1 ∧ Nodes D (P 1) 12 ∧ Labels D (P 1) 12 CG := by
  have hG := gam_gt R0 hC (Real.rpow_pos_of_pos (twoPow_pos 1) 12)
  obtain ⟨o, n, e, d⟩ := rcd_datum H1 A1 (LocalGap.localGapOfRecord D0 H1) num_coarse _ hG small_host_tops_coset (by decide)
  have h1 : 2 * (R0.m : ℝ) * ((9 : ℕ) : ℝ) = 36 := by show 2 * ((2 : ℕ) : ℝ) * _ = _; norm_num
  rw [h1] at o
  refine ⟨_, small_host_tops_coset.card_eq (by decide), rfl, ⟨o, small_host_tops_coset, e, ?_, d⟩, n,
    (labels_iff _ _ _ _).2 ⟨small_host_dead_labels, ?_, hC, fun u => Real.log_exp _⟩⟩
  · show ThreshNums (P 1) 12 ((8 : ℕ) : ℝ) ((8 : ℕ) : ℝ) ((40 : ℕ) : ℝ) (4 * ((8 : ℕ) : ℝ) * ((((1 : ℕ) : ℚ)) : ℝ)) 36 H1.v
      ((599 : ℕ) : ℝ)
    convert thresh_coarse small_host_root_discriminant_le using 1 <;> norm_num
  · refine small_host_split_clause (one_le_P _) (by norm_num) (floor_le_six (Real.rpow_pos_of_pos (twoPow_pos _) _).le ?_)
    rw [← Real.rpow_natCast (P 1 ^ _), ← Real.rpow_mul (twoPow_pos _).le, twoPow_rpow_of_mul_eq (n := 12) (by norm_num), charpoly_eq_of_isIso]
    norm_num
end GlobalTheory.Diag.PG.Wit
