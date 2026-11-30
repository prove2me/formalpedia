-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.isAdicComplete_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:34.128872+00:00
-- url     : https://prove2.me/submissions/9c72159c-1a6c-492a-b194-0e78e3bd833d

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_86.hex_51.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_dvd_iff_norm
import Theorems.hex_9f.hex_a2.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_mem_max_iff
import Theorems.hex_77.hex_af.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_isAdicComplete_span
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
include K l
namespace PositivityTheory.CompleteLocalMinorRing.Minor
theorem _root_.solution [CompleteSpace K] [FiniteDimensional ℚ_[l] K] [IsLocalRing O] :
    IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[l] K
  have hc : IsCompact (Metric.ball (0 : K) 1) :=
    (isCompact_closedBall (0 : K) 1).of_isClosed_subset (IsUltrametricDist.isClosed_ball _ _)
      Metric.ball_subset_closedBall
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  rw [mem_ball_zero_iff] at hy
  obtain ⟨c, rfl⟩ := (IsUnitBall.mem_range_iff (O := O) y).2 hy.le
  have h0 : algebraMap O K c ≠ 0 := by
    have : ‖(l : K)‖ ≤ ‖algebraMap O K c‖ := hmax (mem_ball_zero_iff.2 (norm_l_lt_one l))
    exact norm_pos_iff.1 ((norm_pos_iff.2 (l_ne_zero l)).trans_le this)
  have : IsLocalRing.maximalIdeal O = Ideal.span {c} := by
    ext x
    rw [mem_max_iff (K := K), Ideal.mem_span_singleton, dvd_iff_norm h0]
    exact ⟨fun h => hmax (mem_ball_zero_iff.2 h), fun h => h.trans_lt hy⟩
  rw [this]
  exact isAdicComplete_span h0 hy
end PositivityTheory.CompleteLocalMinorRing.Minor
