-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.bd_cub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:24.04962+00:00
-- url     : https://prove2.me/submissions/227179d6-8997-4ee9-a735-124b1723029b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_MomOne_SmallPt_norm_coeff_one_cub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution (h : M.Ok) {u : ℂ_[q]} (hu : ‖u‖ < 1) : Bd 1 (cub M.W u) := by
  have h1 := norm_coeff_one_cub h hu
  unfold Mdl.Ok at h
  obtain ⟨-, -, -, ha3, ha4, ha6, -, -, -⟩ := h
  unfold Bd
  intro n
  by_cases e1 : n = 1
  · subst e1; exact h1.le
  by_cases e2 : n = 2
  · subst e2
    rw [cub, coeff_mk, if_neg (by norm_num), if_pos rfl, norm_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha3 ?_)
    rw [norm_mul]; exact mul_le_one₀ ha4 (norm_nonneg _) hu.le
  by_cases e3 : n = 3
  · subst e3
    rw [cub, coeff_mk, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl, norm_neg]
    exact ha6
  · rw [cub, coeff_mk, if_neg e1, if_neg e2, if_neg e3, norm_zero]; exact zero_le_one
end GlobalTheory.MomOne.SmallPt
