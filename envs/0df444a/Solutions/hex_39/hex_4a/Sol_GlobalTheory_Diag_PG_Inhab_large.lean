-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Inhab.large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:18:41.074567+00:00
-- url     : https://prove2.me/submissions/3b8a9c52-a975-44ed-b64f-0fa4cb3ff59f

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_MemLoc_CrisMap_bound
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.Diag.PG.Inhab
theorem _root_.solution (eps K : ℝ) (he : 0 < eps) (hK : 1000 ≤ K) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → 1000000 ≤ x ∧ 1 ≤ Real.log x ∧ K * Real.log x ≤ x ^ (eps / 10) ∧ 1000 ≤ x ^ (eps / 10) ∧
      (∀ c, c ≤ K → x ^ c ≤ Real.exp (x ^ (eps / 10))) ∧
      ∀ a b C : ℝ, C ≤ 1000 → a + eps / 10 ≤ b → C * x ^ a ≤ x ^ b := by
  obtain ⟨x1, h⟩ : ∃ x1 : ℝ, ∀ x, x1 ≤ x → K * Real.log x ≤ x ^ (eps / 10) := by
    have hK0 : 0 < K := by linarith
    obtain ⟨x0, h0⟩ := Filter.eventually_atTop.1
      ((isLittleO_log_rpow_atTop (show 0 < eps / 10 by linarith)).bound (inv_pos.2 hK0))
    refine ⟨max x0 1, fun x hx => ?_⟩
    have h1 := h0 x (le_of_max_le_left hx)
    have hx1 : 1 ≤ x := le_of_max_le_right hx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (by positivity)] at h1
    calc K * Real.log x ≤ K * (K⁻¹ * x ^ (eps / 10)) := by gcongr
      _ = x ^ (eps / 10) := by field_simp
  refine ⟨max x1 1000000, fun x hx => ?_⟩
  have h1 := h x (le_of_max_le_left hx)
  have h6 : 1000000 ≤ x := le_of_max_le_right hx
  have hx0 : 0 < x := by linarith
  have hl : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9; linarith
  have hy : 1000 ≤ x ^ (eps / 10) := by nlinarith
  refine ⟨h6, hl, h1, hy, fun c hc => ?_, fun a b C hC hab => ?_⟩
  · rw [Real.rpow_def_of_pos hx0]
    exact Real.exp_le_exp.2 (by nlinarith)
  · calc C * x ^ a ≤ x ^ (eps / 10) * x ^ a := mul_le_mul_of_nonneg_right (hC.trans hy) (by positivity)
      _ = x ^ (a + eps / 10) := by rw [Real.rpow_add hx0, mul_comm]
      _ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le (by linarith) hab
end GlobalTheory.Diag.PG.Inhab
