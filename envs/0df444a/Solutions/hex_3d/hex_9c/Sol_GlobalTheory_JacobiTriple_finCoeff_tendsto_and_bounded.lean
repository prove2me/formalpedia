-- Prove2me | solution 1 for GlobalTheory.JacobiTriple.finCoeff_tendsto_and_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T05:39:19.503089+00:00
-- url     : https://prove2.me/submissions/9710e563-f1c4-4336-800d-7ca0208bb577

import Mathlib
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableTpFactor
import Definitions.hex_de.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JacobiTripleFiniteCoeffTendstoAndBounded
import Theorems.hex_89.hex_78.Thm_GlobalTheory_JacobiTriple_qPoch_tendsto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.JacobiTriple
namespace GlobalTheory.JacobiTriple
theorem _root_.solution :
    ∀ t : ℂ, ‖t‖ < 1 → (∀ j : ℤ, Filter.Tendsto (fun n : ℕ => GlobalTheory.JacobiTriple.finCoeff t n j)
      Filter.atTop (nhds (GlobalTheory.JacobiTriple.qPochInf t)⁻¹)) ∧
      ∃ C : ℝ, ∀ (n : ℕ) (j : ℤ), ‖GlobalTheory.JacobiTriple.finCoeff t n j‖ ≤ C := by
  intro t ht
  obtain ⟨hlim, hP0, hne⟩ := qPoch_tendsto t ht
  refine ⟨fun j => ?_, ?_⟩
  · have ha : Filter.Tendsto (fun n : ℕ => ((n : ℤ) + j).toNat) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (f := fun n : ℕ => n - j.natAbs) (fun n => by omega) ?_
      exact Filter.tendsto_sub_atTop_nat _
    have hb : Filter.Tendsto (fun n : ℕ => 2 * n - ((n : ℤ) + j).toNat) Filter.atTop
        Filter.atTop := by
      refine Filter.tendsto_atTop_mono (f := fun n : ℕ => n - j.natAbs) (fun n => by omega) ?_
      exact Filter.tendsto_sub_atTop_nat _
    have h2 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => by show n ≤ 2 * n; omega) Filter.tendsto_id
    have hmain : Filter.Tendsto (fun n : ℕ => qPoch t (2 * n) /
        (qPoch t ((n : ℤ) + j).toNat * qPoch t (2 * n - ((n : ℤ) + j).toNat))) Filter.atTop
        (nhds (qPochInf t / (qPochInf t * qPochInf t))) :=
      (hlim.comp h2).div ((hlim.comp ha).mul (hlim.comp hb)) (mul_ne_zero hP0 hP0)
    have hval : qPochInf t / (qPochInf t * qPochInf t) = (qPochInf t)⁻¹ := by
      field_simp
    rw [hval] at hmain
    refine hmain.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop j.natAbs] with n hn
    simp [finCoeff, qBinom, hn]
  · obtain ⟨B1, hB1⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hlim)
    obtain ⟨B2, hB2⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (hlim.inv₀ hP0))
    set B := max B1 B2
    have b1 : ∀ m, ‖qPoch t m‖ ≤ B := fun m => (hB1 _ ⟨m, rfl⟩).trans (le_max_left _ _)
    have b2 : ∀ m, ‖(qPoch t m)⁻¹‖ ≤ B := fun m => (hB2 _ ⟨m, rfl⟩).trans (le_max_right _ _)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (b1 0)
    refine ⟨max (B ^ 3) 0, fun n j => ?_⟩
    unfold finCoeff
    split_ifs
    · unfold qBinom
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
      refine le_max_of_le_left ?_
      calc ‖qPoch t (2 * n)‖ * (‖(qPoch t ((n : ℤ) + j).toNat)⁻¹‖ *
            ‖(qPoch t (2 * n - ((n : ℤ) + j).toNat))⁻¹‖) ≤ B * (B * B) := by
            gcongr
            · exact b1 _
            · exact b2 _
            · exact b2 _
        _ = B ^ 3 := by ring
    · simp
end GlobalTheory.JacobiTriple
