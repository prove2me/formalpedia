-- Prove2me | solution 1 for GlobalTheory.LTLog.pow_log_mul_coeff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:05.700232+00:00
-- url     : https://prove2.me/submissions/00af5d0e-ba63-42f4-a5a2-4263a80e7372

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LTLog_constantCoeff_log
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_LTLog_coeff_one_log
import Theorems.hex_96.hex_b5.Thm_GlobalTheory_LTLog_dvd_coeff_pow
import Theorems.hex_ce.hex_2c.Thm_GlobalTheory_LTLog_coeff_log_rec
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution (k : ℕ) :
    ∃ b : A, algebraMap A K π ^ Nat.log (Nat.card (IsLocalRing.ResidueField A)) k *
      PowerSeries.coeff k (log K hπ hf) = algebraMap A K b := by
  set q := Nat.card (IsLocalRing.ResidueField A) with hq
  have hq1 : 1 < q := Finite.one_lt_card
  have h0 : algebraMap A K π ≠ 0 := by simpa using hπ.ne_zero
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · exact ⟨0, by simp [constantCoeff_log]⟩
    · exact ⟨1, by simp [coeff_one_log]⟩
  have hterm : ∀ m ∈ Finset.range k, ∃ b : A,
      algebraMap A K π ^ Nat.log q k * (PowerSeries.coeff m (log K hπ hf) *
        algebraMap A K (PowerSeries.coeff k (f ^ m))) = algebraMap A K π * algebraMap A K b := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨0, by simp [constantCoeff_log]⟩
    obtain ⟨b, hb⟩ := ih m hm'
    rcases (Nat.log_mono_right (b := q) hm'.le).eq_or_lt with he | hl
    · obtain ⟨c, hc⟩ := dvd_coeff_pow hf m k (by
        rintro rfl
        rw [← hq, mul_comm, Nat.log_mul_base hq1 hm0.ne'] at he
        omega)
      refine ⟨b * c, ?_⟩
      rw [← he, hc, ← mul_assoc, hb, map_mul, map_mul]
      ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hl
      refine ⟨π ^ d * b * PowerSeries.coeff k (f ^ m), ?_⟩
      rw [hd, map_mul, map_mul, map_pow (algebraMap A K) π d, ← hb]
      ring
  choose! c hc using hterm
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, hu⟩ := (isUnit_one_sub_pow hπ (n := j) (by omega)).exists_left_inv
  have hu' := congrArg (algebraMap A K) hu
  simp only [map_mul, map_sub, map_one, map_pow] at hu'
  have hr := congrArg (algebraMap A K π ^ Nat.log q (j + 1) * ·) (coeff_log_rec K hπ hf (j + 1))
  simp only [Finset.mul_sum] at hr
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, ← map_sum] at hr
  refine ⟨u * ∑ m ∈ Finset.range (j + 1), c m, mul_left_cancel₀ h0 ?_⟩
  rw [map_mul]
  linear_combination algebraMap A K u * hr - (algebraMap A K π *
    algebraMap A K π ^ Nat.log q (j + 1) * PowerSeries.coeff (j + 1) (log K hπ hf)) * hu'
end GlobalTheory.LTLog
