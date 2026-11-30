-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isUnit_of_mem_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:56:49.861144+00:00
-- url     : https://prove2.me/submissions/ce4658ec-f2ee-4a67-b301-e60aaed6da8b

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_3d.hex_85.Thm_GroundTheory_PAdicHodge_Robba_isUnit_one_add
import Theorems.hex_21.hex_0c.Thm_GroundTheory_PAdicHodge_exists_norm_le_mul_of_lt
import Theorems.hex_57.hex_35.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_exists_eq_gaussNorm
import Theorems.hex_c9.hex_98.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_finite_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_95.hex_75.Thm_GroundTheory_PAdicHodge_Robba_coeff_single_mul
import Theorems.hex_3a.hex_25.Thm_GroundTheory_PAdicHodge_Robba_isUnit_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable [IsDiscreteValuationRing (normInteger K)]
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f : Robba K} (hf : f ∈ bounded K) (h0 : f ≠ 0) : IsUnit f := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_norm_le_mul_of_lt (K := K)
  set a := f.coeff with ha_def
  have ha0 : a ≠ 0 := fun h => h0 (Robba.ext h)
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.1 ha0
  have hbdd : BddAbove (Set.range fun n => ‖a n‖) := hf
  obtain ⟨r, hr0, hr1, hc⟩ := exists_common f f

  obtain ⟨N, hN⟩ : ∃ N, ∀ n, ‖a n‖ ≤ ‖a N‖ := by
    have hMpos : 0 < ⨆ n, ‖a n‖ := lt_of_lt_of_le (norm_pos_iff.2 hn₀) (le_ciSup hbdd n₀)
    have hlt : q * ⨆ n, ‖a n‖ < ⨆ n, ‖a n‖ := by nlinarith
    obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup hlt
    refine ⟨n₁, fun n => not_lt.1 fun hn => ?_⟩
    have := hq _ _ hn
    have := le_ciSup hbdd n
    nlinarith
  set M := ‖a N‖
  have hM : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 hn₀) (hN n₀)

  set S := {n | ‖a n‖ = M}
  have hF := (hc r le_rfl hr1).1.finite_le hM
  obtain ⟨B, hB⟩ := hF.bddBelow
  have hSbdd : BddBelow S := ⟨min B 0, fun n hn => by
    rcases le_or_gt n 0 with h | h
    · refine min_le_of_left_le (hB ?_)
      simp only [Set.mem_setOf_eq]
      have : (1 : ℝ) ≤ r ^ n := one_le_zpow_of_nonpos₀ hr0 hr1.le h
      have hn : ‖a n‖ = M := hn
      nlinarith
    · exact (min_le_right _ _).trans h.le⟩
  set m := sInf S
  have hmS : ‖a m‖ = M := Int.csInf_mem (s := S) ⟨N, rfl⟩ hSbdd
  have hbelow : ∀ n < m, ‖a n‖ < M := fun n hn =>
    lt_of_le_of_ne (hN n) fun h => absurd (csInf_le hSbdd h) (not_le.2 hn)
  have ham : a m ≠ 0 := fun h => by rw [h, norm_zero] at hmS; linarith

  have hMr : 0 < M * r ^ m := by positivity
  have hG := (hc r le_rfl hr1).1.finite_le hMr
  obtain ⟨B', hB'⟩ := hG.bddBelow
  set D := (m - B').toNat
  obtain ⟨ρ₀, hρ₀r, hρ₀1, hρ₀q⟩ : ∃ ρ₀, r ≤ ρ₀ ∧ ρ₀ < 1 ∧ q < ρ₀ ^ D := by
    have hlim : Tendsto (fun ρ : ℝ => ρ ^ D) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((continuous_pow D).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hI : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo r 1 := Ioo_mem_nhdsLT hr1
    obtain ⟨ρ, hρ1, hρ2⟩ := (hI.and (hlim.eventually (lt_mem_nhds hq1))).exists
    exact ⟨ρ, hρ1.1.le, hρ1.2, hρ2⟩
  have dom : ∀ ρ, ρ₀ ≤ ρ → ρ < 1 → ∀ k, k ≠ m → ‖a k‖ * ρ ^ k < M * ρ ^ m := by
    intro ρ h1 h2 k hk
    have hρ : 0 < ρ := hr0.trans_le (hρ₀r.trans h1)
    rcases lt_or_gt_of_ne hk with hk | hk
    · have hρk : 0 < ρ ^ k := zpow_pos hρ k
      have e : ρ ^ m = ρ ^ (m - k) * ρ ^ k := by rw [← zpow_add₀ hρ.ne']; congr 1; ring
      rw [e, ← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ hρk
      by_cases hkG : M * r ^ m ≤ ‖a k‖ * r ^ k
      · have hkB : B' ≤ k := hB' hkG
        have h3 : ρ ^ (D : ℤ) ≤ ρ ^ (m - k) :=
          zpow_le_zpow_right_of_le_one₀ hρ h2.le (by omega)
        have h4 : ρ₀ ^ D ≤ ρ ^ D := pow_le_pow_left₀ (hr0.le.trans hρ₀r) h1 D
        rw [zpow_natCast] at h3
        have h5 : ‖a k‖ ≤ q * M := by rw [← hmS]; exact hq _ _ (by rw [hmS]; exact hbelow k hk)
        nlinarith
      · have hrk : 0 < r ^ k := zpow_pos hr0 k
        have e' : r ^ m = r ^ (m - k) * r ^ k := by rw [← zpow_add₀ hr0.ne']; congr 1; ring
        rw [not_le, e', ← mul_assoc] at hkG
        have h6 : ‖a k‖ < M * r ^ (m - k) := lt_of_mul_lt_mul_right hkG hrk.le
        have h7 : r ^ (m - k) ≤ ρ ^ (m - k) :=
          zpow_le_zpow_left₀ (by omega) hr0.le (hρ₀r.trans h1)
        nlinarith
    · calc ‖a k‖ * ρ ^ k ≤ M * ρ ^ k := mul_le_mul_of_nonneg_right (hN k) (by positivity)
        _ < M * ρ ^ m := mul_lt_mul_of_pos_left (zpow_lt_zpow_right_of_lt_one₀ hρ h2 hk) hM

  set u : ℤ → K := fun n => if n = 0 then 0 else a (n + m) / a m
  have hweight : ∀ ρ, 0 < ρ → ∀ n, n ≠ 0 →
      ‖u n‖ * ρ ^ n = ‖a (n + m)‖ * ρ ^ (n + m) / (M * ρ ^ m) := by
    intro ρ hρ n hn
    simp only [u, if_neg hn, norm_div, hmS]
    rw [zpow_add₀ hρ.ne']
    field_simp
  have hu : ∀ ρ, ρ₀ ≤ ρ → ρ < 1 → ConvergesAt u ρ ∧ gaussNorm u ρ < 1 := by
    intro ρ h1 h2
    have hρ : 0 < ρ := hr0.trans_le (hρ₀r.trans h1)
    have ha : ConvergesAt a ρ := (hc ρ (hρ₀r.trans h1) h2).1
    have hshift : Tendsto (fun n : ℤ => ‖a (n + m)‖ * ρ ^ (n + m) / (M * ρ ^ m)) cofinite
        (𝓝 0) := by
      have := (ha.comp (add_left_injective m).tendsto_cofinite).div_const (M * ρ ^ m)
      simpa [Function.comp] using this
    have hconv : ConvergesAt u ρ := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hshift
      by_cases hn : n = 0
      · simp only [u, if_pos hn, norm_zero, zero_mul]; positivity
      · exact (hweight ρ hρ n hn).le
    refine ⟨hconv, ?_⟩
    by_cases hu0 : u = 0
    · rw [hu0]
      have : gaussNorm (0 : ℤ → K) ρ = 0 := by simp [gaussNorm]
      rw [this]; exact one_pos
    obtain ⟨n, hn⟩ := hconv.exists_eq_gaussNorm hρ hu0
    rw [← hn]
    by_cases hn0 : n = 0
    · simp only [u, if_pos hn0, norm_zero, zero_mul]; exact one_pos
    · rw [hweight ρ hρ n hn0, div_lt_one (by positivity)]
      exact dom ρ h1 h2 (n + m) (by omega)
  set U : Robba K := ⟨u, ⟨ρ₀, hρ₀1, fun ρ h1 h2 _ => (hu ρ h1 h2).1⟩⟩
  have hfU : f = single m (a m) * (1 + U) := by
    ext n
    rw [coeff_single_mul]
    show a n = a m * ((Pi.single 0 (1 : K) : ℤ → K) (n - m) + u (n - m))
    by_cases hn : n - m = 0
    · have : n = m := by omega
      subst this; simp [u]
    · simp only [u, Pi.single_apply, if_neg hn, zero_add, sub_add_cancel]
      field_simp
  rw [hfU]
  exact (isUnit_single m ham).mul (isUnit_one_add (hr0.trans_le hρ₀r) hρ₀1 hu)
end GroundTheory.PAdicHodge.Robba
