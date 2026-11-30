-- Prove2me | solution 1 for SecondBestMatch.roundedMarket_finiteSupport
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:42:06.893505+00:00
-- url     : https://prove2.me/submissions/f9cbb899-e0a5-47f1-97d4-cc5d4d8e031a

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_9a.hex_84.Def_SecondBestMatch_roundedMarket

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch.INFRAAux3

theorem unit_typeLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (hu : ν (Icc (0 : ℝ) 1) = 1) :
    IsTypeLaw ν := by
  have hc : ν (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact hu
  refine ⟨inferInstance, measure_mono_null (fun x hx => ?_) hc, ?_⟩
  · simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]; left; exact hx
  · have hae : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; simpa [Set.compl_def] using hc
    refine Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩

theorem map_good (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : IsSupportedOnUnit μ)
    (f : ℝ → ℝ) (hf : Measurable f) (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1)
    (hfs : ∀ v ∈ Icc (0 : ℝ) 1, f v ∈ s) :
    IsTypeLaw (μ.map f) ∧ IsSupportedOnUnit (μ.map f) ∧ IsFiniteSupportLaw (μ.map f) := by
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hc : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact hu
  have hsc : μ.map f (↑s : Set ℝ)ᶜ = 0 := by
    rw [Measure.map_apply hf (s.finite_toSet.measurableSet.compl)]
    refine measure_mono_null (fun v hv => ?_) hc
    simp only [mem_preimage, mem_compl_iff, Finset.mem_coe] at hv
    exact fun hv' => hv (hfs v hv')
  have hunit : μ.map f (Icc (0 : ℝ) 1) = 1 := by
    have h1 : (μ.map f) (Icc (0 : ℝ) 1)ᶜ = 0 :=
      measure_mono_null (fun x hx => fun hx' => hx (hs x hx')) hsc
    rwa [prob_compl_eq_zero_iff measurableSet_Icc] at h1
  exact ⟨unit_typeLaw _ hunit, hunit, ⟨s, hsc⟩⟩

noncomputable def grid (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (fun k : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * k)

theorem grid_sub (n : ℕ) : ∀ x ∈ grid n, x ∈ Icc (0 : ℝ) 1 := by
  intro x hx
  simp only [grid, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hkk : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.1 hk
  refine ⟨by positivity, ?_⟩
  calc (2 : ℝ) ^ (-(n : ℤ)) * k ≤ (2 : ℝ) ^ (-(n : ℤ)) * 2 ^ n := by gcongr
    _ = 1 := by rw [zpow_neg, zpow_natCast]; field_simp

theorem grid_mem (n : ℕ) (k : ℤ) (h0 : 0 ≤ k) (h1 : k ≤ 2 ^ n) :
    (2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ) ∈ grid n := by
  simp only [grid, Finset.mem_image, Finset.mem_range]
  refine ⟨k.toNat, ?_, ?_⟩
  · have : k.toNat ≤ 2 ^ n := Int.toNat_le.2 (by push_cast; exact h1)
    omega
  · congr 1
    have := Int.toNat_of_nonneg h0
    exact_mod_cast this

theorem div_eq (n : ℕ) (v : ℝ) : v / (2 : ℝ) ^ (-(n : ℤ)) = v * 2 ^ n := by
  rw [zpow_neg, div_inv_eq_mul, zpow_natCast]

end SecondBestMatch.INFRAAux3

open SecondBestMatch SecondBestMatch.INFRAAux3 in
theorem solution {B S : Type*} (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) :
    IsUnitMarket (roundedMarket m n) ∧ IsFiniteSupportMarket (roundedMarket m n) := by
  have hv := hm.1
  haveI hBp : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  haveI hSp : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  have hfb : Measurable (fun v : ℝ => (2 : ℝ) ^ (-(n : ℤ)) * (⌊v / (2 : ℝ) ^ (-(n : ℤ))⌋ : ℝ)) := by
    refine measurable_const.mul ?_
    exact measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const _))
  have hfs : Measurable (fun c : ℝ => min 1 ((2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ))) := by
    refine measurable_const.min (measurable_const.mul ?_)
    exact measurable_from_top.comp (Int.measurable_ceil.comp (measurable_id.div_const _))
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hB : ∀ v ∈ Icc (0 : ℝ) 1,
      (2 : ℝ) ^ (-(n : ℤ)) * (⌊v / (2 : ℝ) ^ (-(n : ℤ))⌋ : ℝ) ∈ grid n := by
    intro v hv'
    rw [div_eq]
    apply grid_mem
    · exact Int.floor_nonneg.2 (mul_nonneg hv'.1 h2n.le)
    · have h : (⌊v * 2 ^ n⌋ : ℝ) ≤ ((2 ^ n : ℤ) : ℝ) := by
        push_cast
        exact (Int.floor_le _).trans (by nlinarith [hv'.2])
      exact_mod_cast h
  have hS : ∀ c ∈ Icc (0 : ℝ) 1,
      min 1 ((2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ)) ∈ grid n := by
    intro c hc
    rw [div_eq]
    have hle : ⌈c * 2 ^ n⌉ ≤ 2 ^ n := by
      rw [Int.ceil_le]; push_cast; nlinarith [hc.2]
    have h0 : 0 ≤ ⌈c * 2 ^ n⌉ := Int.ceil_nonneg (mul_nonneg hc.1 h2n.le)
    have hmem := grid_mem n _ h0 hle
    rwa [min_eq_right (grid_sub n _ hmem).2]
  have gb := fun i => map_good (m.buyerLaw i) (hm.2.1 i) _ hfb (grid n) (grid_sub n) hB
  have gs := fun j => map_good (m.sellerLaw j) (hm.2.2 j) _ hfs (grid n) (grid_sub n) hS
  refine ⟨⟨⟨hv.family_matching, hv.family_nonempty, hv.family_downward,
    fun i => (gb i).1, fun j => (gs j).1⟩, fun i => (gb i).2.1, fun j => (gs j).2.1⟩,
    fun i => (gb i).2.2, fun j => (gs j).2.2⟩
