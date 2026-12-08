-- Prove2me | solution 1 for ObsArrivalPricing.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:07:26.357755+00:00
-- url     : https://prove2.me/submissions/82058387-6cbe-478b-b4cc-495c475ccb77

import Mathlib
import Definitions.hex_02.hex_4d.Def_ObsArrivalPricing_PeriodicPolicy

open MeasureTheory Set Filter Topology
open scoped ENNReal

open ObsArrivalPricing

private lemma toIocMod_of_mem_Ioc {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ∈ Ioc 0 p) :
    toIocMod hp 0 x = x := by
  have hm := toIocMod_mem_Ioc hp 0 x
  simp only [zero_add] at hm
  have heq := toIocMod_add_toIocDiv_zsmul hp 0 x
  simp only [zsmul_eq_mul] at heq
  set d : ℤ := toIocDiv hp 0 x
  have hd_lt : (d : ℝ) < 1 := by
    have : (d : ℝ) * p < 1 * p := by linarith [hm.1, hx.2]
    exact lt_of_mul_lt_mul_right this hp.le
  have hd_gt : (-1 : ℝ) < (d : ℝ) := by
    have : (-1 : ℝ) * p < (d : ℝ) * p := by linarith [hm.2, hx.1]
    exact lt_of_mul_lt_mul_right this hp.le
  have hd0 : d = 0 := by
    have h1 : d < 1 := by exact_mod_cast hd_lt
    have h2 : -1 < d := by exact_mod_cast hd_gt
    omega
  simp only [hd0, Int.cast_zero, zero_mul, add_zero] at heq
  exact heq

private lemma measurable_toIocMod_zero {p : ℝ} (hp : 0 < p) :
    Measurable (toIocMod hp 0) := by
  intro U hU
  have heq : toIocMod hp 0 ⁻¹' U =
      ⋃ n : ℤ, Ioc ((n : ℝ) * p) (((n : ℝ) + 1) * p) ∩ (fun x => x - (n : ℝ) * p) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_Ioc]
    constructor
    · intro hx
      refine ⟨toIocDiv hp 0 x, ?_, ?_⟩
      · have hm := toIocMod_mem_Ioc hp 0 x
        simp only [zero_add] at hm
        have hsum := toIocMod_add_toIocDiv_zsmul hp 0 x
        simp only [zsmul_eq_mul] at hsum
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · have hsum := toIocMod_add_toIocDiv_zsmul hp 0 x
        simp only [zsmul_eq_mul] at hsum
        have hsub : x - (toIocDiv hp 0 x : ℝ) * p = toIocMod hp 0 x := by linarith
        rwa [hsub]
    · rintro ⟨n, ⟨h1, h2⟩, hxU⟩
      have hmem : x - (n : ℝ) * p ∈ Ioc 0 p := ⟨by linarith, by linarith⟩
      have hx_eq : x = (x - (n : ℝ) * p) + n • p := by simp only [zsmul_eq_mul]; ring
      rw [hx_eq, toIocMod_add_zsmul, toIocMod_of_mem_Ioc hp hmem]
      exact hxU
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_Ioc.inter ((measurable_id.sub measurable_const) hU)

theorem solution {T : ℝ} (hT : 0 < T) (τ : ℝ) :
    (volume.restrict (Icc 0 (2 * T))).map (fun t0 => phase T (τ + t0)) =
      volume.restrict (Ioc 0 (2 * T)) := by
  have hp : 0 < 2 * T := mul_pos two_pos hT
  have hphase_eq : (fun t0 => phase T (τ + t0)) = fun t0 => toIocMod hp 0 (τ + t0) := by
    ext t0
    simp [phase, hT]
  rw [hphase_eq]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  set p : ℝ := 2 * T
  set s : ℝ := toIocMod hp 0 τ
  have hs_mem : s ∈ Ioc 0 p := by
    simpa [p, zero_add] using toIocMod_mem_Ioc hp 0 τ
  have hs0 : 0 < s := hs_mem.1
  have hsp : s ≤ p := hs_mem.2
  have hτ_sub : ∃ n : ℤ, τ = s + n * p := by
    refine ⟨toIocDiv hp 0 τ, ?_⟩
    have := toIocMod_add_toIocDiv_zsmul hp 0 τ
    simp only [zsmul_eq_mul] at this
    linarith
  obtain ⟨n, hn⟩ := hτ_sub
  set A : Set ℝ := Ioc 0 (p - s)
  set B : Set ℝ := Ioc (p - s) p
  have hAB_union : A ∪ B = Ioc 0 p := Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr (fun x hxA hxB => by linarith [hxA.2, hxB.1])
  have hf_meas : Measurable (fun t0 => toIocMod hp 0 (τ + t0)) :=
    (measurable_toIocMod_zero hp).comp (measurable_const.add measurable_id)
  conv_lhs => rw [← hAB_union]
  rw [Measure.restrict_union hAB_disj measurableSet_Ioc]
  rw [Measure.map_add _ _ hf_meas]
  have hf_A : (fun t0 => toIocMod hp 0 (τ + t0)) =ᵐ[volume.restrict A] (fun t0 => t0 + s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t0 ht0
    have hmem : t0 + s ∈ Ioc 0 p := ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
    have h1 : τ + t0 = (t0 + s) + n • p := by
      simp only [zsmul_eq_mul]
      linarith
    rw [h1, toIocMod_add_zsmul, toIocMod_of_mem_Ioc hp hmem]
  have hf_B : (fun t0 => toIocMod hp 0 (τ + t0)) =ᵐ[volume.restrict B] (fun t0 => t0 + (s - p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t0 ht0
    have hmem : t0 + (s - p) ∈ Ioc 0 p := ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
    have h1 : τ + t0 = (t0 + (s - p)) + (n + 1) • p := by
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
      ring_nf
      linarith
    rw [h1, toIocMod_add_zsmul, toIocMod_of_mem_Ioc hp hmem]
  rw [Measure.map_congr hf_A, Measure.map_congr hf_B]
  have hmap_add : ∀ (a b c : ℝ),
      (volume.restrict (Ioc a b)).map (fun x => x + c) = volume.restrict (Ioc (a + c) (b + c)) := by
    intro a b c
    have hme : MeasurableEmbedding (fun x : ℝ => x + c) := measurableEmbedding_addRight c
    have hpre : (fun x : ℝ => x + c) ⁻¹' Ioc (a + c) (b + c) = Ioc a b := by
      ext x
      simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hvol : volume.map (fun x : ℝ => x + c) = volume := by
      ext U hU
      rw [Measure.map_apply hme.measurable hU, measure_preimage_add_right]
    rw [← hpre, ← hme.restrict_map, hvol]
  rw [hmap_add 0 (p - s) s, hmap_add (p - s) p (s - p)]
  have h1 : (0 : ℝ) + s = s := zero_add s
  have h2 : p - s + s = p := sub_add_cancel p s
  have h3 : p - s + (s - p) = 0 := by ring
  have h4 : p + (s - p) = s := by ring
  rw [h1, h2, h3, h4, add_comm]
  have hCD_disj : Disjoint (Ioc 0 s) (Ioc s p) :=
    Set.disjoint_left.mpr (fun x hx1 hx2 => by linarith [hx1.2, hx2.1])
  rw [← Measure.restrict_union hCD_disj measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hs0.le hsp]
