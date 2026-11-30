-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:41:59.660653+00:00
-- url     : https://prove2.me/submissions/9ece9cd5-bf66-4bb1-a978-ccba31445c78

import Mathlib
import Definitions.hex_ef.hex_f8.Def_BatchedFacilityLocation_Nonuniform_Certificates
import Definitions.hex_fb.hex_9c.Def_BFL_Run
import Theorems.hex_76.hex_ef.Thm_BatchedFacilityLocation_Nonuniform_claim_4_6
import Theorems.hex_f2.hex_fe.Thm_BatchedFacilityLocation_Nonuniform_claim_4_7
open MeasureTheory
open scoped ENNReal
namespace BatchedFacilityLocation.Nonuniform.E45
open BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
theorem exists_near {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ) (k : ℕ)
    (hk : k ≤ s.card) :
    ∃ N ⊆ s, N.card = k ∧ ∀ u ∈ N, ∀ x ∈ s, x ∉ N → w u ≤ w x := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨N, hNs, hNc, hN⟩ := ih (by omega)
    have hne : (s \ N).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hNs]; omega
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (s \ N) w hne
    rw [Finset.mem_sdiff] at hm
    refine ⟨insert m N, Finset.insert_subset hm.1 hNs,
      by rw [Finset.card_insert_of_notMem hm.2, hNc], ?_⟩
    intro u hu x hx hxN
    rw [Finset.mem_insert, not_or] at hxN
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hmin x (Finset.mem_sdiff.2 ⟨hx, hxN.2⟩)
    · exact hN u hu x hx hxN.2
theorem lemma45 {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n))
    (b : Fin I.B) :
    Ex f I (fun σ τ U => ∑ i ∈ C.filter (fun i => I.batch i = b), Y tb f I c σ τ U i) ≤
      6 * Ex f I (Wb tb f I c C b) +
        14 * ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b))) := by
  set Cb := C.filter (fun i => I.batch i = b) with hCb
  set E : Fin I.n → ℝ≥0∞ := fun i => Ex f I (fun σ τ U => Y tb f I c σ τ U i) with hE
  obtain ⟨N, hNs, hNc, hNnear⟩ := exists_near Cb (fun i => dist c (I.loc i))
    ((Cb.card + 1) / 2) (by omega)
  set Fa := Cb \ N with hFa
  have hFaN : Fa.card ≤ N.card := by
    rw [hFa, Finset.card_sdiff_of_subset hNs, hNc]; omega
  obtain ⟨e⟩ : Nonempty ({x // x ∈ Fa} ↪ {x // x ∈ N}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hFaN)
  set q : {x // x ∈ Fa} → Fin I.n := fun v => (e v : Fin I.n) with hq
  have hqinj : Function.Injective q := fun a b h => e.injective (Subtype.ext h)
  have hqN : ∀ v, q v ∈ N := fun v => (e v).2
  set P := Finset.univ.image q with hP
  have hPN : P ⊆ N := by
    intro x hx; rw [hP, Finset.mem_image] at hx
    obtain ⟨v, _, rfl⟩ := hx; exact hqN v
  have hmY : ∀ i σ τ, Measurable (fun U => Y tb f I c σ τ U i) :=
    fun i σ τ => measurable_Y tb f I c σ τ i
  have hsum : Ex f I (fun σ τ U => ∑ i ∈ Cb, Y tb f I c σ τ U i) = ∑ i ∈ Cb, E i :=
    Ex_sum Cb (fun i σ τ U => Y tb f I c σ τ U i) (fun i σ τ => hmY i σ τ)
  have hsplit1 : ∑ i ∈ Cb, E i = ∑ i ∈ N, E i + ∑ v : {x // x ∈ Fa}, E v := by
    rw [← Finset.sum_sdiff hNs, add_comm, ← hFa, Finset.sum_coe_sort Fa E]
  have hsplit2 : ∑ i ∈ N, E i = ∑ i ∈ N \ P, E i + ∑ v : {x // x ∈ Fa}, E (q v) := by
    rw [← Finset.sum_sdiff hPN, hP, Finset.sum_image (fun a _ b _ h => hqinj h)]
  have hpair : ∀ v : {x // x ∈ Fa}, E (q v) + E v ≤
      6 * E (q v) + 2 * ENNReal.ofReal (dist (I.loc (q v)) (I.loc v)) := by
    intro v
    have hvC : (v : Fin I.n) ∈ Cb := (Finset.mem_sdiff.1 v.2).1
    have hqC : q v ∈ Cb := hNs (hqN v)
    have hne : q v ≠ v := by
      intro h; have := (Finset.mem_sdiff.1 v.2).2; rw [← h] at this; exact this (hqN v)
    have hbq : I.batch (q v) = I.batch v := by
      rw [hCb, Finset.mem_filter] at hvC hqC; rw [hqC.2, hvC.2]
    have := claim_4_7 tb f hf I hI c (q v) v hne hbq
    rw [Ex_add (fun σ τ => hmY (q v) σ τ)] at this
    exact this
  have hdist : ∑ v : {x // x ∈ Fa}, ENNReal.ofReal (dist (I.loc (q v)) (I.loc v)) ≤
      ENNReal.ofReal (connC I.loc c Cb) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ v : {x // x ∈ Fa}, dist (I.loc (q v)) (I.loc v)
        ≤ ∑ v : {x // x ∈ Fa}, (dist c (I.loc (q v)) + dist c (I.loc v)) := by
          apply Finset.sum_le_sum; intro v _
          have := dist_triangle (I.loc (q v)) c (I.loc v)
          rw [dist_comm (I.loc (q v)) c] at this; exact this
      _ = ∑ i ∈ P, dist c (I.loc i) + ∑ i ∈ Fa, dist c (I.loc i) := by
          rw [Finset.sum_add_distrib, hP, Finset.sum_image (fun a _ b _ h => hqinj h),
            Finset.sum_coe_sort Fa (fun i => dist c (I.loc i))]
      _ = ∑ i ∈ P ∪ Fa, dist c (I.loc i) := by
          rw [Finset.sum_union]
          rw [Finset.disjoint_left]
          intro x hxP hxF
          exact (Finset.mem_sdiff.1 hxF).2 (hPN hxP)
      _ ≤ ∑ i ∈ Cb, dist c (I.loc i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.union_subset (hPN.trans hNs) Finset.sdiff_subset
          · intro _ _ _; exact dist_nonneg
  have h46 := claim_4_6 tb f hf I hI c C b N hNs hNc
    (fun u hu w hw hwN => hNnear u hu w hw hwN)
  rw [Ex_sum N (fun i σ τ U => Y tb f I c σ τ U i) (fun i σ τ => hmY i σ τ)] at h46
  rw [hsum, hsplit1, hsplit2]
  calc ∑ i ∈ N \ P, E i + ∑ v : {x // x ∈ Fa}, E (q v) + ∑ v : {x // x ∈ Fa}, E v
      = ∑ i ∈ N \ P, E i + ∑ v : {x // x ∈ Fa}, (E (q v) + E v) := by
        rw [add_assoc, ← Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ N \ P, E i + ∑ v : {x // x ∈ Fa},
          (6 * E (q v) + 2 * ENNReal.ofReal (dist (I.loc (q v)) (I.loc v))) := by
        exact add_le_add_right (Finset.sum_le_sum fun v _ => hpair v) _
    _ ≤ 6 * (∑ i ∈ N \ P, E i + ∑ v : {x // x ∈ Fa}, E (q v)) +
          2 * ∑ v : {x // x ∈ Fa}, ENNReal.ofReal (dist (I.loc (q v)) (I.loc v)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, ← add_assoc]
        gcongr
        exact le_mul_of_one_le_left bot_le (by norm_num)
    _ = 6 * ∑ i ∈ N, E i +
          2 * ∑ v : {x // x ∈ Fa}, ENNReal.ofReal (dist (I.loc (q v)) (I.loc v)) := by
        rw [hsplit2]
    _ ≤ 6 * (Ex f I (Wb tb f I c C b) + 2 * ENNReal.ofReal (connC I.loc c Cb)) +
          2 * ENNReal.ofReal (connC I.loc c Cb) := by
        gcongr
    _ = 6 * Ex f I (Wb tb f I c C b) + 14 * ENNReal.ofReal (connC I.loc c Cb) := by ring
end BatchedFacilityLocation.Nonuniform.E45
open BatchedFacilityLocation.Nonuniform
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n))
    (b : Fin I.B) :
    Ex f I (fun σ τ U => ∑ i ∈ C.filter (fun i => I.batch i = b), Y tb f I c σ τ U i) ≤
      6 * Ex f I (Wb tb f I c C b) +
        14 * ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b))) :=
  BatchedFacilityLocation.Nonuniform.E45.lemma45 tb f hf I hI c C b
