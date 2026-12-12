-- Prove2me | Definitions.hex_a7.hex_9b.Def_MOAIProbabilityMatroidProphetReverseLowHazard
-- name    : MOAIProbabilityMatroidProphetReverseLowHazard
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T18:11:37.167669+00:00
-- url     : https://prove2.me/theorems/a79b50e6-dc2a-55ef-9a7c-ee24d4f9a819
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Reverse.LowHazard
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Reverse.LowHazard` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Reverse/LowHazard.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_28.hex_a0.Def_MOAIProbabilityMatroidProphetReverseBands
import Definitions.hex_39.hex_d9.Def_MOAIProbabilityMatroidProphetReverseTrace
import Definitions.hex_3a.hex_f9.Def_MOAIProbabilityMatroidProphetHazardCover

namespace OAI

namespace MatroidProphet
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
attribute [local instance] Classical.propDecidable

noncomputable def bandHazardCost (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (q : α → ℝ) (d : α) (h : ℕ)
    (p₀ upper : ℝ) (k : ℤ) (S _ : ℕ → Set α) : ℝ :=
  if p₀ ≤ reverseHazard M hE κ D G q d h k S ∧
      reverseHazard M hE κ D G q d h k S < upper ∧ d ∈ S h
    then reverseHazard M hE κ D G q d h k S else 0

noncomputable def lowHazardCost (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (q : α → ℝ) (d : α) (h : ℕ)
    (η : ℝ) (k : ℤ) (S _ : ℕ → Set α) : ℝ :=
  if d ∈ S h ∧ reverseHazard M hE κ D G q d h k S < η
    then reverseHazard M hE κ D G q d h k S else 0

lemma bandHazardCost_mean_eq_exit (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (d : α) (h : ℕ) (hh : h ≤ n) (p₀ upper : ℝ)
    (m : ℕ) (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
    reverseMeanCost M hE κ D G n q (bandHazardCost M hE κ D G q d h p₀ upper) m k S =
      reverseMeanCost M hE κ D G n q (bandExitCost M hE κ D G q d h p₀ upper) m k S := by
  apply reverseMeanCost_eq_of_step M hE κ D G n hG q hq0 hq1
  · intro l R hR
    by_cases hb : p₀ ≤ reverseHazard M hE κ D G q d h l R ∧
        reverseHazard M hE κ D G q d h l R < upper ∧ d ∈ R h
    · simp only [bandHazardCost, hb, bitsExpectation_const]
      rw [reverseHazard_eq_step M hE κ D G n hG q d h hh]
      apply bitsExpectation_congr
      intro C hC
      simp only [bandExitCost, hb.1, hb.2.1, hb.2.2, true_and]
    · have hz : ∀ C, bandExitCost M hE κ D G q d h p₀ upper l R
          ((reverseStepTree M hE κ l D R G n).run C) = 0 := by
        intro C
        unfold bandExitCost
        apply if_neg
        intro hc
        exact hb ⟨hc.1, hc.2.1, hc.2.2.1⟩
      simp only [bandHazardCost, hb, ite_false, hz, bitsExpectation_const]
  · exact closed

lemma dyadic_band_hazard_bound (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (d : α) (h : ℕ) (hh : h ≤ n) (l : ℕ)
    (m : ℕ) (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
    reverseMeanCost M hE κ D G n q
      (bandHazardCost M hE κ D G q d h (((2:ℝ)^(l+1))⁻¹) (((2:ℝ)^l)⁻¹)) m k S ≤
        hazardBandBound l := by
  rw [bandHazardCost_mean_eq_exit M hE κ D G n hG q hq0 hq1 d h hh _ _ m k S closed]
  have hp : 0 < ((2:ℝ)^(l+1))⁻¹ := by positivity
  have hp1 : ((2:ℝ)^(l+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu : 0 ≤ ((2:ℝ)^l)⁻¹ := by positivity
  have hb := reverse_exit_band_bound M hE κ D G n hG q hq0 hq1 d h hh
    (((2:ℝ)^(l+1))⁻¹) (((2:ℝ)^l)⁻¹) hp hp1 hu m k S closed
  have heq : ((2:ℝ)^l)⁻¹ = 2 * ((2:ℝ)^(l+1))⁻¹ := by
    rw [pow_succ]
    field_simp
  rw [heq, hazardBandBound_eq_certificate_bound] at hb
  simpa only [← heq] using hb

theorem reverse_low_hazard_lt_half (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (d : α) (h : ℕ) (hh : h ≤ n)
    (m : ℕ) (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
    reverseMeanCost M hE κ D G n q
      (lowHazardCost M hE κ D G q d h (((2:ℝ)^12)⁻¹)) m k S < (1:ℝ)/2 := by
  let R := traceHazards M hE κ D G n q d h m k S
  obtain ⟨L, hL⟩ := finite_hazard_cover (fun p : {p : ℝ // p ∈ R} => p.val)
  let B : ℕ → ℤ → (ℕ → Set α) → (ℕ → Set α) → ℝ := fun i =>
    bandHazardCost M hE κ D G q d h (((2:ℝ)^(12+i+1))⁻¹) (((2:ℝ)^(12+i))⁻¹)
  have hb0 (i : ℕ) (t : ReverseTransition α) : 0 ≤ B i t.time t.before t.after := by
    dsimp only [B, bandHazardCost]
    split_ifs
    · exact reverseHazard_nonneg M hE κ D G q hq0 hq1 d h _ _
    · exact le_rfl
  have hpoint (C : Finset α) :
      reverseCost M hE κ D G n (lowHazardCost M hE κ D G q d h (((2:ℝ)^12)⁻¹)) m k S C ≤
        ∑ i ∈ range L, reverseCost M hE κ D G n (B i) m k S C := by
    rw [← reverseCost_sum]
    apply reverseCost_le_of_trace
    intro t ht
    dsimp only [lowHazardCost]
    by_cases hs : d ∈ t.before h ∧ reverseHazard M hE κ D G q d h t.time t.before < ((2:ℝ)^12)⁻¹
    · rw [if_pos hs]
      have hp0 := reverseHazard_nonneg M hE κ D G q hq0 hq1 d h t.time t.before
      by_cases hz : reverseHazard M hE κ D G q d h t.time t.before = 0
      · rw [hz]
        exact sum_nonneg (fun i hi => hb0 i t)
      · have hp : 0 < reverseHazard M hE κ D G q d h t.time t.before := lt_of_le_of_ne hp0 (Ne.symm hz)
        have hmem : reverseHazard M hE κ D G q d h t.time t.before ∈ R :=
          mem_traceHazards M hE κ D G n q d h m k S C t ht
        obtain ⟨i, hi, hband⟩ := hL ⟨_, hmem⟩ hp hs.2
        have heq : B i t.time t.before t.after = reverseHazard M hE κ D G q d h t.time t.before := by
          simp only [B, bandHazardCost, hband.1, hband.2, hs.1, true_and, ite_true]
        rw [← heq]
        exact single_le_sum (fun j hj => hb0 j t) hi
    · rw [if_neg hs]
      exact sum_nonneg (fun i hi => hb0 i t)
  have hmean : reverseMeanCost M hE κ D G n q
      (lowHazardCost M hE κ D G q d h (((2:ℝ)^12)⁻¹)) m k S ≤
        ∑ i ∈ range L, reverseMeanCost M hE κ D G n q (B i) m k S := by
    unfold reverseMeanCost
    rw [← bitsExpectation_sum]
    exact bitsExpectation_mono q hq0 hq1 univ (fun C _ => hpoint C)
  apply lt_of_le_of_lt hmean
  apply lt_of_le_of_lt _ (hazardBandBound_sum_lt_half L)
  apply sum_le_sum
  intro i hi
  exact dyadic_band_hazard_bound M hE κ D G n hG q hq0 hq1 d h hh (12+i) m k S closed

lemma exists_hazard_band_at {p : ℝ} {L : ℕ} (hp : 0 < p) (hsmall : p < ((2 : ℝ)^L)⁻¹) :
    ∃ l : ℕ, L ≤ l ∧ inHazardBand p l := by
  have hex : ∃ n : ℕ, ((1/2 : ℝ)^n) ≤ p := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1/2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  let n := Nat.find hex
  have hn : (1/2 : ℝ)^n ≤ p := Nat.find_spec hex
  have hnL : L < n := by
    by_contra h
    have hle : n ≤ L := by omega
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) ≤ 1) hle
    have hsmall' : p < (1/2 : ℝ)^L := by simpa [one_div, inv_pow] using hsmall
    linarith
  refine ⟨n-1, by omega, ?_⟩
  have hpred : p < (1/2 : ℝ)^(n-1) :=
    lt_of_not_ge (Nat.find_min hex (by dsimp only [n]; omega))
  unfold inHazardBand
  have hsucc : n-1+1 = n := by omega
  rw [hsucc]
  simpa only [one_div, inv_pow] using And.intro hn hpred

noncomputable def finite_hazard_cover_at {ι : Type*} [Fintype ι] (L : ℕ) (p : ι → ℝ) : Prop :=
  ∃ length : ℕ, ∀ i, 0 < p i → p i < ((2 : ℝ)^L)⁻¹ →
    ∃ k ∈ range length, inHazardBand (p i) (L+k)

lemma finite_hazard_cover_at_exists {ι : Type*} [Fintype ι] (L : ℕ) (p : ι → ℝ) :
    finite_hazard_cover_at L p := by
  classical
  let band : ι → ℕ := fun i => if h : 0 < p i ∧ p i < ((2 : ℝ)^L)⁻¹
    then (exists_hazard_band_at h.1 h.2).choose else L
  let length := (univ : Finset ι).sup band + 1
  refine ⟨length, ?_⟩
  intro i hi hs
  have hband : L ≤ band i ∧ inHazardBand (p i) (band i) := by
    dsimp only [band]
    rw [dif_pos ⟨hi, hs⟩]
    exact (exists_hazard_band_at hi hs).choose_spec
  refine ⟨band i-L, mem_range.mpr ?_, ?_⟩
  · have hb := le_sup (f := band) (mem_univ i)
    dsimp only [length]
    omega
  · have heq : L + (band i-L) = band i := by omega
    rw [heq]
    exact hband.2

/-- The low-hazard estimate with its exact dyadic tail potential (paper Lemma 4.2). -/
theorem reverse_low_hazard_le_potential (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (d : α) (h : ℕ) (hh : h ≤ n)
    (L : ℕ) (m : ℕ) (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
    reverseMeanCost M hE κ D G n q
      (lowHazardCost M hE κ D G q d h (((2:ℝ)^L)⁻¹)) m k S ≤
      hazardTailPotential L := by
  let R := traceHazards M hE κ D G n q d h m k S
  obtain ⟨N, hN⟩ := finite_hazard_cover_at_exists L (fun p : {p : ℝ // p ∈ R} => p.val)
  let B : ℕ → ℤ → (ℕ → Set α) → (ℕ → Set α) → ℝ := fun i =>
    bandHazardCost M hE κ D G q d h (((2:ℝ)^(L+i+1))⁻¹) (((2:ℝ)^(L+i))⁻¹)
  have hB (i : ℕ) (t : ReverseTransition α) : 0 ≤ B i t.time t.before t.after := by
    dsimp only [B, bandHazardCost]
    split_ifs
    · exact reverseHazard_nonneg M hE κ D G q hq0 hq1 d h _ _
    · exact le_rfl
  have hpoint (C : Finset α) :
      reverseCost M hE κ D G n (lowHazardCost M hE κ D G q d h (((2:ℝ)^L)⁻¹)) m k S C ≤
        ∑ i ∈ range N, reverseCost M hE κ D G n (B i) m k S C := by
    rw [← reverseCost_sum]
    apply reverseCost_le_of_trace
    intro t ht
    dsimp only [lowHazardCost]
    by_cases hs : d ∈ t.before h ∧ reverseHazard M hE κ D G q d h t.time t.before < ((2:ℝ)^L)⁻¹
    · rw [if_pos hs]
      have hp0 := reverseHazard_nonneg M hE κ D G q hq0 hq1 d h t.time t.before
      by_cases hz : reverseHazard M hE κ D G q d h t.time t.before = 0
      · rw [hz]
        exact sum_nonneg (fun i hi => hB i t)
      · have hp : 0 < reverseHazard M hE κ D G q d h t.time t.before := lt_of_le_of_ne hp0 (Ne.symm hz)
        have hm : reverseHazard M hE κ D G q d h t.time t.before ∈ R :=
          mem_traceHazards M hE κ D G n q d h m k S C t ht
        obtain ⟨i, hi, hband⟩ := hN ⟨_, hm⟩ hp hs.2
        unfold inHazardBand at hband
        have heq : B i t.time t.before t.after = reverseHazard M hE κ D G q d h t.time t.before := by
          simp only [B, bandHazardCost, hband.1, hband.2, hs.1, true_and, ite_true]
        rw [← heq]
        exact single_le_sum (fun j hj => hB j t) hi
    · rw [if_neg hs]
      exact sum_nonneg (fun i hi => hB i t)
  have hmean : reverseMeanCost M hE κ D G n q
      (lowHazardCost M hE κ D G q d h (((2:ℝ)^L)⁻¹)) m k S ≤
      ∑ i ∈ range N, reverseMeanCost M hE κ D G n q (B i) m k S := by
    unfold reverseMeanCost
    rw [← bitsExpectation_sum]
    exact bitsExpectation_mono q hq0 hq1 univ (fun C _ => hpoint C)
  apply le_trans hmean
  apply le_trans (sum_le_sum (fun i hi => dyadic_band_hazard_bound M hE κ D G n hG q hq0 hq1 d h hh (L+i) m k S closed))
  have hs := hazardBandBound_sum L N
  linarith [hazardTailPotential_nonneg (L + N)]


end MatroidProphet

end OAI


