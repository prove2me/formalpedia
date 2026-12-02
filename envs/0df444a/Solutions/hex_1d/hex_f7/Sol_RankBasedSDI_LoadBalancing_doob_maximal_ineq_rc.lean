-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.doob_maximal_ineq_rc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:24:25.191162+00:00
-- url     : https://prove2.me/submissions/9fe22e66-86a9-45e5-b06c-b32a26311c05

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_doob

/-- Dyadic grid point `t · min(j, 2^k) / 2^k`. -/
noncomputable def gpt (t : ℝ≥0) (k j : ℕ) : ℝ≥0 := t * ((min j (2 ^ k) : ℕ) : ℝ≥0) / 2 ^ k

theorem gpt_coe (t : ℝ≥0) (k j : ℕ) :
    (gpt t k j : ℝ) = t * ((min j (2 ^ k) : ℕ) : ℝ) / 2 ^ k := by
  unfold gpt; push_cast; ring

theorem gpt_mono (t : ℝ≥0) (k : ℕ) : Monotone (gpt t k) := by
  intro i j hij
  rw [← NNReal.coe_le_coe, gpt_coe, gpt_coe]
  gcongr

theorem gpt_le (t : ℝ≥0) (k j : ℕ) : gpt t k j ≤ t := by
  rw [← NNReal.coe_le_coe, gpt_coe, div_le_iff₀ (by positivity)]
  have : ((min j (2 ^ k) : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast min_le_right _ _
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem gpt_top (t : ℝ≥0) (k : ℕ) : gpt t k (2 ^ k) = t := by
  rw [← NNReal.coe_inj, gpt_coe]; simp

theorem gpt_succ (t : ℝ≥0) (k j : ℕ) (hj : j ≤ 2 ^ k) : gpt t (k + 1) (2 * j) = gpt t k j := by
  rw [← NNReal.coe_inj, gpt_coe, gpt_coe, min_eq_left hj,
    min_eq_left (by rw [pow_succ]; omega)]
  push_cast; rw [pow_succ]; field_simp

/-- The grid filtration `𝒢 j = F (gpt t k j)`. -/
noncomputable def gfilt {Ω : Type*} {mΩ : MeasurableSpace Ω} (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (k : ℕ) :
    Filtration ℕ mΩ :=
  ⟨fun j => F (gpt t k j), fun _ _ hij => F.mono (gpt_mono t k hij), fun _ => F.le _⟩

theorem sub_abs {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P) (t : ℝ≥0) (k : ℕ) :
    Submartingale (fun j ω => |M (gpt t k j) ω|) (gfilt F t k) P := by
  refine ⟨fun j => ?_, fun i j hij => ?_, fun j => (hM.integrable _).abs⟩
  · exact (hM.stronglyAdapted (gpt t k j)).norm
  · have h1 := hM.condExp_ae_eq (gpt_mono t k hij)
    have h2 := abs_condExp_ae_le_condExp_abs (μ := P) (m := F (gpt t k i)) (M (gpt t k j))
    filter_upwards [h1, h2] with ω h1 h2
    rw [← h1]
    exact h2

theorem doob_rc_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hrc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ContinuousWithinAt (fun r => M r ω) (Set.Ici s) s)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s ≤ t, ε < |M s ω|} ≤ ENNReal.ofReal ((∫ ω, |M t ω| ∂P) / ε) := by
  set A : ℕ → Set Ω := fun k => {ω | ∃ j ≤ 2 ^ k, ε < |M (gpt t k j) ω|} with hA
  have hAk : ∀ k, P (A k) ≤ ENNReal.ofReal ((∫ ω, |M t ω| ∂P) / ε) := by
    intro k
    set e : ℝ≥0 := ⟨ε, hε.le⟩ with he
    have hmax := maximal_ineq (sub_abs P F M hM t k) (fun j ω => abs_nonneg _) (ε := e) (2 ^ k)
    set B := {ω | ((e : ℝ≥0) : ℝ) ≤ (Finset.range (2 ^ k + 1)).sup'
      Finset.nonempty_range_add_one fun j => |M (gpt t k j) ω|} with hB
    have hAB : A k ⊆ B := by
      rintro ω ⟨j, hj, hjε⟩
      show ε ≤ _
      exact hjε.le.trans (Finset.le_sup' (fun j => |M (gpt t k j) ω|)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    have hint : ∫ ω in B, |M (gpt t k (2 ^ k)) ω| ∂P ≤ ∫ ω, |M t ω| ∂P := by
      rw [gpt_top]
      exact setIntegral_le_integral (hM.integrable t).abs (Eventually.of_forall fun _ => abs_nonneg _)
    have h1 : (e : ℝ≥0∞) * P (A k) ≤ ENNReal.ofReal (∫ ω, |M t ω| ∂P) := by
      refine le_trans ?_ (hmax.trans (ENNReal.ofReal_le_ofReal hint))
      gcongr
    have hee : ENNReal.ofReal ε = (e : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hε.le
    rw [ENNReal.ofReal_div_of_pos hε, hee]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by rw [← hee]; exact (ENNReal.ofReal_pos.2 hε).ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact h1
  have hmono : Monotone A := by
    refine monotone_nat_of_le_succ fun k ω hω => ?_
    obtain ⟨j, hj, hjε⟩ := hω
    exact ⟨2 * j, by rw [pow_succ]; omega, by rw [gpt_succ t k j hj]; exact hjε⟩
  have hsub : {ω | ∃ s ≤ t, ε < |M s ω|} ≤ᵐ[P] ⋃ k, A k := by
    filter_upwards [hrc] with ω hω hmem
    obtain ⟨s, hst, hsε⟩ := hmem
    rcases hst.lt_or_eq with hlt | heq
    · have hev : ∀ᶠ r in 𝓝[≥] s, ε < |M r ω| :=
        ((hω s).tendsto.abs).eventually (lt_mem_nhds hsε)
      obtain ⟨u, hu, hIco⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
      have hu' : s < u := hu
      set d : ℝ := min (u : ℝ) t - s with hd
      have hdpos : 0 < d := by
        rw [hd, sub_pos, lt_min_iff]; exact ⟨hu', hlt⟩
      have htpos : (0 : ℝ) < t := lt_of_le_of_lt s.2 hlt
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hdpos htpos)
        (by norm_num : (1 / 2 : ℝ) < 1)
      set j := ⌈(s : ℝ) * 2 ^ k / t⌉₊ with hj
      have hj1 : (s : ℝ) * 2 ^ k / t ≤ j := Nat.le_ceil _
      have hj2 : (j : ℝ) < (s : ℝ) * 2 ^ k / t + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hs_lt : (s : ℝ) < t := hlt
      have hjle : j ≤ 2 ^ k := by
        have : (s : ℝ) * 2 ^ k / t < 2 ^ k := by
          rw [div_lt_iff₀ htpos]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
        have : (j : ℝ) < 2 ^ k + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
      refine Set.mem_iUnion.2 ⟨k, j, hjle, hIco ⟨?_, ?_⟩⟩
      · rw [← NNReal.coe_le_coe, gpt_coe, min_eq_left hjle, le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ htpos] at hj1
        linarith
      · rw [← NNReal.coe_lt_coe, gpt_coe, min_eq_left hjle, div_lt_iff₀ (by positivity)]
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        have hk' : t * (1 / 2) ^ k < d := by rwa [lt_div_iff₀ htpos, mul_comm] at hk
        have : t * (1 / 2 : ℝ) ^ k * 2 ^ k = t := by
          rw [mul_assoc, ← mul_pow]; norm_num
        have hdu : d ≤ (u : ℝ) - s := by rw [hd]; linarith [min_le_left (u : ℝ) t]
        have e1 : (t : ℝ) * j < (s * 2 ^ k / t + 1) * t := by
          rw [mul_comm]; exact mul_lt_mul_of_pos_right hj2 htpos
        have e2 : ((s : ℝ) * 2 ^ k / t + 1) * t = s * 2 ^ k + t := by field_simp
        nlinarith
    · have h01 : gpt t 0 1 = t := by rw [← NNReal.coe_inj, gpt_coe]; simp
      refine Set.mem_iUnion.2 ⟨0, 1, by simp, ?_⟩
      show ε < |M (gpt t 0 1) ω|
      rw [h01, ← heq]
      exact hsε
  calc P {ω | ∃ s ≤ t, ε < |M s ω|} ≤ P (⋃ k, A k) := measure_mono_ae hsub
    _ = ⨆ k, P (Set.accumulate A k) := measure_iUnion_eq_iSup_accumulate
    _ ≤ _ := iSup_le fun k => (measure_mono fun ω hω => by
          obtain ⟨i, hi, hω⟩ := Set.mem_iUnion₂.1 hω
          exact hmono hi hω).trans (hAk k)

end Aux_RankBasedSDI_doob

open Aux_RankBasedSDI_doob in
theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hrc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ContinuousWithinAt (fun r => M r ω) (Set.Ici s) s)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s ≤ t, ε < |M s ω|} ≤ ENNReal.ofReal ((∫ ω, |M t ω| ∂P) / ε) :=
  doob_rc_aux P F M hM hrc t hε
