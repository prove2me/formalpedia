-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_independence_of_coordinate_disagreement_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:29:13.589552+00:00
-- url     : https://prove2.me/submissions/5a33cfd1-0401-4eaa-820b-a9d40e22241b

import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Event probabilities agree asymptotically under a small disagreement budget. -/
private theorem event_prob_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Set Ω) (F A : ℕ → Set Ω)
    (hEF : ∀ n, E ⊆ F n ∪ A n)
    (hFE : ∀ n, F n ⊆ E ∪ A n)
    (hA : Tendsto (fun n => (P (A n)).toReal) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => (P (F n)).toReal) atTop (𝓝 (P E).toReal) := by
  have hUpper (n : ℕ) : (P (F n)).toReal ≤ (P E).toReal + (P (A n)).toReal := by
    have hm := (measure_mono (μ := P) (hFE n)).trans (measure_union_le _ _)
    have hfin := ENNReal.add_ne_top.mpr
      ⟨measure_ne_top P E, measure_ne_top P (A n)⟩
    simpa only [ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P (A n))]
      using ENNReal.toReal_mono hfin hm
  have hLower (n : ℕ) : (P E).toReal - (P (A n)).toReal ≤ (P (F n)).toReal := by
    have hm := (measure_mono (μ := P) (hEF n)).trans (measure_union_le _ _)
    have hfin := ENNReal.add_ne_top.mpr
      ⟨measure_ne_top P (F n), measure_ne_top P (A n)⟩
    have h := ENNReal.toReal_mono hfin hm
    rw [ENNReal.toReal_add (measure_ne_top P (F n)) (measure_ne_top P (A n))] at h
    linarith
  have hL : Tendsto (fun n => (P E).toReal-(P (A n)).toReal)
      atTop (𝓝 (P E).toReal) := by simpa using tendsto_const_nhds.sub hA
  have hU : Tendsto (fun n => (P E).toReal+(P (A n)).toReal)
      atTop (𝓝 (P E).toReal) := by simpa using tendsto_const_nhds.add hA
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (Eventually.of_forall hLower) (Eventually.of_forall hUpper)

theorem solution
    {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ι → Ω → β) (Z : ℕ → ι → Ω → β)
    (hInd : ∀ n, iIndepFun (Z n) P)
    (hBad : ∀ i, Tendsto (fun n => (P {ω | K i ω ≠ Z n i ω}).toReal)
      atTop (𝓝 (0 : ℝ))) :
    iIndepFun K P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let E : Set Ω := ⋂ i ∈ S, K i ⁻¹' sets i
  let F : ℕ → Set Ω := fun n => ⋂ i ∈ S, Z n i ⁻¹' sets i
  let A : ℕ → Set Ω := fun n => ⋃ i ∈ S, {ω | K i ω ≠ Z n i ω}
  have hEF (n : ℕ) : E ⊆ F n ∪ A n := by
    intro ω hω
    by_cases h : ω ∈ A n
    · exact Or.inr h
    · apply Or.inl
      simp only [F,mem_iInter,mem_preimage]
      intro i hi
      have he : K i ω = Z n i ω := by
        by_contra he
        apply h
        exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,he⟩⟩
      rw [← he]
      exact mem_iInter.mp (mem_iInter.mp hω i) hi
  have hFE (n : ℕ) : F n ⊆ E ∪ A n := by
    intro ω hω
    by_cases h : ω ∈ A n
    · exact Or.inr h
    · apply Or.inl
      simp only [E,mem_iInter,mem_preimage]
      intro i hi
      have he : K i ω = Z n i ω := by
        by_contra he
        apply h
        exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,he⟩⟩
      rw [he]
      exact mem_iInter.mp (mem_iInter.mp hω i) hi
  have hAupper (n : ℕ) : (P (A n)).toReal ≤
      ∑ i ∈ S, (P {ω | K i ω ≠ Z n i ω}).toReal := by
    have hm : P (A n) ≤ ∑ i ∈ S, P {ω | K i ω ≠ Z n i ω} :=
      measure_biUnion_finset_le S _
    have hfin : (∑ i ∈ S, P {ω | K i ω ≠ Z n i ω}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)
    have ht := ENNReal.toReal_mono hfin hm
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at ht
    exact ht
  have hSum : Tendsto (fun n => ∑ i ∈ S, (P {ω | K i ω ≠ Z n i ω}).toReal)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun i _ => hBad i)
  have hA : Tendsto (fun n => (P (A n)).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall hAupper)
  have hJoint := event_prob_limit P E F A hEF hFE hA
  have hMarg (i : ι) : Tendsto (fun n => (P (Z n i ⁻¹' sets i)).toReal)
      atTop (𝓝 (P (K i ⁻¹' sets i)).toReal) := by
    apply event_prob_limit P (K i ⁻¹' sets i)
      (fun n => Z n i ⁻¹' sets i) (fun n => {ω | K i ω ≠ Z n i ω})
    · intro n ω hω
      by_cases he : K i ω = Z n i ω
      · exact Or.inl (by change Z n i ω ∈ sets i; rw [← he]; exact hω)
      · exact Or.inr he
    · intro n ω hω
      by_cases he : K i ω = Z n i ω
      · exact Or.inl (by change K i ω ∈ sets i; rw [he]; exact hω)
      · exact Or.inr he
    · exact hBad i
  have hProduct : Tendsto (fun n => ∏ i ∈ S, (P (Z n i ⁻¹' sets i)).toReal)
      atTop (𝓝 (∏ i ∈ S, (P (K i ⁻¹' sets i)).toReal)) :=
    tendsto_finsetProd S (fun i _ => hMarg i)
  have hEq (n : ℕ) : (P (F n)).toReal =
      ∏ i ∈ S, (P (Z n i ⁻¹' sets i)).toReal := by
    change (P (⋂ i ∈ S, Z n i ⁻¹' sets i)).toReal = _
    rw [(hInd n).measure_inter_preimage_eq_mul S hsets, ENNReal.toReal_prod]
  have hT : Tendsto (fun n => (P (F n)).toReal)
      atTop (𝓝 (∏ i ∈ S, (P (K i ⁻¹' sets i)).toReal)) := by
    simpa only [hEq] using hProduct
  have hReal := tendsto_nhds_unique hJoint hT
  change P E = ∏ i ∈ S, P (K i ⁻¹' sets i)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P E)
    (ENNReal.prod_ne_top (fun i _ => measure_ne_top P (K i ⁻¹' sets i)))).mp
  simpa only [ENNReal.toReal_prod] using hReal
