-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finitePoissonRegionSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:43:44.053187+00:00
-- url     : https://prove2.me/submissions/3cf2c5e9-88d0-4e45-b666-d50f476d0d36

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators
noncomputable section

theorem solution {Ω E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → E) (ω : Ω) (A : Set E)
    (hA : MeasurableSet A) (hFin : poissonRandomMeasure K J ω A < ⊤) :
    ∃ S : Finset E, poissonRandomMeasure K J ω (A \ (S : Set E)) = 0 := by
  classical
  let u (k : ℕ) := thinnedCount K J A k ω
  have hS : Summable (fun k => (u k:ℝ)) := by
    have hF : (∑' k,(u k:ℝ≥0∞))≠⊤ := by
      rw [← poissonRandomMeasure_apply hA]
      exact hFin.ne
    simpa only [ENNReal.toReal_natCast] using ENNReal.summable_toReal hF
  have hl := hS.tendsto_atTop_zero
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 1 zero_lt_one)
  let S : Finset E := (Finset.range k₀).biUnion
    (fun k => (Finset.range (K k ω)).image (fun j => J k j ω))
  refine ⟨S,?_⟩
  rw [poissonRandomMeasure_apply (hA.diff S.finite_toSet.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  have H : thinnedCount K J (A \ (S : Set E)) k ω=0 := by
    unfold thinnedCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hAg,hSg⟩ : i ∈ Finset.range (K k ω) ∧ J k i ω∈A ∧ J k i ω∉S := by
      simpa only [Finset.mem_filter,mem_diff,Finset.mem_coe] using hi
    by_cases hk : k<k₀
    · exact hSg (Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,Finset.mem_image_of_mem _ hi⟩)
    · have H : u k=0 := by exact_mod_cast (Nat.lt_one_iff.mp (by exact_mod_cast hk₀ k (le_of_not_gt hk) : u k<1))
      have hh : ((Finset.range (K k ω)).filter (fun j => J k j ω∈A)) = ∅ := Finset.card_eq_zero.mp H
      have H₀ : i ∈ (Finset.range (K k ω)).filter (fun j => J k j ω∈A) :=
        Finset.mem_filter.mpr ⟨hi,hAg⟩
      rw [hh] at H₀
      exact Finset.notMem_empty _ H₀
  rw [H,Nat.cast_zero]
