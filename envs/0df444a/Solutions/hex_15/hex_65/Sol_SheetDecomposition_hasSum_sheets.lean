-- Prove2me | solution 1 for SheetDecomposition.hasSum_sheets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:00.777707+00:00
-- url     : https://prove2.me/submissions/d0aa29cf-2fa8-45a8-a98d-bcee62f96afb

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
namespace SheetDecomposition
theorem _root_.solution {X M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {np : ℕ}
    (FF : Fin np → Set X) (pc : ℕ → Fin np) (B : ℕ → Set X) (d : Fin np → ℕ)
    (hB : ∀ m, B m ⊆ FF (pc m)) (g : Fin np → X → M) (t : X)
    (ht : ∀ k, t ∈ FF k → {m | pc m = k ∧ t ∈ B m}.encard = d k) :
    HasSum (fun m => (B m).indicator (g (pc m)) t) (∑ k, d k • (FF k).indicator (g k) t) := by
  classical
  have hfin : ∀ k, {m | pc m = k ∧ t ∈ B m}.Finite := by
    intro k
    by_cases hk : t ∈ FF k
    · exact Set.finite_of_encard_eq_coe (ht k hk)
    · convert Set.finite_empty
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl hm
      exact hk (hB m hm)
  have hS : {m | t ∈ B m}.Finite := by
    have hU : {m | t ∈ B m} = ⋃ k, {m | pc m = k ∧ t ∈ B m} := by
      ext m
      simp
    rw [hU]
    exact Set.finite_iUnion hfin
  set s := hS.toFinset with hs
  have hzero : ∀ m ∉ s, (B m).indicator (g (pc m)) t = 0 := by
    intro m hm
    rw [Set.Finite.mem_toFinset] at hm
    exact Set.indicator_of_notMem (show t ∉ B m from hm) _
  suffices hsum : ∑ k, d k • (FF k).indicator (g k) t = ∑ m ∈ s, (B m).indicator (g (pc m)) t by
    rw [hsum]
    exact hasSum_sum_of_ne_finset_zero hzero
  have h1 : ∑ m ∈ s, (B m).indicator (g (pc m)) t = ∑ m ∈ s, g (pc m) t :=
    Finset.sum_congr rfl (fun m hm => Set.indicator_of_mem (show t ∈ B m from hS.mem_toFinset.mp hm) _)
  rw [h1, ← Finset.sum_fiberwise s pc (fun m => g (pc m) t)]
  apply Finset.sum_congr rfl
  intro k _
  have h2 : ∑ m ∈ s with pc m = k, g (pc m) t = ∑ m ∈ s with pc m = k, g k t :=
    Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.mp hm).2])
  rw [h2, Finset.sum_const]
  by_cases hk : t ∈ FF k
  · rw [Set.indicator_of_mem hk]
    congr 1
    have hset : ((s.filter (fun m => pc m = k)) : Set ℕ) = {m | pc m = k ∧ t ∈ B m} := by
      ext m
      simp [s, and_comm]
    have hc := ht k hk
    rw [← hset, Set.encard_coe_eq_coe_finsetCard] at hc
    exact_mod_cast hc.symm
  · rw [Set.indicator_of_notMem hk, smul_zero]
    have he : s.filter (fun m => pc m = k) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, s, Set.Finite.mem_toFinset,
        Set.mem_setOf_eq]
      intro hm h
      exact hk (h ▸ hB m hm)
    rw [he, Finset.card_empty, zero_smul]
end SheetDecomposition
