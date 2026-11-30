-- Prove2me | solution 1 for MeasureTheory.integral_posSimplexFin_snoc_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:34.652968+00:00
-- url     : https://prove2.me/submissions/292dad85-a44c-42a2-85bd-b0baee176e5b

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (n + 1) → ℝ) → E) (hg : IntegrableOn g (posSimplexFin (n + 1) 1)) :
    ∫ v in posSimplexFin (n + 1) 1, g v =
      ∫ t in Set.Icc (0 : ℝ) 1, ∫ v in posSimplexFin n (1 - t), g (Fin.snoc v t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he (t : ℝ) (v : Fin n → ℝ) : e.symm (t, v) = Fin.snoc v t := by
    ext k
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let G := (posSimplexFin (n + 1) 1).indicator g
  have hG : Integrable G := hg.integrable_indicator (measurableSet_posSimplexFin _ _)
  have hGe : Integrable (G ∘ e.symm) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
  rw [← integral_indicator (measurableSet_posSimplexFin _ _)]
  change (∫ v, G v) = _
  rw [← hmp.symm.integral_comp' G]
  change (∫ p, (G ∘ e.symm) p ∂volume.prod volume) = _
  rw [integral_prod _ hGe, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht, ← integral_indicator (measurableSet_posSimplexFin _ _)]
    apply integral_congr_ae
    filter_upwards with v
    have hmem : Fin.snoc v t ∈ posSimplexFin (n + 1) 1 ↔ v ∈ posSimplexFin n (1 - t) := by
      constructor
      · intro h
        refine ⟨fun k => by simpa using h.1 k.castSucc, ?_⟩
        have hs := h.2
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hs
        linarith
      · intro h
        constructor
        · intro k
          refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [h.1, ht.1]
        · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          linarith [h.2]
    simp [G, he, Set.indicator_apply, hmem]
  · rw [Set.indicator_of_notMem ht]
    apply integral_eq_zero_of_ae
    filter_upwards with v
    have hnot : Fin.snoc v t ∉ posSimplexFin (n + 1) 1 := by
      intro h
      apply ht
      have ht0 : 0 ≤ t := by simpa using h.1 (Fin.last n)
      have hs0 : 0 ≤ ∑ k, v k := Finset.sum_nonneg fun k _ => by simpa using h.1 k.castSucc
      have hs := h.2
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hs
      exact ⟨ht0, by linarith⟩
    simp [G, he, Set.indicator_of_notMem hnot]
end MeasureTheory
