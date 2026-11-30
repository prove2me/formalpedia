-- Prove2me | solution 1 for MeasureTheory.integral_stdSimplex_comp_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:44.285479+00:00
-- url     : https://prove2.me/submissions/8096a212-8e44-42d5-9bd5-6b70fe1de01b

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_71.hex_12.Def_StdSimplexMeasure_Integral_Aggregation
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_2e.hex_66.Thm_MeasureTheory_Measure_map_stdSimplexMeasure_restrict_stdSimplex_aggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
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
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
namespace MeasureTheory
theorem _root_.solution
    {κ : Type*} [Fintype κ]
    (f : ι → κ) (hf : Function.Surjective f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (κ → ℝ) → E)
    (hg : AEStronglyMeasurable g
      (((stdSimplexMeasure (ι := κ)).restrict (Convexity.StdSimplex.coordinateSet ℝ κ)).withDensity
        (stdSimplexAggregateDensity f))) :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι,
        g (stdSimplexAggregate f u) ∂stdSimplexMeasure
      =
    ∫ v in Convexity.StdSimplex.coordinateSet ℝ κ,
        (∏ k,
          v k ^ (stdSimplexAggregateFiberCard f k - 1) /
            Nat.factorial
              (stdSimplexAggregateFiberCard f k - 1)) •
          g v
        ∂stdSimplexMeasure := by
  classical
  let μ := (stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι)
  let ν := (stdSimplexMeasure (ι := κ)).restrict (Convexity.StdSimplex.coordinateSet ℝ κ)
  let d := stdSimplexAggregateDensity f
  have hagg : Measurable (stdSimplexAggregate (R := ℝ) f) := by
    exact (FunOnFinite.continuous_linearMap ℝ ℝ f).measurable
  have hd : Measurable d := by
    unfold d stdSimplexAggregateDensity
    fun_prop
  have hd_top : ∀ v, d v ≠ ⊤ := by
    intro v
    unfold d stdSimplexAggregateDensity
    apply ENNReal.prod_ne_top
    intro k _
    exact ENNReal.div_ne_top (by simp) (by simp [Nat.factorial_ne_zero])
  have hmeasure : Measure.map (stdSimplexAggregate f) μ = ν.withDensity d := by
    simpa only [μ, ν, d] using
      (map_stdSimplexMeasure_restrict_stdSimplex_aggregate f hf)
  have hgmap : AEStronglyMeasurable g (Measure.map (stdSimplexAggregate f) μ) := by
    rw [hmeasure]
    exact hg
  have hd_lt : ∀ᵐ v ∂ν, d v < ⊤ :=
    Filter.Eventually.of_forall fun v => lt_top_iff_ne_top.mpr (hd_top v)
  calc
    ∫ u, g (stdSimplexAggregate f u) ∂μ =
        ∫ v, g v ∂Measure.map (stdSimplexAggregate f) μ := by
      exact (integral_map hagg.aemeasurable hgmap).symm
    _ = ∫ v, g v ∂ν.withDensity d := by
      rw [hmeasure]
    _ = ∫ v, (d v).toReal • g v ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hd hd_lt]
    _ = ∫ v in Convexity.StdSimplex.coordinateSet ℝ κ,
        (∏ k, v k ^ (stdSimplexAggregateFiberCard f k - 1) /
          Nat.factorial (stdSimplexAggregateFiberCard f k - 1)) • g v
          ∂stdSimplexMeasure := by
      apply integral_congr_ae
      have hmem := self_mem_ae_restrict
        (μ := stdSimplexMeasure) (Convexity.StdSimplex.isClosed_coordinateSet ℝ κ).measurableSet
      filter_upwards [hmem] with v hv
      congr 1
      unfold d stdSimplexAggregateDensity
      rw [ENNReal.toReal_prod]
      apply Finset.prod_congr rfl
      intro k _
      rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal]
      · simp
      · exact hv.1 k
end MeasureTheory
