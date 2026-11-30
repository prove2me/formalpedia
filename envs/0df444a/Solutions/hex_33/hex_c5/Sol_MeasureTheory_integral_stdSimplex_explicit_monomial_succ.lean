-- Prove2me | solution 1 for MeasureTheory.integral_stdSimplex_explicit_monomial_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:59:22.868236+00:00
-- url     : https://prove2.me/submissions/ae659e44-fcf4-4e6e-a949-03d4191b5c13

module
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d7.hex_9a.Def_StdSimplexMeasure_Integral_Monomial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_0e.hex_f8.Thm_MeasureTheory_ContinuousOn_integrableOn_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f6.hex_a5.Thm_MeasureTheory_integral_Icc_pow_mul_one_sub_pow
public import Theorems.hex_2f.hex_7b.Thm_MeasureTheory_integral_stdSimplex_split_at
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
theorem _root_.solution [Nontrivial ι] (i : ι) (m : ι → ℕ) :
  ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (∏ j, u j ^ m j) ∂stdSimplexMeasure =
    (Nat.factorial (m i) * Nat.factorial (card ι + (∑ j, m j) - 2 - m i)
      / Nat.factorial (card ι + ∑ j, m j - 1) : ℝ)
      * ∫ u in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i}, (∏ j, u j ^ m j.val) ∂stdSimplexMeasure := by
  have hf : IntegrableOn (fun u : ι → ℝ => ∏ j, u j ^ m j)
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by
    apply ContinuousOn.integrableOn_stdSimplex
    fun_prop
  rw [integral_stdSimplex_split_at i _ hf]
  have hfactor (t : ℝ) (v : {j : ι // j ≠ i} → ℝ)
      (hv : v ∈ Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i}) :
      (∏ j, stdSimplexCoordMap i (fun q => (1 - t) * v q) j ^ m j) =
        t ^ m i * (1 - t) ^ (∑ q : {j : ι // j ≠ i}, m q.val) *
          ∏ q : {j : ι // j ≠ i}, v q ^ m q.val := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    have hvsum : ∑ q, v q = 1 := hv.2
    rw [stdSimplexCoordMap_apply_self, ← Finset.mul_sum, hvsum]
    simp only [mul_one, sub_sub_cancel]
    have hprod :
        (∏ q : {j : ι // j ≠ i},
          stdSimplexCoordMap i (fun q => (1 - t) * v q) q.val ^ m q.val) =
        (1 - t) ^ (∑ q : {j : ι // j ≠ i}, m q.val) *
          ∏ q : {j : ι // j ≠ i}, v q ^ m q.val := by
      calc
        _ = ∏ q : {j : ι // j ≠ i}, ((1 - t) * v q) ^ m q.val := by
          apply Finset.prod_congr rfl
          intro q _
          rw [stdSimplexCoordMap_apply_of_ne i q.val q.property]
        _ = _ := by
          simp_rw [mul_pow, Finset.prod_mul_distrib,
            ← Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    ring
  have hinner (t : ℝ) :
      ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
          (∏ j, stdSimplexCoordMap i (fun q => (1 - t) * v q) j ^ m j)
          ∂stdSimplexMeasure =
        (t ^ m i * (1 - t) ^ (∑ q : {j : ι // j ≠ i}, m q.val)) *
          ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
            (∏ q, v q ^ m q.val) ∂stdSimplexMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict
      (μ := stdSimplexMeasure) (Convexity.StdSimplex.isClosed_coordinateSet ℝ _).measurableSet] with v hv
    exact hfactor t v hv
  simp_rw [hinner]
  simp only [smul_eq_mul]
  have hcard : 2 ≤ card ι := Nat.succ_le_iff.mpr Fintype.one_lt_card
  have hsum : ∑ j, m j = m i + ∑ q : {j : ι // j ≠ i}, m q.val :=
    Fintype.sum_eq_add_sum_subtype_ne m i
  let b : ℕ := card ι - 2 + ∑ q : {j : ι // j ≠ i}, m q.val
  have hb : card ι + (∑ j, m j) - 2 - m i = b := by
    rw [hsum]
    dsimp [b]
    omega
  have hden : card ι + (∑ j, m j) - 1 = m i + b + 1 := by
    rw [hsum]
    dsimp [b]
    omega
  let A : ℝ := ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
    (∏ q, v q ^ m q.val) ∂stdSimplexMeasure
  calc
    ∫ t in Set.Icc (0 : ℝ) 1,
        (1 - t) ^ (card ι - 2) *
          ((t ^ m i * (1 - t) ^ (∑ q : {j : ι // j ≠ i}, m q.val)) * A) =
        A * ∫ t in Set.Icc (0 : ℝ) 1, t ^ m i * (1 - t) ^ b := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [show b = (card ι - 2) + ∑ q : {j : ι // j ≠ i}, m q.val by rfl,
        pow_add]
      ring
    _ = A * ((Nat.factorial (m i) * Nat.factorial b : ℝ) /
        Nat.factorial (m i + b + 1)) := by
      rw [integral_Icc_pow_mul_one_sub_pow]
    _ = _ := by
      rw [hb, hden]
      dsimp [A]
      ring
end MeasureTheory
