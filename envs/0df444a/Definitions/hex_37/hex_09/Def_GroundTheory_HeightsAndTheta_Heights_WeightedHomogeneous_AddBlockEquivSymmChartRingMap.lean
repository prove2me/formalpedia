-- Prove2me | Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:23:18.49436+00:00
-- url     : https://prove2.me/theorems/3709cfbe-6b03-5b5a-b339-fb9846c34efd
-- title:
--   Add Block Equiv Symm Chart Ring Map
-- statement:
--   Definitions and structural lemmas for Add Block Equiv Symm Chart Ring Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/AddBlockEquivSymmChartRingMap.lean

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Theorems.hex_ef.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_chartPow_neg_7b7d27d152fb
import Theorems.hex_ae.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_chartPow_f44e51b3822d
import Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mem_chartRing_iff_3fb103c644b9
import Theorems.hex_8e.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isOfDegree_iff_3652ab92fe78

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal mConeMap)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace AddBlockEq
def toIndefiniteRowSideFullHecke {P : ArithVariety n} (D : GroundTheory.Heights₂.Heights.AddBlockData P) : AddBlockData P where
  deg := D.deg
  m := D.size
  x j := funFieldEquiv P (D.elt j)
  homog j := (isOfDegree_iff P D.deg (D.elt j)).1 (D.elt_deg j)
  chart c hc j := by
    have h := (funFieldEquiv_mem_chartRing_iff P c _).2 (D.chart_mem c hc j)
    rwa [map_div₀, funFieldEquiv_chartPow, div_eq_mul_inv, ← chartPow_neg] at h
  unit c hc := by
    obtain ⟨u, hu, hsum⟩ := D.generating c hc
    refine ⟨fun j ↦ funFieldEquiv P (u j), fun j ↦ (funFieldEquiv_mem_chartRing_iff P c _).2 (hu j), ?_⟩
    have h := congrArg (funFieldEquiv P) hsum
    simpa only [map_sum, map_mul, map_div₀, map_inv₀, map_one, funFieldEquiv_chartPow, div_eq_mul_inv,
      chartPow_neg] using h
def split_model_to_place_model {P : ArithVariety n} (D : AddBlockData P) : GroundTheory.Heights₂.Heights.AddBlockData P where
  deg := D.deg
  size := D.m
  elt j := (funFieldEquiv P).symm (D.x j)
  elt_deg j := by
    rw [isOfDegree_iff, RingEquiv.apply_symm_apply]
    exact D.homog j
  chart_mem c hc j := by
    rw [← funFieldEquiv_mem_chartRing_iff, map_div₀, funFieldEquiv_chartPow, RingEquiv.apply_symm_apply,
      div_eq_mul_inv, ← chartPow_neg]
    exact D.chart c hc j
  generating c hc := by
    obtain ⟨u, hu, hsum⟩ := D.unit c hc
    refine ⟨fun j ↦ (funFieldEquiv P).symm (u j), fun j ↦ ?_, ?_⟩
    · rw [← funFieldEquiv_mem_chartRing_iff, RingEquiv.apply_symm_apply]
      exact hu j
    · apply (funFieldEquiv P).injective
      simpa only [map_sum, map_mul, map_div₀, map_inv₀, map_one, funFieldEquiv_chartPow, div_eq_mul_inv,
        chartPow_neg, RingEquiv.apply_symm_apply] using hsum
def addBlockEquiv (P : ArithVariety n) :
    GroundTheory.Heights₂.Heights.AddBlockData P ≃ AddBlockData P where
  toFun := toIndefiniteRowSideFullHecke
  invFun := split_model_to_place_model
  left_inv D := by
    cases D
    simp only [toIndefiniteRowSideFullHecke, split_model_to_place_model, RingEquiv.symm_apply_apply]
  right_inv D := by
    cases D
    simp only [toIndefiniteRowSideFullHecke, split_model_to_place_model, RingEquiv.apply_symm_apply]
section Ext
variable {P : ArithVariety n} (D : GroundTheory.Heights₂.Heights.AddBlockData P)
end Ext
section OfTwin
variable {P : ArithVariety n} (D : AddBlockData P)
end OfTwin
end AddBlockEq
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


