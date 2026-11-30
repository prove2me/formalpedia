-- Prove2me | Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:32:19.254826+00:00
-- url     : https://prove2.me/theorems/470f2d89-5135-44a3-aff2-c105c9435c2b
-- title:
--   Smooth Chart Volume
-- statement:
--   Definitions and structural lemmas for Smooth Chart Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
def trans (A : FinHolAtlas e X) (j i : Fin A.n) : (Fin e → ℂ) → (Fin e → ℂ) :=
  A.chart i ∘ (A.chart j).symm
def overlap (A : FinHolAtlas e X) (j i : Fin A.n) : Set (Fin e → ℂ) :=
  (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source
def jac (A : FinHolAtlas e X) (j i : Fin A.n) (y : Fin e → ℂ) : ℝ :=
  Complex.normSq (jacC (trans A j i) y).det
def pieceDens (A : FinHolAtlas e X) (ψ : ChartPartition A) (j i : Fin A.n) (y : Fin e → ℂ) : ℝ :=
  (overlap A j i).indicator (fun y => ψ.χ i ((A.chart j).symm y) * jac A j i y) y
def dens (A : FinHolAtlas e X) (ψ : ChartPartition A) (j : Fin A.n) (y : Fin e → ℂ) : ℝ :=
  ∑ i, pieceDens A ψ j i y
variable [MeasurableSpace X] [BorelSpace X]
def piece (A : FinHolAtlas e X) (ψ : ChartPartition A) (i : Fin A.n) : Measure X :=
  ((volume.restrict (A.chart i).target).withDensity
    fun z => ENNReal.ofReal (ψ.χ i ((A.chart i).symm z))).map (A.chart i).symm
def vol (A : FinHolAtlas e X) (ψ : ChartPartition A) : Measure X :=
  ∑ i, piece A ψ i
end
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume


