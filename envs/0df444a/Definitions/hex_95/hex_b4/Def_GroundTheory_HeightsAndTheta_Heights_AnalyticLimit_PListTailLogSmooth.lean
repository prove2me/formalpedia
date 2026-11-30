-- Prove2me | Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:39:42.704593+00:00
-- url     : https://prove2.me/theorems/95b45e49-c958-59c0-abe7-f640a5a9b34e
-- title:
--   PList Tail Log Smooth
-- statement:
--   Definitions and structural lemmas for PList Tail Log Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
theorem regChartData_C_nonneg (R : RegChartData A) {x : X} (hx : x ∈ R.Yo) : 0 ≤ R.C := by
  by_contra h
  have h1 := R.le_φ x hx
  have h2 := R.φ_le x hx
  have h3 : 0 ≤ Real.log (R.r x) := Real.log_nonneg (R.one_le_r x hx)
  nlinarith
def regChartShift (R : RegChartData A) : RegChartData A :=
  { R with
    r := fun x => R.r x + (Real.exp 1 - 1)
    f := fun j z => R.f j z + (Real.exp 1 - 1)
    f_cont := fun j => (R.f_cont j).add continuousOn_const
    f_bdd := fun j => by
      obtain ⟨B, hB⟩ := R.f_bdd j
      exact ⟨B + |Real.exp 1 - 1|, fun z hz => (abs_add_le _ _).trans (by linarith [hB z hz])⟩
    r_chart := fun j z hz => by rw [R.r_chart j z hz]; ring
    one_le_r := fun x hx => by
      have := R.one_le_r x hx
      have := Real.add_one_le_exp (0 : ℝ)
      rw [Real.exp_zero] at this
      linarith [Real.add_one_le_exp (1 : ℝ)]
    le_φ := fun x hx => by
      have hC := regChartData_C_nonneg R hx
      have h1 := R.one_le_r x hx
      have : Real.log (R.r x) ≤ Real.log (R.r x + (Real.exp 1 - 1)) :=
        Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      nlinarith [R.le_φ x hx]
    grad := fun j z hz => by
      have hx : (R.ψ j).symm z ∈ R.Yo := (R.mem_Yo_iff j z hz.1).2 hz.2
      have hC := regChartData_C_nonneg R hx
      have h1 := R.one_le_r _ hx
      have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      refine (R.grad j z hz).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) hC) hC)
        (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)) }
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


