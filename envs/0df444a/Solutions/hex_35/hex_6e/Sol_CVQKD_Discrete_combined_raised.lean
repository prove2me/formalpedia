-- Prove2me | solution 1 for CVQKD.Discrete.combined_raised
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:09.502416+00:00
-- url     : https://prove2.me/submissions/d6ab9eaa-044c-4f0f-8ed1-a845e43d2e61

import Definitions.hex_46.hex_f1.Def_CVQKD_Discrete_Correction_Residual
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem raised_lower {a x c : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : 0 < x) (hx' : x < 1) (hc : SlopeTest a x c) :
    a*(1-a) + a*c ≤ raisedFirst a x ∧ (1-a) + a*c ≤ raisedSecond a x := by
  have ht := Real.rpow_lt_one ha ha' (sub_pos.mpr hx')
  have hp := sub_pos.mpr ht
  have h1 : a^(1-x)*a^x = a := by
    rcases ha.eq_or_lt with he|he
    · simp [← he, Real.zero_rpow hx.ne']
    · rw [← Real.rpow_add he,sub_add_cancel,Real.rpow_one]
  unfold SlopeTest at hc
  have h2 := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg ha (1-x))
  have h3 : a*c * (1-a^(1-x)) ≤ (a^(1-x)-a)*(1-a) := by
    linear_combination h2 - (1-a+c)*h1
  constructor
  · rw [raisedFirst,div_mul_eq_mul_div,le_div_iff₀ hp]
    linear_combination h3
  · rw [raisedSecond,div_mul_eq_mul_div,le_div_iff₀ hp]
    linear_combination h3
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution {a b u c x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hu : 0 ≤ u) (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest a x c) (hcb : SlopeTest b x c) :
    a * modeGap a b u + a*c*(1-a*b*u) ≤ raisedFirst a x + a^2*u*raisedSecond b x := by
  have h := add_le_add (raised_lower ha ha' hx hx' hca).1
    (mul_le_mul_of_nonneg_left (raised_lower hb hb' hx hx' hcb).2
      (mul_nonneg (sq_nonneg a) hu))
  unfold modeGap
  have hpos : 0 ≤ 2*a^2*b*u*c := by positivity
  linear_combination h + hpos
