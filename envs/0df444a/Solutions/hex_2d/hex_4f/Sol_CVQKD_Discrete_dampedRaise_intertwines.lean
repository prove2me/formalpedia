-- Prove2me | solution 1 for CVQKD.Discrete.dampedRaise_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:43:14.470724+00:00
-- url     : https://prove2.me/submissions/a66eb31c-a1db-4f12-aeee-80fc2ae0ec5b

import Definitions.hex_8e.hex_99.Def_CVQKD_Discrete_Radial_Damping
import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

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

private theorem dampedRaise_sum (n : ℕ) :
    HasSum (fun q => (damping n q:ℂ) • raisedGrade n q) (dampedRaise n) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  intro q
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (damping_pos n q),damping,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem dampedRaise_apply (n : ℕ) (x : Space (ABModes n)) :
    HasSum (fun q => (damping n q:ℂ) • raisedGrade n q x) (dampedRaise n x) := by
  have he := (ContinuousLinearMap.apply ℂ (Space (ABModes n)) x).hasSum (dampedRaise_sum n)
  simp only [ContinuousLinearMap.apply_apply,smul_apply] at he
  exact he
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

theorem solution (n : ℕ) (A B : Space (ABModes n) →L[ℂ] Space (ABModes n))
    (h : ∀ q x, raisedGrade n q (A x) = B (raisedGrade n q x)) :
    dampedRaise n ∘L A = B ∘L dampedRaise n := by
  ext x : 1
  apply (dampedRaise_apply n (A x)).unique
  exact (B.hasSum (dampedRaise_apply n x)).congr_fun fun q => by rw [map_smul,h]
