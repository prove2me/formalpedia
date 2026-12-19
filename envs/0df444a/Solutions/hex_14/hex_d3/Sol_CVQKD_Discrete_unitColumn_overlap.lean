-- Prove2me | solution 1 for CVQKD.Discrete.unitColumn_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:55.078317+00:00
-- url     : https://prove2.me/submissions/2a902dfa-4ec9-48f7-8bb6-37112506b29a

import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns

noncomputable section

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
omit [CompleteSpace H]

theorem solution (p : I → ℝ) (v : I → H) (i : {i : I // 0 < p i})
    (q : J → ℝ) (w : J → H) (j : {j : J // 0 < q j}) :
    q j.val * ‖inner ℂ (unitColumn q w j) (unitColumn p v i)‖^2 =
      ‖inner ℂ (w j.val) (v i.val)‖^2 / p i.val := by
  rw [unitColumn, unitColumn, inner_smul_left, inner_smul_right]
  simp only [norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,Real.norm_eq_abs,
    mul_pow,inv_pow,sq_abs,Real.sq_sqrt i.property.le,Real.sq_sqrt j.property.le]
  have hp := i.property
  have hq := j.property
  field_simp
