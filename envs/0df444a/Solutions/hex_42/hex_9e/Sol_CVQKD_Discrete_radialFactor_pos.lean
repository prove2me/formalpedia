-- Prove2me | solution 1 for CVQKD.Discrete.radialFactor_pos
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:37.583395+00:00
-- url     : https://prove2.me/submissions/a2868ec2-338f-4e15-b304-87cc066a3fb2

import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_6a.hex_d2.Def_CVQKD_Discrete_Refined_Partition
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K j : ℕ} {η : ℝ} {g : ArrayCoeff K j} {ψ : Joint n (CanonicalCopy n)}

theorem solution (hn : 4 ≤ n) (hj : 0 < j) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n (K+j-1) η < 1) {R : ℝ} (hR : 0 < R)
    {L : Levels m →L[ℂ] Levels m} (hL : L ≠ 0) : 0 < radialFactor n K j η R L := by
  have ht := normalizingMass_pos n hn h0 h1
  have he := sub_pos.mpr herr
  have hl := norm_pos_iff.mpr hL
  unfold radialFactor radialBudget filterConstant frameConstant
  positivity
