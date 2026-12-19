-- Prove2me | solution 1 for CVQKD.Discrete.spectral_action
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:57.585261+00:00
-- url     : https://prove2.me/submissions/33a82347-2643-45eb-9fed-e8b3845739df

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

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

theorem solution {ρ : HermitianTC H} (q : J → ℝ) (e : J → H)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ) (x : H) :
    HasSum (fun j => q j • (inner ℂ (e j) x • e j)) (operator ρ x) := by
  have t := (ContinuousLinearMap.apply ℂ H x).hasSum (operatorCLM.hasSum ht)
  change HasSum (fun j => operator (q j • rankOneHermitian (e j)) x) (operator ρ x) at t
  simpa only [map_smul,smul_apply,rankOneHermitian_operator,rankOne_apply] using t
