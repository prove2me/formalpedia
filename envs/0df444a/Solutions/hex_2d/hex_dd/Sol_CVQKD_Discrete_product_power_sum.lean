-- Prove2me | solution 1 for CVQKD.Discrete.product_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:34.149702+00:00
-- url     : https://prove2.me/submissions/e8266b0f-3e7a-4822-916d-407a7c2bcfb1

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Theorems.hex_15.hex_47.Thm_CVQKD_Parallel_Probability_hasSum_fin_product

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
open CVQKD.Parallel.Probability

theorem solution (n : ℕ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {z c : ℝ} (hc : HasSum (fun i => p i ^ z) c) :
    HasSum (fun k : Fin n → I => (∏ i, p (k i)) ^ z) (c ^ n) := by
  have hh (k : Fin n → I) (s : Finset (Fin n)) :
      (∏ i ∈ s, p (k i)) ^ z = ∏ i ∈ s, (p (k i)) ^ z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha,Finset.prod_insert ha,
          Real.mul_rpow (hp _) (Finset.prod_nonneg (fun _ _ => hp _)),ih]
  have h := hasSum_fin_product n (fun _ => I) (fun _ i => p i ^ z)
    (fun _ => c) (fun _ => hc) (fun _ i => Real.rpow_nonneg (hp _) _)
  simp_rw [hh]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
