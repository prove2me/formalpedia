-- Prove2me | solution 1 for SeqPostedPricing.PartitionSPM.theorem_22_k_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:04.775284+00:00
-- url     : https://prove2.me/submissions/ebdfb241-bcd5-4285-b37e-17cd5fc13409

import Mathlib
import Definitions.hex_da.hex_9d.Def_SeqPostedPricing_PartitionSPM_uniformFeasible
import Definitions.hex_ca.hex_f4.Def_SeqPostedPricing_PartitionSPM_IsOptimal
import Definitions.hex_07.hex_8f.Def_SeqPostedPricing_PartitionSPM_IsRegular
import Definitions.hex_f0.hex_3f.Def_SeqPostedPricing_PartitionSPM_IsQuantilePrice
import Definitions.hex_45.hex_b7.Def_SeqPostedPricing_PartitionSPM_spmRevenue
import Definitions.hex_f0.hex_bd.Def_SeqPostedPricing_PartitionSPM_spmActive
import Definitions.hex_d3.hex_3a.Def_SeqPostedPricing_PartitionSPM_IsDecreasingOrder
import Definitions.hex_d4.hex_77.Def_SeqPostedPricing_PartitionSPM_partitionFeasible
import Theorems.hex_d5.hex_58.Thm_SeqPostedPricing_PartitionSPM_theorem_6_partition_matroid_spm
set_option autoImplicit false
open MeasureTheory Set SeqPostedPricing.PartitionSPM
theorem solution {n : ℕ} (k : ℕ)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hreg : ∀ i, IsRegular (μ i))
    (M : Mechanism n) (hM : IsOptimal (uniformFeasible k) μ M)
    (p : Fin n → ℝ) (hp : ∀ i ∈ spmActive μ M, IsQuantilePrice (μ i) (allocProb μ M i) (p i))
    (σ : Fin n ≃ Fin n) (hσ : IsDecreasingOrder p (spmActive μ M) σ) :
    revenue μ M ≤ Real.exp 1 / (Real.exp 1 - 1) *
      spmRevenue (uniformFeasible k) μ p (spmActive μ M) σ := by
  classical
  have hFeas : (partitionFeasible (fun _ : Fin n => ()) (fun _ : Unit => k)) =
      uniformFeasible k := by
    funext S
    apply propext
    simp [partitionFeasible, uniformFeasible]
  simpa only [hFeas] using
    (theorem_6_partition_matroid_spm (fun _ : Fin n => ()) (fun _ : Unit => k) μ hreg M
      (by simpa only [hFeas] using hM) p hp σ hσ)
