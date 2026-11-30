-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedBankSweep.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:15:39.986123+00:00
-- url     : https://prove2.me/submissions/bea5830c-a468-47a1-95d1-b96f7d3aecb3

import Definitions.hex_21.hex_c8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankAssembly
import Definitions.hex_7a.hex_62.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankResources
import Theorems.hex_d2.hex_b3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankCoordinate_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedBankSweep
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedBankSweep
theorem _root_.solution (N L n : ℕ) : time N L n≤4000*(N+1)*(N+L+1)*(n+1) := by
  have hc := LightWeightedBankCoordinate.time_bound N L n
  have hm := Nat.mul_le_mul_left N hc
  unfold time
  nlinarith only [hm]
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedBankSweep
