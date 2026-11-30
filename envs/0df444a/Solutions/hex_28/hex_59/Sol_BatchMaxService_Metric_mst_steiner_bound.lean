-- Prove2me | solution 1 for BatchMaxService.Metric.mst_steiner_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:13.741135+00:00
-- url     : https://prove2.me/submissions/b768f94e-d860-4070-923f-c91053c505d9

import Theorems.hex_71.hex_c0.Thm_BatchMaxService_Metric_primTree_isTree
import Theorems.hex_aa.hex_63.Thm_BatchMaxService_Metric_primTree_approx

open BatchMaxService.Metric

theorem solution {n : ℕ} [MetricSpace (Fin n)]
    (A : Finset (Fin n)) (hA : A.Nonempty) :
    MSTCost A ≤ 2 * SteinerCost A := by
  classical
  obtain ⟨htree, hv⟩ := primTree_isTree A hA
  obtain ⟨-, -, hw⟩ := primTree_approx A hA
  have hmem : (primTree A).1 ∈ (treeCandidates n).filter fun F => IsTree F ∧ F.vertices = A := by
    refine Finset.mem_filter.2 ⟨?_, htree, hv⟩
    unfold treeCandidates
    refine Finset.mem_image.2 ⟨((primTree A).1.vertices, (primTree A).1.edges), ?_, rfl⟩
    simp [Finset.mem_product]
  unfold MSTCost
  calc _ ≤ ENNReal.ofReal (treeWeight (primTree A).1) :=
        Finset.inf_le (f := fun F => ENNReal.ofReal (treeWeight F)) hmem
    _ ≤ ENNReal.ofReal 2 * SteinerCost A := hw
    _ = 2 * SteinerCost A := by norm_num
