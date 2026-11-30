-- Prove2me | solution 1 for MetricTSPSublinear.mst_restrict_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:21.401003+00:00
-- url     : https://prove2.me/submissions/f42e21d6-aa69-4805-b954-06d545f32e47

import Theorems.hex_6f.hex_08.Thm_MetricTSPSublinear_tsp_restrict_le
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2

open MetricTSPSublinear in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) ≤ 2 * DoublingMST.mstWeight d := by
  have hdι : DoublingMST.IsMetric (fun i j => d (ι i) (ι j)) :=
    ⟨fun x y => by rw [hd.1]; exact hι.eq_iff, fun x y => hd.2.1 _ _, fun x y z => hd.2.2 _ _ _⟩
  have h1 := le_trans (le_max_left _ _) (claim_3_3 _ hdι).1
  have h2 := tsp_restrict_le hm d hd ι hι
  have h3 := (claim_3_3 d hd).2
  have h4 := (claim_3_2 d hd).2
  linarith
