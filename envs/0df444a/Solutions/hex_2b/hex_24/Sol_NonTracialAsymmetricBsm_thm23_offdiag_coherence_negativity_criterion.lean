-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm23_offdiag_coherence_negativity_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:24:05.157554+00:00
-- url     : https://prove2.me/submissions/b40262e1-0366-41ac-beaf-8caa3cf7e91d

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (da db dp : Int) :
    (2 * da + db - dp < 0 ↔ 2 * da + db < dp) := by
  omega
