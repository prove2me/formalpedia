-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.kkt2d_cls_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:56.917515+00:00
-- url     : https://prove2.me/submissions/51d0ff7b-51e7-4352-9c76-bfdc816d3030

import Theorems.hex_74.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_cls_to_eol
import Theorems.hex_21.hex_c3.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_cls_to_localopt
import Theorems.hex_cf.hex_61.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_of_reduces
import Theorems.hex_99.hex_90.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_to_kkt2d
import Theorems.hex_b3.hex_dc.Thm_ConstrSOSP_iter_pls_complete
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution : CLSHard kkt2dSearch := by
  intro R hR
  have h1 : SearchReduces clsSearch (EitherSolution QuasiStrictNE.EndOfLine ConstrSOSP.Iter) :=
    either_of_reduces _ _ _ cls_to_eol
      (ConstrSOSP.searchReduces_trans _ _ _ cls_to_localopt ConstrSOSP.iter_pls_complete.1)
  exact ConstrSOSP.searchReduces_trans _ _ _ hR.2 (ConstrSOSP.searchReduces_trans _ _ _ h1 either_to_kkt2d)
