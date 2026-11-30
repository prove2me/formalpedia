-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i1r3ao_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:02:10.176334+00:00
-- url     : https://prove2.me/submissions/e90db93f-9065-46bd-9419-d1bf2921b757

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Theorems.hex_ca.hex_78.Thm_FourierJacobi_Analysis_i1r3ao_reindexed
import Theorems.hex_2c.hex_57.Thm_FourierJacobi_Analysis_summable_norm_three_geometric


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (t d U V T : ℂ)  (depth : ℕ)
    (h0 : ‖d * T * V * t‖ < 1)
    (h1 : ‖(T * V) ^ 2 * t ^ 2‖ < 1)
    (h2 : ‖t ^ 2‖ < 1) :
    Summable (fun p : I1R3AORow => ‖i1Raw t d U V T p.val depth‖) := by
  apply i1r3aoEquiv.summable_iff.mp
  convert summable_norm_three_geometric
    ((1 - t ^ 2) ^ 3 * d * (T * U) * (T * V) * t^3) (d * T * V * t) ((T * V) ^ 2 * t ^ 2) (t ^ 2)
    h0 h1 h2 using 1
  exact funext fun n => congrArg norm
    (i1r3ao_reindexed t d U V T depth n)
end FourierJacobi.Analysis
