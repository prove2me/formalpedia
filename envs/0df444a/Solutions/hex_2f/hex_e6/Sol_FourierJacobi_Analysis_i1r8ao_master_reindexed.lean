-- Prove2me | solution 1 for FourierJacobi.Analysis.i1r8ao_master_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:06:44.922739+00:00
-- url     : https://prove2.me/submissions/ba3ef13c-14e6-4daa-9eca-eb0cb125324b

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_c1.hex_07.Thm_FourierJacobi_Analysis_i1Raw_eq_shell
import Theorems.hex_0e.hex_4a.Thm_FourierJacobi_Analysis_i1r8ao_cartan


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ) (ht : t ≠ 0)
    (hqt : q*t^2=1) (p : I1R8AORow × ℕ) :
    masterTerm q t d U V T 1 (i1r8aoDepthEquiv p).val =
      i1Raw t d U V T p.1.val 0 * collisionWeight q 1 p.1.val.2.1 p.1.val.2.2 p.2 := by
  rw [i1r8aoDepthEquiv_val]
  unfold masterTerm
  rw [← i1Raw_eq_shell q t d U V T ht hqt]
  have he : i1Raw t d U V T p.1.val (p.2) =
      i1Raw t d U V T p.1.val 0 := by
    unfold i1Raw
    rw [i1r8ao_cartan, i1r8ao_cartan]
    
  rw [he]
end FourierJacobi.Analysis
