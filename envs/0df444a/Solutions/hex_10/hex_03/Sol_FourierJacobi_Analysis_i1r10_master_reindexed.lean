-- Prove2me | solution 1 for FourierJacobi.Analysis.i1r10_master_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:07:24.247481+00:00
-- url     : https://prove2.me/submissions/45b710fe-2b40-4fb9-835a-40afc8542305

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_c1.hex_07.Thm_FourierJacobi_Analysis_i1Raw_eq_shell
import Theorems.hex_45.hex_61.Thm_FourierJacobi_Analysis_i1r10DepthEquiv_val
import Theorems.hex_bc.hex_21.Thm_FourierJacobi_Analysis_i1r10_cartan
attribute [local simp] FourierJacobi.Analysis.i1r10DepthEquiv_val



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
    (hqt : q*t^2=1) (p : I1R10Row × ℕ) :
    masterTerm q t d U V T 1 (i1r10DepthEquiv p).val =
      i1Raw t d U V T p.1.val 0 * collisionWeight q 1 p.1.val.2.1 p.1.val.2.2 p.2 := by
  rw [i1r10DepthEquiv_val]
  unfold masterTerm
  rw [← i1Raw_eq_shell q t d U V T ht hqt]
  have he : i1Raw t d U V T p.1.val (p.2) =
      i1Raw t d U V T p.1.val 0 := by
    unfold i1Raw
    rw [i1r10_cartan, i1r10_cartan]
    
  rw [he]
end FourierJacobi.Analysis
