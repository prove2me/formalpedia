-- Prove2me | solution 1 for N4Code.same_parity_5p_6p2_3m2_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:15.890686+00:00
-- url     : https://prove2.me/submissions/213001b2-fb1b-4f23-a0ec-607f1e6dc411

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : 2 ≤ n3)
    (h : SameParity n3 (n5 + 1) n6) :
    SameParity (n5 + 1) (n6 + 2) (n3 - 2) := by
  rcases h with ⟨h35p, h5p6⟩
  have h6p2 : Even (n6 + 2) ↔ Even n6 := by
    constructor
    · intro he
      rcases he with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by omega
      refine ⟨q - 1, ?_⟩
      omega
    · intro he
      rcases he with ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      omega
  have h3m2 : Even (n3 - 2) ↔ Even n3 := by
    constructor
    · intro he
      rcases he with ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      omega
    · intro he
      rcases he with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by omega
      refine ⟨q - 1, ?_⟩
      omega
  constructor
  · exact h5p6.trans h6p2.symm
  · exact h6p2.trans (h5p6.symm.trans (h35p.symm.trans h3m2.symm))
end N4Code
