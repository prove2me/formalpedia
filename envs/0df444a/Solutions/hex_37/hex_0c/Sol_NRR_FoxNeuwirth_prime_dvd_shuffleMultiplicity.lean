-- Prove2me | solution 1 for NRR.FoxNeuwirth.prime_dvd_shuffleMultiplicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:16:12.850181+00:00
-- url     : https://prove2.me/submissions/64117960-04ac-48a2-a148-3799d77e6296

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ shuffleMultiplicity p k := by
  unfold shuffleMultiplicity
  exact hp.dvd_choose hkp (by omega) le_rfl
end NRR.FoxNeuwirth
