-- Prove2me | Definitions.hex_63.hex_ba.Def_CMath115UpstreamOwnershipBridge
-- name    : CMath115UpstreamOwnershipBridge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:16:45.67826+00:00
-- url     : https://prove2.me/theorems/63baa5dd-b9da-56d4-b513-8c1d7c639722
-- title:
--   Contingency CMath115UpstreamOwnershipBridge
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_cd.hex_18.Def_COAICombinatoricsContingencyTablesTransportIntegerLeafEnergy
import Definitions.hex_64.hex_65.Def_CMath115GlobalDisplayOwnership

/-! The independent ownership abstraction uses exactly upstream unit removal. -/

namespace Math115.GlobalDisplayOwnership

lemma eraseUnit_eq_removeOne {C : Type*} [DecidableEq C] (D : C → ℕ) (i : C) :
    eraseUnit D i = OAI.ContingencyTables.FactorialSignatures.removeOne D i := rfl

theorem edge_owner_unique_upstream {S : Type*} [DecidableEq S]
    (U : S → ℕ) (s s' : S) (D D' : S × Bool → ℕ)
    (i j i' j' : S × Bool) (hij : i ≠ j) (hij' : i' ≠ j')
    (hs : IsSpecialDisplay U s D) (hs' : IsSpecialDisplay U s' D')
    (he : SameUnorderedPair
      (OAI.ContingencyTables.FactorialSignatures.removeOne D i)
      (OAI.ContingencyTables.FactorialSignatures.removeOne D j)
      (OAI.ContingencyTables.FactorialSignatures.removeOne D' i')
      (OAI.ContingencyTables.FactorialSignatures.removeOne D' j')) :
    D = D' ∧ s = s' ∧ D (s, false) = D' (s', false) := by
  apply edge_owner_unique U s s' D D' i j i' j' hij hij' hs hs'
  simpa only [eraseUnit_eq_removeOne] using he

end Math115.GlobalDisplayOwnership


