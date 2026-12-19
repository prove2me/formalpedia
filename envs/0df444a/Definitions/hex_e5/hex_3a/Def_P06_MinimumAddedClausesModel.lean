-- Prove2me | Definitions.hex_e5.hex_3a.Def_P06_MinimumAddedClausesModel
-- name    : P06_MinimumAddedClausesModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:20:01.339183+00:00
-- url     : https://prove2.me/theorems/e53abea4-50da-5d01-b978-2f5d61065425
-- title:
--   Minimum added clauses and fresh-variable excess in exact-four completion
-- statement:
--   Defines the clause minimum K from the published fresh minimum F, and the joint excess relation (F + 3t, K + 4t) for natural t. The statement covers arbitrary deficit profiles and signed competitors after sign erasure.
-- source:
--   Count actual occurrences in the public profile model and combine the identity with the public fresh-variable optimum. Apply the resulting bounds to the public signed competitor model.

import Definitions.hex_c9.hex_43.Def_P06_OriginalCNFCompletionModel

namespace MinimumAddedClauses
open SmallFresh OriginalCNF

def minimumClauses (ds : List Nat) : Nat := (ds.sum + 4 * fullMinimum ds) / 3

/-- At the joint optimum and above it, the two excesses are in ratio 3:4. -/
def Tradeoff (ds : List Nat) (g k : Nat) : Prop :=
  ∃ t : Nat, g = fullMinimum ds + 3 * t ∧ k = minimumClauses ds + 4 * t

def Statement : Prop :=
  (∀ ds g k cs, ProfileFamily ds g k cs → 3 * cs.length = ds.sum + 4 * g) ∧
  (∀ ds, (∃ cs, ProfileFamily ds (fullMinimum ds) (minimumClauses ds) cs ∧
      FreshCovered (fullMinimum ds) cs ∧ ExtendsAll cs ∧ SatEquivalent cs ∧
      IPSInvariant (fullMinimum ds) cs) ∧
    ∀ g k cs, ProfileFamily ds g k cs → FreshCovered g cs →
      minimumClauses ds ≤ cs.length ∧ (cs.length = minimumClauses ds ↔ g = fullMinimum ds) ∧
      Tradeoff ds g cs.length) ∧
  (∀ (n : Nat) (f : Formula (Fin n)),
    let ds := deficits f
    (∃ cs, SignedCompetitor f (fullMinimum ds) (positive cs) ∧
      (positive cs).length = minimumClauses ds ∧ IPSInvariant (fullMinimum ds) cs) ∧
    ∀ g other, SignedCompetitor f g other → minimumClauses ds ≤ other.length ∧
      (other.length = minimumClauses ds ↔ g = fullMinimum ds) ∧ Tradeoff ds g other.length)

end MinimumAddedClauses


