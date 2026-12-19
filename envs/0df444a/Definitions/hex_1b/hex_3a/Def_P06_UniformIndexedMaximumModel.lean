-- Prove2me | Definitions.hex_1b.hex_3a.Def_P06_UniformIndexedMaximumModel
-- name    : P06_UniformIndexedMaximumModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:01:07.342376+00:00
-- url     : https://prove2.me/theorems/1b3a4908-223f-53bf-985f-29de989ff615
-- title:
--   Uniform indexed old-stub matching model
-- statement:
--   A matching predicate on the published indexed old-stub Sigma type, requiring different endpoint owners and no repeated endpoint across pairs.
-- source:
--   Uniform combination of the published balanced indexed pairing and dominant indexed exact-cover results, with an independent non-dominant cardinality calculation and sharp upper bounds.

import Definitions.hex_f8.hex_93.Def_P06_BalancedIndexedStubPairingModel
import Definitions.hex_10.hex_86.Def_P06_DominantStubExactCoverModel

set_option autoImplicit false

/-- Select one endpoint of a pair; `true` selects the second endpoint. -/
def indexedPairEndpoint {profile : List Nat} {P : Nat}
    (pair : Fin P → IndexedOldStub profile × IndexedOldStub profile)
    (i : Fin P) (side : Bool) : IndexedOldStub profile :=
  if side then (pair i).2 else (pair i).1

/-- A matching on indexed old occurrences has different owners in each pair,
and its two endpoints are globally disjoint. -/
def IndexedOldStubMatching {profile : List Nat} {P : Nat}
    (pair : Fin P → IndexedOldStub profile × IndexedOldStub profile) : Prop :=
  (∀ i, (pair i).1.1 ≠ (pair i).2.1) ∧
  (∀ i j (b c : Bool),
    indexedPairEndpoint pair i b = indexedPairEndpoint pair j c →
      i = j ∧ b = c)


