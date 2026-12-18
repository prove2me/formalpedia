-- Prove2me | Definitions.hex_6b.hex_4a.Def_KidneyCore_organizationUtility
-- name    : KidneyCore_organizationUtility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:31:12.455818+00:00
-- url     : https://prove2.me/theorems/6b4a2bb6-c1d5-5287-8873-c1f42cdc6b55
-- title:
--   Organization utility and positive aggregate deficit
-- statement:
--   Organization $i$'s utility in an integral exchange is the number of its utility-bearing original vertices covered. The accompanying positive-deficit operation is $(b-u)^+$, implemented by subtracting only after checking $u\le b$; aggregate deficit sums this over the finite organization set.
-- source:
--   arXiv:2602.10725v2, Organization utility (Section 2)

import Definitions.hex_ed.hex_12.Def_KidneyCore_CompatibilityGraph

namespace KidneyCore

/-- The number of utility-bearing vertices of organization `i` covered by an exchange. -/
noncomputable def organizationUtility {Org V : Type*} [Finite V]
    (E : Economy Org V) (X : Exchange E.graph) (i : Org) : ℕ :=
  Nat.card {v : V // E.owner v = i ∧ E.utilityBearing v ∧ X.Covers v}

/-- The number of utility-bearing vertices endowed by organization `i`. -/
noncomputable def organizationPatientCount {Org V : Type*} [Finite V]
    (E : Economy Org V) (i : Org) : ℕ :=
  Nat.card {v : V // E.owner v = i ∧ E.utilityBearing v}

/-- Positive utility deficit, with subtraction only in the branch where it is nontruncated. -/
def positiveDeficit (target actual : ℕ) : ℕ :=
  if actual ≤ target then target - actual else 0

/-- Aggregate positive deficit over all organizations. -/
noncomputable def aggregateDeficit {Org V : Type*} [Fintype Org] [Finite V]
    (E : Economy Org V) (target : Org → ℕ) (X : Exchange E.graph) : ℕ :=
  ∑ i, positiveDeficit (target i) (organizationUtility E X i)

/-- `⌈n/3⌉`, used by Remark 3. -/
def ceilThird (n : ℕ) : ℕ := (n + 2) / 3

end KidneyCore


