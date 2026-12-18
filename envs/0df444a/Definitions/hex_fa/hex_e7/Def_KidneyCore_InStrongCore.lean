-- Prove2me | Definitions.hex_fa.hex_e7.Def_KidneyCore_InStrongCore
-- name    : KidneyCore_InStrongCore
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:55.548714+00:00
-- url     : https://prove2.me/theorems/fae784fe-926b-57d2-b15c-8e32e81cf0d2
-- title:
--   Weak coalition blocks and the strong core
-- statement:
--   A nonempty coalition weakly blocks when its own-endowment exchange weakly raises every member's utility and strictly raises at least one member's utility. The strong core consists of exchanges with no weak block.
-- source:
--   arXiv:2602.10725v2, Strong core (after Definition 2)

import Definitions.hex_84.hex_ae.Def_KidneyCore_InWeakCore

namespace KidneyCore

/-- A weak block weakly improves every member and strictly improves at least one. -/
def WeaklyBlocks {Org V : Type*} [Finite V] (E : Economy Org V) (S : Set Org)
    (X : Exchange E.graph) : Prop :=
  S.Nonempty ∧ ∃ Y : Exchange E.graph, Y.UsesOnly E.owner S ∧
    (∀ i ∈ S, organizationUtility E X i ≤ organizationUtility E Y i) ∧
    ∃ j ∈ S, organizationUtility E X j < organizationUtility E Y j

/-- The strong core excludes every weak block. -/
def InStrongCore {Org V : Type*} [Finite V] (E : Economy Org V)
    (X : Exchange E.graph) : Prop :=
  ¬ ∃ S : Set Org, WeaklyBlocks E S X

end KidneyCore


