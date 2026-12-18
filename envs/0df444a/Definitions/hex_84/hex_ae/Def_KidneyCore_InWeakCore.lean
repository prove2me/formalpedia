-- Prove2me | Definitions.hex_84.hex_ae.Def_KidneyCore_InWeakCore
-- name    : KidneyCore_InWeakCore
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:59.573506+00:00
-- url     : https://prove2.me/theorems/84ae0c84-f772-592d-9c32-c9790f6a0469
-- title:
--   Strict coalition blocks and the weak core
-- statement:
--   A nonempty coalition blocks an exchange when it has another feasible exchange using only vertices endowed by its members that strictly raises every member's organization utility. An exchange is in the weak core exactly when it has no such block.
-- source:
--   arXiv:2602.10725v2, Definition 2

import Definitions.hex_6b.hex_4a.Def_KidneyCore_organizationUtility

namespace KidneyCore

/-- A nonempty coalition blocks when an exchange using exactly resources under coalition control
strictly improves every member. -/
def Blocks {Org V : Type*} [Finite V] (E : Economy Org V) (S : Set Org)
    (X : Exchange E.graph) : Prop :=
  S.Nonempty ∧ ∃ Y : Exchange E.graph, Y.UsesOnly E.owner S ∧
    ∀ i ∈ S, organizationUtility E X i < organizationUtility E Y i

/-- The weak core: no coalition strictly improves all its members. -/
def InWeakCore {Org V : Type*} [Finite V] (E : Economy Org V)
    (X : Exchange E.graph) : Prop :=
  ¬ ∃ S : Set Org, Blocks E S X

end KidneyCore


