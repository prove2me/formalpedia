-- Prove2me | Definitions.hex_f0.hex_99.Def_TCS500_Target_0441
-- name    : TCS500_Target_0441
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:00:50.592563+00:00
-- url     : https://prove2.me/theorems/f099c154-011b-5820-bd1e-1fb19124aa03
-- title:
--   Equivalent subcollections of BCK constraints · formal model (TCS-0441)
-- statement:
--   Formal definitions for the TCS-0441 problem on Equivalent subcollections of BCK constraints. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-0441. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-0441

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

set_option autoImplicit true

namespace TCS500.Full.D
noncomputable section
open Classical
open scoped BigOperators
def bckRelation (t : Fin 3 → Fin 3) : Prop := Function.Bijective t ∧ t ≠ id

/-- Every conjunction of BCK constraints has an equivalent linear-size
subconjunction on the original variables. A clause is an ordered triple. -/
def linearBCK : Prop :=
  ∃ C : Nat, ∀ n ≥ 1, ∀ clauses : List (Fin 3 → Fin n),
    ∃ keep : List (Fin 3 → Fin n), keep.Sublist clauses ∧ keep.length ≤ C*n ∧
      ∀ a : Fin n → Fin 3, (∀ t ∈ clauses, bckRelation (a ∘ t)) ↔
        (∀ t ∈ keep, bckRelation (a ∘ t))
end
end TCS500.Full.D

noncomputable def TCS500_Target_0441 : Prop := TCS500.Full.D.linearBCK


